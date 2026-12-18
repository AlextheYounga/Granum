use std::collections::BTreeMap;

use crate::checker::common::{parse_expr, spec_v02_shapes, E};
use crate::library::growth::{self, Dynamics};
use crate::library::mpoly::{Poly, RatFn};
use crate::library::{orders, rat};
use crate::{
    conv_pair, Bound, ErrorCode, Est, ExactField, KernelError, NonZero, Order, Order2D, Perm, Rat, Rel, StrictOrder,
};

use super::arithmetic::{binom, div_rat, fact, gamma_ratio, mm_f, rpow};
use super::relations::{lightcone, ranks};
use super::value::{
    ferr, int_of, ints, kerr, list_of, m, nat_list, nat_of, nats, need_order, pair_list, pairs_of, perm_of, q, rat_of,
    rel_of, show, sym_of, undetermined, Fail, CV, R,
};

pub(super) struct Ctx {
    pub(super) env: BTreeMap<String, CV>,
    pub(super) tags: BTreeMap<String, &'static str>,
    pub(super) sym_nonzero: Vec<Poly<Rat>>,
    pub(super) q_lim: Option<crate::BigInt>,
}

impl Ctx {
    pub(super) fn chk_q(&self, r: Rat) -> R<Rat> {
        if let Some(lim) = self.q_lim {
            if r.num_big().abs() > lim || r.den_big() > lim {
                return kerr(ErrorCode::Overflow, format!("{r} exceeds the domain width"));
            }
        }
        Ok(r)
    }

    pub(super) fn chk_cv(&self, v: &CV) -> R<()> {
        match v {
            CV::Q(r) => {
                self.chk_q(*r)?;
            }
            CV::L(xs) => {
                for x in xs {
                    self.chk_cv(x)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
    pub(super) fn eval_str(&self, src: &str) -> R<CV> {
        let e = parse_expr(src).map_err(|s| {
            if s.contains("float") || s.contains("decimal") {
                Fail::K(KernelError::new(ErrorCode::FloatLiteral, s))
            } else {
                Fail::M(s)
            }
        })?;
        self.ev(&e)
    }

    pub(super) fn ev(&self, e: &E) -> R<CV> {
        match e {
            E::Int(n) => Ok(CV::Q(self.chk_q(Rat::from_int(*n))?)),
            E::Name(n) => {
                if let Some(t) = self.tags.get(n) {
                    return Ok(CV::Tag(t));
                }
                self.env.get(n).cloned().ok_or_else(|| Fail::M(format!("unbound {n}")))
            }
            E::Neg(x) => self.bin('-', &q(0), &self.ev(x)?),
            E::List(xs) => Ok(CV::L(xs.iter().map(|x| self.ev(x)).collect::<R<_>>()?)),
            E::Index(x, k) => list_of(&self.ev(x)?)?.get(*k).cloned().ok_or_else(|| Fail::M("index".into())),
            E::Bin(op, a, b) => {
                let (x, y) = (self.ev(a)?, self.ev(b)?);
                self.bin(*op, &x, &y)
            }
            E::Call(f, args) => {
                let a: Vec<CV> = args.iter().map(|x| self.ev(x)).collect::<R<_>>()?;
                self.call(f, &a)
            }
        }
    }

    pub(super) fn bin(&self, op: char, x: &CV, y: &CV) -> R<CV> {
        if matches!(x, CV::Undet) || matches!(y, CV::Undet) {
            return undetermined();
        }
        if matches!(x, CV::Est(_) | CV::EstB(_)) || matches!(y, CV::Est(_) | CV::EstB(_)) {
            return kerr(ErrorCode::EstimateAsExact(None), format!("arithmetic `{op}` on an Est"));
        }
        match (x, y) {
            (CV::Q(a), CV::L(v)) | (CV::L(v), CV::Q(a)) if op == '*' => {
                Ok(CV::L(v.iter().map(|e| Ok(CV::Q(self.chk_q(Rat::mul(*a, rat_of(e)?)?)?))).collect::<R<_>>()?))
            }
            (CV::Q(a), CV::Q(b)) => Ok(CV::Q(self.chk_q(match op {
                '+' => Rat::add(*a, *b)?,
                '-' => Rat::sub(*a, *b)?,
                '*' => Rat::mul(*a, *b)?,
                '/' => div_rat(*a, *b)?,
                '^' => {
                    if !b.is_integer() {
                        return m("non-integer exponent");
                    }
                    rpow(
                        *a,
                        b.num_i128()
                            .ok_or_else(|| Fail::K(KernelError::new(ErrorCode::Overflow, "exponent > i128")))?,
                    )?
                }
                _ => return m(format!("op {op}")),
            })?)),
            (CV::Sym(_), _) | (_, CV::Sym(_)) => {
                let (a, b) = (sym_of(x)?, sym_of(y)?);
                Ok(CV::Sym(match op {
                    '+' => a.add(&b)?,
                    '-' => a.sub(&b)?,
                    '*' => a.mul(&b)?,
                    '/' => {
                        let nz = NonZero::new(b.clone())
                            .ok_or_else(|| Fail::K(KernelError::new(ErrorCode::DivisionByZero, "÷ 0")))?;
                        crate::library::mpoly::nz_derive(
                            b.num(),
                            crate::library::mpoly::NzDomain::Q,
                            &self.sym_nonzero,
                            &[],
                        )?;
                        a.div(&nz)?
                    }
                    '^' => {
                        let n = int_of(y)?;
                        let exp = n.unsigned_abs();
                        if exp > 1024 {
                            return kerr(ErrorCode::Overflow, format!("symbolic exponent {n} exceeds cap 1024"));
                        }
                        let mut base = if n >= 0 {
                            a
                        } else {
                            let nz = NonZero::new(a.clone())
                                .ok_or_else(|| Fail::K(KernelError::new(ErrorCode::DivisionByZero, "0^-k")))?;
                            crate::library::mpoly::nz_derive(
                                a.num(),
                                crate::library::mpoly::NzDomain::Q,
                                &self.sym_nonzero,
                                &[],
                            )?;
                            RatFn::from_int(&(), 1)?.div(&nz)?
                        };
                        let mut r = RatFn::from_int(&(), 1)?;
                        let mut e = exp;
                        while e > 0 {
                            if e & 1 == 1 {
                                r = r.mul(&base)?;
                            }
                            e >>= 1;
                            if e > 0 {
                                base = base.mul(&base)?;
                            }
                        }
                        r
                    }
                    _ => return m(format!("op {op}")),
                }))
            }
            _ => m(format!("op {op} on {} and {}", show(x), show(y))),
        }
    }

    pub(super) fn tag_of(&self, v: &CV) -> R<&'static str> {
        match v {
            CV::Tag(t) => Ok(*t),
            o => m(format!("expected a tag, got {}", show(o))),
        }
    }

    pub(super) fn call(&self, f: &str, a: &[CV]) -> R<CV> {
        let arg = |i: usize| a.get(i).ok_or_else(|| Fail::M(format!("{f}: missing argument {i}")));
        let ord = |i: usize| need_order(arg(i)?);
        Ok(match f {
            // relations and certified orders
            "refl_rel" | "rel" => {
                let n = nat_of(arg(0)?)?;
                let mut r = if f == "refl_rel" { Rel::identity(n) } else { Rel::empty(n) };
                for (x, y) in pairs_of(arg(1)?)? {
                    r.insert(x, y)?;
                }
                CV::Rel(r)
            }
            "rel_rows" => {
                let rows: Vec<Vec<bool>> = list_of(arg(0)?)?
                    .iter()
                    .map(|r| Ok(ints(r)?.iter().map(|&b| b != 0).collect()))
                    .collect::<R<_>>()?;
                CV::Rel(Rel::from_matrix(&rows)?)
            }
            "closure" => CV::Rel(rel_of(arg(0)?)?.closure()),
            "order" => match arg(0)? {
                CV::Ord(o) => CV::Ord(o.clone()),
                CV::Strict(_) => {
                    return kerr(ErrorCode::UncertifiedOrder, "order() of a StrictOrder: use to_reflexive")
                }
                r => CV::Ord(Order::order(rel_of(r)?)?),
            },
            "strict_order" => CV::Strict(StrictOrder::strict_order(rel_of(arg(0)?)?)?),
            "to_strict" => CV::Strict(ord(0)?.to_strict()),
            "to_reflexive" => match arg(0)? {
                CV::Strict(s) => CV::Ord(s.to_reflexive()),
                o => {
                    return kerr(
                        ErrorCode::UncertifiedOrder,
                        format!("to_reflexive expects a StrictOrder, got {}", show(o)),
                    )
                }
            },
            "conv_pair" => {
                let CV::Strict(s) = arg(1)? else {
                    return kerr(ErrorCode::UncertifiedOrder, "conv_pair needs a StrictOrder");
                };
                conv_pair(ord(0)?, s)?;
                CV::B(true)
            }
            "rel_is_order" => CV::B(Order::order(rel_of(arg(0)?)?).is_ok()),
            "top_maximal" => {
                let r = rel_of(arg(0)?)?;
                let n = r.n();
                CV::B(n == 0 || (0..n - 1).all(|j| !r.get(n - 1, j).unwrap_or(true)))
            }
            // §4.1 (v0.1.1): the newest element n−1 is above every other element; false when n = 0.
            "newborn_is_post" => {
                let r = rel_of(arg(0)?)?;
                let n = r.n();
                CV::B(n > 0 && (0..n - 1).all(|j| r.get(j, n - 1).unwrap_or(false)))
            }
            "natural_rel" => {
                let r = rel_of(arg(0)?)?;
                let n = r.n();
                CV::B((0..n).all(|i| (0..i).all(|j| !r.get(i, j).unwrap_or(true))))
            }
            // §4.1: R has at least as many elements as R_prev, and every old element
            // keeps exactly its old past: no old relation changes and no new element
            // enters an old past.
            "pasts_unchanged" => {
                let (old, new) = (rel_of(arg(0)?)?, rel_of(arg(1)?)?);
                let (n, n2) = (old.n(), new.n());
                let old_same = (0..n).all(|i| (0..n).all(|j| old.get(i, j).ok() == new.get(i, j).ok()));
                let no_new_below_old = (n..n2).all(|i| (0..n).all(|j| !new.get(i, j).unwrap_or(true)));
                CV::B(n2 >= n && old_same && no_new_below_old)
            }
            "is_strict" => CV::B(matches!(arg(0)?, CV::Strict(_))),
            "is_order" => CV::B(matches!(arg(0)?, CV::Ord(_))),
            "eq_rel" => CV::B(rel_of(arg(0)?)? == rel_of(arg(1)?)?),
            "pairs" => match arg(0)? {
                CV::Strict(s) => {
                    let r = s.relation();
                    let n = r.n();
                    let ps: Vec<(usize, usize)> = (0..n)
                        .flat_map(|x| (0..n).map(move |y| (x, y)))
                        .filter(|&(x, y)| r.get(x, y).unwrap_or(false))
                        .collect();
                    pair_list(&ps)
                }
                _ => pair_list(&orders::pairs(ord(0)?)),
            },
            "nrel" | "comparable_pairs" => q(orders::pairs(ord(0)?).len() as i128),
            "links" => pair_list(&orders::links(ord(0)?)?),
            "nlinks" => q(orders::links(ord(0)?)?.len() as i128),
            "reduction" => {
                let p = ord(0)?;
                let mut r = Rel::identity(p.n());
                for (x, y) in orders::links(p)? {
                    r.insert(x, y)?;
                }
                CV::Rel(r)
            }
            "interval" => {
                let s = orders::interior(ord(0)?, nat_of(arg(1)?)?, nat_of(arg(2)?)?)?;
                nat_list(&s.iter().collect::<Vec<_>>())
            }
            "icard" => q(orders::interior(ord(0)?, nat_of(arg(1)?)?, nat_of(arg(2)?)?)?.len() as i128),
            "height" => q(ord(0)?.height()?.value() as i128),
            "width" => q(orders::width(ord(0)?) as i128),
            "size" => q(ord(0)?.n() as i128),
            "chain_cover" => {
                let parts: Vec<Vec<usize>> = list_of(arg(1)?)?.iter().map(nats).collect::<R<_>>()?;
                q(orders::chain_cover(ord(0)?, &parts)? as i128)
            }
            "antichain_partition" => {
                let parts: Vec<Vec<usize>> = list_of(arg(1)?)?.iter().map(nats).collect::<R<_>>()?;
                q(orders::antichain_partition(ord(0)?, &parts)? as i128)
            }
            "minimal" => nat_list(&orders::minimal(ord(0)?)),
            "maximal" => nat_list(&orders::maximal(ord(0)?)),
            "max_antichains" => CV::L(orders::max_antichains(ord(0)?)?.iter().map(|a| nat_list(a)).collect()),
            "n_linext" => q(orders::n_linext(ord(0)?)? as i128),
            "nat_label" => {
                orders::nat_label(ord(0)?, &nats(arg(1)?)?)?;
                CV::B(true)
            }
            "exists_linext" => {
                orders::exists_linext(ord(0)?, &nats(arg(1)?)?)?;
                CV::B(true)
            }
            "aut_cert" => {
                let ps: Vec<Vec<usize>> = list_of(arg(1)?)?.iter().map(nats).collect::<R<_>>()?;
                q(orders::aut_cert(ord(0)?, &ps)? as i128)
            }
            "aut_count" => q(orders::aut_count(ord(0)?)? as i128),
            "ordering_fraction" => CV::Q(orders::ordering_fraction(ord(0)?)?),
            "nint" => q(orders::nint(ord(0)?, nat_of(arg(1)?)?)? as i128),
            "bd_action" => q(orders::bd_action(ord(0)?)?),
            "reverse" => CV::Ord(orders::reverse(ord(0)?)?),
            // permutations and 2D orders
            "perm" => CV::Perm(Perm::new(nats(arg(0)?)?)?),
            "perm_reverse" => {
                let p = perm_of(arg(0)?)?;
                let n = p.n();
                CV::Perm(Perm::new(p.as_slice().iter().map(|&x| n - 1 - x).collect())?)
            }
            "order2d" => CV::O2(Order2D::new(perm_of(arg(0)?)?, perm_of(arg(1)?)?)?),
            "to_order" => match arg(0)? {
                CV::O2(o) => CV::Ord(o.to_order()?),
                o => return m(format!("to_order expects an Order2D, got {}", show(o))),
            },
            "is_2d" => CV::B(growth::is_2d(ord(0)?)?),
            "count_2d" => {
                let mut seen = std::collections::BTreeSet::new();
                growth::for_all_2d(nat_of(arg(0)?)?, |o| {
                    seen.insert(format!("{:?}", o.relation()));
                    Ok(())
                })?;
                q(seen.len() as i128)
            }
            "avg_of_2d" => {
                let (mut sum, mut cnt) = (Rat::ZERO, 0i128);
                growth::for_all_2d(nat_of(arg(0)?)?, |o| {
                    sum = sum.add(orders::ordering_fraction(o)?)?;
                    cnt += 1;
                    Ok(())
                })?;
                CV::Q(div_rat(sum, Rat::from_int(cnt))?)
            }
            "lightcone" => CV::Ord(lightcone(&ints(arg(0)?)?, &ints(arg(1)?)?)?),
            "mono" => {
                let (u, v) = (ints(arg(0)?)?, ints(arg(1)?)?);
                CV::B(u.len() == v.len() && (0..u.len()).all(|i| (0..u.len()).all(|j| (u[i] < u[j]) == (v[i] < v[j]))))
            }
            "vpoly" => {
                let (u, c) = (ints(arg(0)?)?, ints(arg(1)?)?);
                let mut out = Vec::new();
                for x in u {
                    let mut acc = Rat::ZERO;
                    for (k, ck) in c.iter().enumerate() {
                        acc = acc.add(Rat::from_int(*ck).mul(rpow(Rat::from_int(x), k as i128)?)?)?;
                    }
                    out.push(CV::Q(acc));
                }
                CV::L(out)
            }
            "vpow2" => CV::L(ints(arg(0)?)?.iter().map(|&x| Ok(CV::Q(rpow(Rat::from_int(2), x)?))).collect::<R<_>>()?),
            "ranks" => nat_list(&ranks(&ints(arg(0)?)?)),
            // enumerations
            "count_labeled" => q(growth::labelled_posets(nat_of(arg(0)?)?)?.len() as i128),
            "count_natural" => q(growth::natural_causets(nat_of(arg(0)?)?)?.len() as i128),
            "count_unlabeled" => {
                let mut seen = std::collections::BTreeSet::new();
                for d in growth::labelled_posets(nat_of(arg(0)?)?)? {
                    seen.insert(growth::canonical(&growth::order_of(&d)?)?);
                }
                q(seen.len() as i128)
            }
            "class_sums" => {
                let (c, a, b) = growth::class_sums(nat_of(arg(0)?)?)?;
                CV::L(vec![q(c as i128), q(a as i128), q(b as i128)])
            }
            // Myrheim–Meyer and growth dynamics
            "mm_f" => CV::Q(mm_f(nat_of(arg(0)?)?)?),
            "gamma_ratio" => CV::Q(gamma_ratio(int_of(arg(0)?)?, int_of(arg(1)?)?)?),
            "mm_f_gamma" => {
                let d = nat_of(arg(0)?)?;
                CV::Q(div_rat(fact(d)?.mul(gamma_ratio(d as i128, 3 * d as i128)?)?, Rat::from_int(2))?)
            }
            "eq12_vs_eq6" => {
                let p = rat_of(arg(0)?)?;
                let nmax = nat_of(arg(1)?)? as u64;
                let qq = Rat::ONE.sub(p)?;
                let ratio = div_rat(p, qq)?;
                let t: Vec<Rat> = (0..=nmax as i128).map(|k| rpow(ratio, k)).collect::<R<_>>()?;
                let mut equal = 0i128;
                for n in 0..=nmax {
                    let mut triples = vec![(0u64, 0u64)];
                    for varpi in 1..=n {
                        for mm in 1..=varpi {
                            triples.push((varpi, mm));
                        }
                    }
                    for (varpi, mm) in triples {
                        let a = growth::transition(&Dynamics::Csg(t.clone()), n, varpi, mm)?;
                        let b = growth::transition(&Dynamics::Percolation(p), n, varpi, mm)?;
                        if a == b {
                            equal += 1;
                        } else {
                            return m(format!("eq12 ≠ eq6 at (n={n}, ϖ={varpi}, m={mm}): {a} vs {b}"));
                        }
                    }
                }
                q(equal)
            }
            "prob" => {
                let r = rat_of(arg(0)?)?;
                if r < Rat::ZERO || r > Rat::ONE {
                    return kerr(ErrorCode::NotInGrain, format!("probability {r} outside [0,1]"));
                }
                CV::Q(r)
            }
            "fact" => CV::Q(fact(nat_of(arg(0)?)?)?),
            "binom" => CV::Q(binom(nat_of(arg(0)?)?, nat_of(arg(1)?)?)?),
            // estimates
            "estimator" => {
                let name = self.tag_of(arg(0)?)?;
                let r = rat_of(arg(1)?)?;
                if spec_v02_shapes() {
                    // v0.2 (A4.3): the half-width comes from the registry entry only;
                    // estimator(name, r) with any other arity is refused by the format check.
                    if a.len() != 2 {
                        return ferr(
                            "estimator takes (name, r) (v0.2 A4.3: a bound written in a claim is not a certificate)",
                        );
                    }
                    match crate::library::estreg::lookup(name) {
                        Some(entry) => CV::Bound(entry.bound(&[r])?),
                        None => return m(format!("unknown estimator {name} (not in the registry)")),
                    }
                } else {
                    match name {
                        "bernoulli" => CV::Bound(rat::bernoulli(r)?),
                        other => return m(format!("unknown estimator {other}")),
                    }
                }
            }
            "bound_interval" => CV::Bound(Bound::Interval { lo: rat_of(arg(0)?)?, hi: rat_of(arg(1)?)? }),
            "est" => {
                let v = rat_of(arg(0)?)?;
                let n = u64::try_from(int_of(arg(1)?)?)
                    .map_err(|_| Fail::K(KernelError::new(ErrorCode::NotInGrain, "n")))?;
                let (bound, rule) = match a.len() {
                    3 => (None, self.tag_of(arg(2)?)?),
                    4 => match arg(2)? {
                        CV::Bound(b) => (Some(b.clone()), self.tag_of(arg(3)?)?),
                        o => return m(format!("est: bound expected, got {}", show(o))),
                    },
                    _ => return m("est takes 3 or 4 arguments"),
                };
                CV::Est(Est::from_parts(v, n, bound, rule)?)
            }
            "exact_est" => CV::Est(Est::exact(rat_of(arg(0)?)?)),
            "est_le" if !spec_v02_shapes() => match (arg(0)?, arg(1)?) {
                (CV::Est(e), x) => CV::EstB(e.le_exact(&rat_of(x)?)?),
                (x, CV::Est(e)) => CV::EstB(e.ge_exact(&rat_of(x)?)?),
                _ => return m("est_le needs one Est"),
            },
            "eq_exact" | "count" => {
                if a.iter().any(|x| matches!(x, CV::Est(_) | CV::EstB(_))) {
                    return kerr(ErrorCode::EstimateAsExact(None), format!("{f} on an Est"));
                }
                match f {
                    "count" => CV::Q(rat_of(arg(0)?)?),
                    _ => CV::B(rat_of(arg(0)?)? == rat_of(arg(1)?)?),
                }
            }
            // v0.2: one comparison path; exact = Est with half-width 0; three outcomes
            "le" | "lt" | "eq" if spec_v02_shapes() => {
                if a.len() != 2 {
                    return ferr(format!("{f} takes two arguments, got {} (v0.2 A4.4)", a.len()));
                }
                use crate::library::estcmp::{self, Span};
                let span = |v: &CV| -> R<Span> {
                    match v {
                        CV::Est(e) => Ok(Span::of_est(e)?),
                        CV::EstB(_) => {
                            kerr(ErrorCode::EstimateAsExact(None), format!("{f}: an Est[Bool] is not comparable"))
                        }
                        CV::Undet => undetermined(),
                        x => Ok(Span::exact(rat_of(x)?)),
                    }
                };
                let (x, y) = (span(arg(0)?)?, span(arg(1)?)?);
                let t = match f {
                    "le" => estcmp::le(&x, &y)?,
                    "lt" => estcmp::lt(&x, &y)?,
                    _ => estcmp::eq(&x, &y)?,
                };
                match t {
                    crate::Tri::True => CV::B(true),
                    crate::Tri::False => CV::B(false),
                    // never satisfies an expected value: EstimateAsExact[undetermined] on use
                    crate::Tri::Undetermined => CV::Undet,
                }
            }
            "est_le" if spec_v02_shapes() => {
                return ferr("est_le is retired in v0.2 (no alias; the migrator rewrites it to le)")
            }
            // spec-owner ruling: the v0.2 vocabulary is exactly le, lt, eq. `ge`/`gt` are
            // normally refused before evaluation by `closed_objects`; this is the backstop.
            "ge" | "gt" if spec_v02_shapes() => {
                return ferr(format!(
                    "{f} is not a v0.2 built-in (comparisons are le, lt, eq; the migrator swaps the arguments)"
                ))
            }
            other => return m(format!("unknown function {other}")),
        })
    }
}

// ----------------------------------------------------------------------------- comparisons
