use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;

use crate::checker::common::J;
use crate::kernel::error::KResult;
use crate::kernel::scalar::IsZero;
use crate::library::mpoly;
use crate::{ErrorCode, ExactField, FormatError, KernelError, NonZero, Rat};

use super::domains::{parse_rat_str, Dom, QCtx, QW};
use super::eval::eval;
use super::value::{scalar, Fail, R, V};

/// Hypotheses for the symbolic domain: the claim's declared `nonzero` values and
/// any checked factorization certificates (§3.3).
pub(super) struct SymCtx {
    pub(super) hyps: Vec<mpoly::Poly<Rat>>,
    pub(super) certs: Vec<mpoly::FactorCert<Rat>>,
}

impl PartialEq for SymCtx {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other)
    }
}

/// Q(vars) as a runner domain: exact rational functions over the library `Rat`.
/// Division is allowed only by a divisor whose numerator has a nonzero
/// derivation (`mpoly::nz_derive`, rules 1–3 and 6 over Q) from the hypotheses.
#[derive(Clone)]
pub(super) struct SymQ {
    pub(super) f: mpoly::RatFn<Rat>,
    pub(super) c: Rc<SymCtx>,
}

impl IsZero for SymQ {
    fn is_zero(&self) -> bool {
        self.f.is_zero()
    }
}

impl SymQ {
    fn wrap(&self, f: KResult<mpoly::RatFn<Rat>>) -> KResult<SymQ> {
        Ok(SymQ { f: f?, c: self.c.clone() })
    }
}

impl ExactField for SymQ {
    type Ctx = Rc<SymCtx>;
    fn ctx(&self) -> Rc<SymCtx> {
        self.c.clone()
    }
    fn from_int(c: &Rc<SymCtx>, n: i128) -> KResult<SymQ> {
        Ok(SymQ { f: mpoly::RatFn::from_int(&(), n)?, c: c.clone() })
    }
    fn add(&self, o: &SymQ) -> KResult<SymQ> {
        self.wrap(self.f.add(&o.f))
    }
    fn sub(&self, o: &SymQ) -> KResult<SymQ> {
        self.wrap(self.f.sub(&o.f))
    }
    fn mul(&self, o: &SymQ) -> KResult<SymQ> {
        self.wrap(self.f.mul(&o.f))
    }
    fn neg(&self) -> KResult<SymQ> {
        self.wrap(self.f.neg())
    }
    fn div(&self, d: &NonZero<SymQ>) -> KResult<SymQ> {
        let d = d.get();
        mpoly::nz_derive(d.f.num(), mpoly::NzDomain::Q, &self.c.hyps, &self.c.certs)?;
        let nz =
            NonZero::new(d.f.clone()).ok_or_else(|| KernelError::new(ErrorCode::DivisionByZero, "zero divisor"))?;
        self.wrap(self.f.div(&nz))
    }
    fn eq_exact(&self, o: &SymQ) -> bool {
        self.f.eq_exact(&o.f)
    }
}

impl fmt::Display for SymQ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.f)
    }
}

impl Dom for SymQ {
    fn lit(c: &Rc<SymCtx>, v: &J) -> KResult<SymQ> {
        let r = match v {
            J::Num(s) | J::Str(s) => parse_rat_str(s)?,
            _ => return Err(KernelError::new(ErrorCode::NotInGrain, format!("non-numeric rational literal {v:?}"))),
        };
        Ok(SymQ { f: mpoly::RatFn::poly(mpoly::Poly::constant(r))?, c: c.clone() })
    }
    fn to_int(&self) -> Option<i128> {
        let k = self.f.as_poly()?.as_constant()?;
        k.is_integer().then(|| k.num_i128()).flatten()
    }
    fn ge0(&self) -> bool {
        self.f.as_poly().and_then(mpoly::Poly::as_constant).is_some_and(|k| k.is_nonneg())
    }
}

/// A symbolic claim's evaluation environment: variables, `let`s, `series`, and
/// the hypothesis context (built in two passes: hypotheses first, then the
/// environment re-evaluated under them).
pub(super) struct SymEnv {
    pub(super) ctx: Rc<SymCtx>,
    pub(super) env: BTreeMap<String, V<SymQ>>,
    pub(super) nonzero: Vec<SymQ>,
    pub(super) weights: Option<(Vec<(usize, u32)>, u64)>,
}

fn sym_base(ctx: &Rc<SymCtx>, c: &J, lenient: bool) -> R<BTreeMap<String, V<SymQ>>> {
    let mut env = BTreeMap::new();
    for (i, v) in c.get("vars").map(J::arr).unwrap_or(&[]).iter().enumerate() {
        let x = mpoly::RatFn::poly(mpoly::Poly::var(&(), i)?)?;
        env.insert(v.str().to_string(), V::S(SymQ { f: x, c: ctx.clone() }));
    }
    if !lenient {
        if let Some(series) = c.get("series") {
            let w = truncation(c)?;
            for (name, sj) in series.obj() {
                let s = build_series(ctx, &env, sj, w.as_ref())?;
                env.insert(name.clone(), V::S(s));
            }
        }
    }
    for l in c.get("let").map(J::arr).unwrap_or(&[]) {
        let pair = l.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("let entry must be a [name, expr] pair")));
        }
        let (name, expr) = (pair[0].str().to_string(), pair[1].str());
        match eval(ctx, &env, expr) {
            Ok(v) => {
                env.insert(name, v);
            }
            // pass 1 (no hypotheses yet) only needs the lets the hypotheses use
            Err(_) if lenient => {}
            Err(e) => return Err(e),
        }
    }
    Ok(env)
}

fn truncation(c: &J) -> R<Option<(Vec<(usize, u32)>, u64)>> {
    let Some(t) = c.get("truncate") else { return Ok(None) };
    let names: Vec<String> = c.get("vars").map(J::arr).unwrap_or(&[]).iter().map(|v| v.str().to_string()).collect();
    let mut w = Vec::new();
    let weights_obj = t.get("weights").ok_or_else(|| Fail::Format(FormatError::new("truncate missing 'weights'")))?;
    for (k, v) in weights_obj.obj() {
        let i = names
            .iter()
            .position(|n| n == k)
            .ok_or_else(|| Fail::Mismatch(format!("truncate weight for unknown var {k}")))?;
        let wi = v
            .int()
            .ok_or_else(|| Fail::Format(FormatError::new(format!("truncate weight for '{k}' out of u32 range"))))?;
        let wu = u32::try_from(wi)
            .map_err(|_| Fail::Format(FormatError::new(format!("truncate weight {wi} out of u32 range"))))?;
        w.push((i, wu));
    }
    let bj = t.get("below").ok_or_else(|| Fail::Format(FormatError::new("truncate missing 'below'")))?;
    let bi = bj.int().ok_or_else(|| Fail::Format(FormatError::new("truncate 'below' out of u64 range")))?;
    let below = u64::try_from(bi)
        .map_err(|_| Fail::Format(FormatError::new(format!("truncate below {bi} out of u64 range"))))?;
    Ok(Some((w, below)))
}

pub(super) fn sym_env(c: &J) -> R<SymEnv> {
    let empty = Rc::new(SymCtx { hyps: vec![], certs: vec![] });
    let env0 = sym_base(&empty, c, true)?;
    let ev0 = |s: &str| -> R<mpoly::Poly<Rat>> { Ok(scalar(&eval(&empty, &env0, s)?)?.f.num().clone()) };
    let hyps: Vec<mpoly::Poly<Rat>> =
        c.get("nonzero").map(J::arr).unwrap_or(&[]).iter().map(|h| ev0(h.str())).collect::<R<_>>()?;
    let mut certs = Vec::new();
    for fc in c.get("certificate").and_then(|x| x.get("factorization")).map(J::arr).unwrap_or(&[]) {
        let of_j = fc.get("of").ok_or_else(|| Fail::Format(FormatError::new("factorization item missing 'of'")))?;
        let of = ev0(of_j.str())?;
        if !hyps.iter().any(|h| h.eq_poly(&of).unwrap_or(false)) {
            return Err(Fail::Format(FormatError::new(
                "certificate.factorization.of must be one of the claim's nonzero hypotheses",
            )));
        }
        let k = fc.get("c").map_or(Some(Rat::ONE), |k| match k {
            J::Num(s) | J::Str(s) => parse_rat_str(s).ok(),
            _ => None,
        });
        let k = k.ok_or_else(|| Fail::Format(FormatError::new("factorization.c must be a number")))?;
        let Some(J::Arr(f_arr)) = fc.get("factors") else {
            return Err(Fail::Format(FormatError::new("factorization item missing 'factors' array")));
        };
        let factors = f_arr.iter().map(|f| ev0(f.str())).collect::<R<_>>()?;
        certs.push(mpoly::FactorCert { hyp: of, c: k, factors });
    }
    let ctx = Rc::new(SymCtx { hyps, certs });
    // Check every supplied factorization up front by multiplying it out (§3.3 rule 6).
    for h in &ctx.hyps {
        mpoly::nz_derive(h, mpoly::NzDomain::Q, &ctx.hyps, &ctx.certs)?;
    }
    let env = sym_base(&ctx, c, false)?;
    let weights = truncation(c)?;
    let nonzero = c
        .get("nonzero")
        .map(J::arr)
        .unwrap_or(&[])
        .iter()
        .map(|h| scalar(&eval(&ctx, &env, h.str())?))
        .collect::<R<_>>()?;
    Ok(SymEnv { ctx, env, nonzero, weights })
}

/// `series{indices, max, table | coeff, monomial}`: `Σ coeff(m)·monomial(m)` over
/// every index tuple with each index in `0..=max`, dropping terms already at or
/// above the truncation degree (they cannot affect a truncated identity).
fn build_series(
    ctx: &Rc<SymCtx>,
    env: &BTreeMap<String, V<SymQ>>,
    sj: &J,
    w: Option<&(Vec<(usize, u32)>, u64)>,
) -> R<SymQ> {
    let Some(J::Arr(idx_arr)) = sj.get("indices") else {
        return Err(Fail::Format(FormatError::new("series missing 'indices' array")));
    };
    let idx: Vec<String> = idx_arr.iter().map(|x| x.str().to_string()).collect();
    let max_i =
        sj.get("max").and_then(J::int).ok_or_else(|| Fail::Format(FormatError::new("series missing integer 'max'")))?;
    let max = usize::try_from(max_i)
        .map_err(|_| Fail::Format(FormatError::new(format!("series.max {max_i} must be >= 0"))))?;
    if max > 64 {
        return Err(Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("series.max {max} exceeds cap 64"))));
    }
    let mono = sj.get("monomial").ok_or_else(|| Fail::Format(FormatError::new("series missing 'monomial'")))?.str();
    let qc = QCtx { grain: 'Q', lim: None };
    let mut total = SymQ::from_int(ctx, 0)?;
    let mut m = vec![0usize; idx.len()];
    loop {
        let coeff: Option<Rat> = if let Some(t) = sj.get("table") {
            let mut cur = t;
            let mut ok = true;
            for &k in &m {
                match cur.arr().get(k) {
                    Some(x) => cur = x,
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                Some(QW::lit(&qc, cur)?.r)
            } else {
                None
            }
        } else {
            let coeff_s = sj
                .get("coeff")
                .ok_or_else(|| Fail::Format(FormatError::new("series requires 'table' or 'coeff'")))?
                .str();
            let cenv: BTreeMap<String, V<QW>> =
                idx.iter().cloned().zip(m.iter().map(|&k| V::S(QW { r: Rat::from_int(k as i128), c: qc }))).collect();
            Some(scalar(&eval(&qc, &cenv, coeff_s)?)?.r)
        };
        if let Some(k) = coeff {
            let mut menv = env.clone();
            for (n, &k) in idx.iter().zip(&m) {
                menv.insert(n.clone(), V::S(SymQ::from_int(ctx, k as i128)?));
            }
            let term = scalar(&eval(ctx, &menv, mono)?)?;
            let keep = match (w, term.f.as_poly()) {
                (Some((w, below)), Some(p)) => !p.truncate_weighted(w, *below).is_zero_poly(),
                _ => true,
            };
            if keep {
                let kq = SymQ { f: mpoly::RatFn::poly(mpoly::Poly::constant(k))?, c: ctx.clone() };
                total = total.add(&kq.mul(&term)?)?;
            }
        }
        // next index tuple
        let mut i = 0;
        loop {
            if i == m.len() {
                return Ok(total);
            }
            m[i] += 1;
            if m[i] <= max {
                break;
            }
            m[i] = 0;
            i += 1;
        }
    }
}

/// `identity`: each claim `[lhs, rhs]` holds as rational functions over Q (or,
/// with `truncate`, as polynomials up to the weighted degree bound).
pub(super) fn m_identity(c: &J) -> R<()> {
    if c.get("field_p").is_some() {
        return Err(Fail::Unsupported("field_p on identity not yet supported".into()));
    }
    let _ = truncation(c)?;
    let se = sym_env(c)?;
    let Some(J::Arr(claims)) = c.get("claims") else {
        return Err(Fail::Format(FormatError::new("identity: 'claims' must be a non-empty array of [lhs, rhs] pairs")));
    };
    if claims.is_empty() {
        return Err(Fail::Format(FormatError::new("identity: 'claims' must be non-empty")));
    }
    for cl in claims {
        let J::Arr(pair) = cl else {
            return Err(Fail::Format(FormatError::new("identity: each claim must be a [lhs, rhs] pair")));
        };
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("identity: each claim must be a [lhs, rhs] pair")));
        }
        let side = |i: usize| -> R<V<SymQ>> { eval(&se.ctx, &se.env, pair[i].str()) };
        sym_same(&side(0)?, &side(1)?, se.weights.as_ref())?;
    }
    Ok(())
}

/// Symbolic equality of runner values (scalars, or lists compared elementwise
/// with trailing zeros stripped, as in `same`).
fn sym_same(a: &V<SymQ>, b: &V<SymQ>, w: Option<&(Vec<(usize, u32)>, u64)>) -> R<()> {
    match (a, b) {
        (V::S(l), V::S(r)) => match w {
            Some((w, below)) => {
                let (Some(lp), Some(rp)) = (l.f.as_poly(), r.f.as_poly()) else {
                    return Err(Fail::Unsupported("truncated identity of non-polynomials".into()));
                };
                let res = lp.sub(rp)?.truncate_weighted(w, *below);
                if res.is_zero_poly() {
                    Ok(())
                } else {
                    Err(KernelError::new(ErrorCode::IdentityFails, format!("truncated residue {res}")).into())
                }
            }
            None => Ok(mpoly::identity(&l.f, &r.f)?),
        },
        (V::L(x), V::L(y)) => {
            let zero = |v: &V<SymQ>| matches!(v, V::S(s) if s.is_zero());
            let trim = |v: &[V<SymQ>]| -> usize {
                let mut n = v.len();
                while n > 0 && zero(&v[n - 1]) {
                    n -= 1;
                }
                n
            };
            let n = trim(x).max(trim(y));
            let z = V::S(SymQ::from_int(
                &match x.first().or(y.first()) {
                    Some(V::S(s)) => s.c.clone(),
                    _ => Rc::new(SymCtx { hyps: vec![], certs: vec![] }),
                },
                0,
            )?);
            for i in 0..n {
                sym_same(x.get(i).unwrap_or(&z), y.get(i).unwrap_or(&z), w)?;
            }
            Ok(())
        }
        (V::L(x), s @ V::S(_)) | (s @ V::S(_), V::L(x)) if x.len() == 1 => sym_same(&x[0], s, w),
        _ => Err(KernelError::new(ErrorCode::IdentityFails, "scalar vs list").into()),
    }
}
