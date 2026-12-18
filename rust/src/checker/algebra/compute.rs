use std::collections::BTreeMap;

use crate::checker::common::{spec_v02_shapes, COMPARISONS, E, J};
use crate::{ErrorCode, Field, FormatError, Fp, KernelError, Rat};

use super::domains::{parse_domain_width, parse_qctx, Dom, QCtx, QW};
use super::eval::{eval, lit_value, parse_expr_alg, run_lets, Ev};
use super::typed_compute::m_compute_typed;
use super::value::{mismatch, same, scalar, show, Fail, R, V};
use super::zmod::m_compute_zmod;

/// Dispatch on a domain spec.
pub(super) fn with_domain<T>(d: Option<&J>, q: impl FnOnce(QCtx) -> R<T>, f: impl FnOnce(Field) -> R<T>) -> R<T> {
    let grain = match d.and_then(|d| d.get("grain")) {
        None => "Q",
        Some(J::Str(s)) => s.as_str(),
        Some(_) => return Err(Fail::Format(FormatError::new("domain.grain must be a string"))),
    };
    if grain == "F" {
        let Some(dj) = d else {
            return Err(Fail::Format(FormatError::new("F domain requires 'p'")));
        };
        let Some(pj) = dj.get("p") else {
            return Err(Fail::Format(FormatError::new("F domain missing required 'p'")));
        };
        let p_i = pj.int().ok_or_else(|| {
            Fail::Kernel(KernelError::new(ErrorCode::Overflow, "F domain modulus p out of u64 range"))
        })?;
        let p = u64::try_from(p_i).map_err(|_| {
            Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("F domain modulus {p_i} out of u64 range")))
        })?;
        let w = parse_domain_width(dj)?.unwrap_or(64);
        let field = Field::new(p, w)?;
        return f(field);
    }
    q(parse_qctx(d)?)
}

pub(super) fn m_compute(c: &J) -> R<()> {
    if c.get("types").is_some() {
        return m_compute_typed(c);
    }
    if let Some(d) = c.get("domain").filter(|d| d.get("grain").map(J::str) == Some("Zmod")) {
        return m_compute_zmod(c, d);
    }
    with_domain(c.get("domain"), |q| compute::<QW>(&q, c), |f| compute::<Fp>(&f, c))
}

/// v0.2 est literal `{est, n, bound}` (schema `est_value`): a bound is an interval
/// `[lo, hi]` or a registry estimator `{estimator, params}`. A missing bound is
/// `UndeclaredBound`. A half-width written in the claim is not a certificate
/// (A4.3): a bound object with keys other than `estimator`/`params` is a format
/// error (the schema closes it); extra `params` are schema-valid and ignored.
fn est_literal<F: Dom>(ctx: &F::Ctx, v: &J) -> R<crate::Est<Rat>> {
    use crate::{Bound, Est};
    let rat = |j: &J| -> R<Rat> {
        F::lit(ctx, j)?.to_rat().ok_or_else(|| Fail::Unsupported("Est literal outside a rational domain".into()))
    };
    let value = rat(v.get("est").unwrap_or(&J::Null))?;
    let n = v.get("n").and_then(J::int).ok_or_else(|| Fail::Unsupported("Est literal without n".into()))?;
    let n = u64::try_from(n).map_err(|_| KernelError::new(ErrorCode::NotInGrain, "Est n must be a Count"))?;
    let bound = match v.get("bound") {
        None => None,
        Some(J::Arr(iv)) if iv.len() == 2 => Some(Bound::Interval { lo: rat(&iv[0])?, hi: rat(&iv[1])? }),
        Some(b @ J::Obj(kv)) => {
            if let Some((k, _)) = kv.iter().find(|(k, _)| k != "estimator" && k != "params") {
                return Err(Fail::Format(FormatError::new(format!("est bound key '{k}': a bound object is {{estimator, params}} only (a bound written in a claim is not a certificate, A4.3)"))));
            }
            let name = b.get("estimator").map_or("", J::str);
            let entry = crate::library::estreg::lookup(name)
                .ok_or_else(|| Fail::Mismatch(format!("unknown estimator '{name}' (not in the registry)")))?;
            let ps = entry
                .params()
                .iter()
                .map(|p| {
                    b.get("params")
                        .and_then(|q| q.get(p))
                        .ok_or_else(|| Fail::Mismatch(format!("estimator '{name}' needs param '{p}'")))
                        .and_then(rat)
                })
                .collect::<R<Vec<Rat>>>()?;
            Some(entry.bound(&ps)?)
        }
        Some(o) => {
            return Err(Fail::Format(FormatError::new(format!(
                "est bound must be [lo, hi] or {{estimator, params}}, got {o:?}"
            ))))
        }
    };
    Ok(Est::from_parts(value, n, bound, "est")?)
}

fn names_in(e: &E, out: &mut Vec<String>) {
    match e {
        E::Name(n) => out.push(n.clone()),
        E::Neg(x) | E::Index(x, _) => names_in(x, out),
        E::Bin(_, a, b) => {
            names_in(a, out);
            names_in(b, out);
        }
        E::Call(_, xs) | E::List(xs) => xs.iter().for_each(|x| names_in(x, out)),
        E::Int(_) => {}
    }
}

/// v0.2 lets with Est inputs and the comparison builtins `le`/`lt`/`eq`
/// (`library::estcmp`, the one code path for exact values and estimates). A
/// top-level comparison yields a three-valued result; an Est or an
/// Undetermined used anywhere else is `EstimateAsExact` (`[undetermined]` for
/// the latter).
fn run_lets_v02<F: Dom>(
    c: &F::Ctx,
    lets: &J,
    env: &mut BTreeMap<String, V<F>>,
    ests: &BTreeMap<String, crate::Est<Rat>>,
    tris: &mut BTreeMap<String, crate::Tri>,
) -> R<()> {
    use crate::library::estcmp::{self, Span};
    for l in lets.arr() {
        let pair = l.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("let entry must be a [name, expr] pair")));
        }
        let (name, src) = (pair[0].str().to_string(), pair[1].str());
        let e = parse_expr_alg(src)?;
        if let E::Call(f, args) = &e {
            if COMPARISONS.contains(&f.as_str()) {
                if args.len() != 2 {
                    return Err(Fail::Format(FormatError::new(format!("{f} takes two arguments (v0.2 A4.4)"))));
                }
                let span = |a: &E| -> R<Span> {
                    if let E::Name(n) = a {
                        if let Some(est) = ests.get(n) {
                            return Ok(Span::of_est(est)?);
                        }
                        if tris.contains_key(n) {
                            return Err(Fail::Unsupported("comparison of a comparison result".into()));
                        }
                    }
                    let x = scalar(&Ev { c, env }.ev(a)?)?;
                    x.to_rat()
                        .map(Span::exact)
                        .ok_or_else(|| Fail::Unsupported("comparison outside a rational domain".into()))
                };
                let (x, y) = (span(&args[0])?, span(&args[1])?);
                let t = match f.as_str() {
                    "le" => estcmp::le(&x, &y)?,
                    "lt" => estcmp::lt(&x, &y)?,
                    _ => estcmp::eq(&x, &y)?,
                };
                tris.insert(name, t);
                continue;
            }
        }
        let mut ns = Vec::new();
        names_in(&e, &mut ns);
        for n in &ns {
            match tris.get(n) {
                Some(t) => {
                    t.holds()?;
                    return Err(Fail::Unsupported("a comparison result used in an expression".into()));
                }
                None if ests.contains_key(n) => {
                    return Err(KernelError::new(
                        ErrorCode::EstimateAsExact(None),
                        format!("Est '{n}' used as an exact value in {src:?}"),
                    )
                    .into());
                }
                None => {}
            }
        }
        let v = Ev { c, env: &*env }.ev(&e)?;
        env.insert(name, v);
    }
    Ok(())
}

pub(super) fn compute<F: Dom>(ctx: &F::Ctx, c: &J) -> R<()> {
    let mut env = BTreeMap::new();
    let mut ests = BTreeMap::new();
    let mut tris = BTreeMap::new();
    if let Some(inp) = c.get("inputs") {
        for (k, v) in inp.obj() {
            if spec_v02_shapes() && v.get("est").is_some() {
                ests.insert(k.clone(), est_literal::<F>(ctx, v)?);
                continue;
            }
            env.insert(k.clone(), lit_value::<F>(ctx, v)?);
        }
    }
    // `nonzero` hypotheses on concrete values are checked, not assumed.
    let mut nz_vals: Vec<F> = Vec::new();
    for h in c.get("nonzero").map(J::arr).unwrap_or(&[]) {
        let v = scalar(&eval(ctx, &env, h.str())?)?;
        if v.is_zero() {
            return mismatch(format!("nonzero hypothesis {} is false", h.str()));
        }
        nz_vals.push(v);
    }
    // Verify any declared certificate.factorization items against the concrete environment.
    for fc in c.get("certificate").and_then(|x| x.get("factorization")).map(J::arr).unwrap_or(&[]) {
        let of_src = fc
            .get("of")
            .ok_or_else(|| Fail::Format(FormatError::new("certificate.factorization item missing 'of'")))?
            .str();
        let of = scalar(&eval(ctx, &env, of_src)?)?;
        if !nz_vals.iter().any(|z| same(&V::S(z.clone()), &V::S(of.clone()))) {
            return Err(Fail::Format(FormatError::new(
                "certificate.factorization.of must be one of the claim's nonzero hypotheses",
            )));
        }
        let mut prod = match fc.get("c") {
            Some(j) => F::lit(ctx, j)?,
            None => F::from_int(ctx, 1)?,
        };
        let factors_j = fc
            .get("factors")
            .ok_or_else(|| Fail::Format(FormatError::new("certificate.factorization item missing 'factors'")))?
            .arr();
        for f in factors_j {
            let fv = scalar(&eval(ctx, &env, f.str())?)?;
            prod = prod.mul(&fv)?;
        }
        if !same(&V::S(prod), &V::S(of)) {
            return Err(KernelError::new(
                ErrorCode::CertificateInvalid(crate::CertDetail::Witness),
                format!("factorization certificate for {of_src} does not multiply out"),
            )
            .into());
        }
    }
    if spec_v02_shapes() {
        run_lets_v02(ctx, c.get("let").unwrap_or(&J::Null), &mut env, &ests, &mut tris)?;
        for (k, v) in c.get("expect").map(J::obj).unwrap_or(&[]) {
            if let Some(t) = tris.get(k) {
                // Undetermined never satisfies a claim: EstimateAsExact[undetermined]
                let got = t.holds()?;
                if !matches!(v, J::Bool(b) if *b == got) {
                    return mismatch(format!("{k} = {got} (certified), expected {v:?}"));
                }
            }
        }
    } else {
        run_lets(ctx, c.get("let").unwrap_or(&J::Null), &mut env)?;
    }
    if let Some(exp) = c.get("expect") {
        for (k, v) in exp.obj().iter().filter(|(k, _)| !tris.contains_key(k)) {
            let want = lit_value(ctx, v)?;
            let got = env.get(k).ok_or_else(|| Fail::Mismatch(format!("{k} not computed")))?;
            if !same(got, &want) {
                return mismatch(format!("{k} = {}, expected {}", show(got), show(&want)));
            }
        }
    }
    if c.get("decimal").is_some() {
        return Err(Fail::Unsupported("decimal display check".into()));
    }
    Ok(())
}
