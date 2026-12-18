use std::collections::BTreeMap;

use crate::checker::common::{E, J};
use crate::{ErrorCode, FormatError, KernelError, Rat};

use super::domains::{chk, parse_qctx, parse_rat_str, QCtx};
use super::eval::parse_expr_alg;
use super::value::{mismatch, Fail, R};

/// A kernel-typed value: `Z[w]@g` with a kind, or a point (list of `Z`).
#[derive(Clone)]
enum TV {
    S(crate::Z),
    P(Vec<crate::Z>),
}

fn parse_grain(s: &str) -> R<crate::Grain> {
    use crate::Grain;
    let (base, den) = match s.split_once('/') {
        Some((b, d)) => (b.trim(), Some(d.trim().parse::<u64>().map_err(|_| Fail::Mismatch(format!("grain {s}")))?)),
        None => (s.trim(), None),
    };
    let mut g = Grain::one();
    if base != "1" && !base.is_empty() {
        let (u, e) = match base.split_once('^') {
            Some((u, e)) => (u, e.parse::<i32>().map_err(|_| Fail::Mismatch(format!("grain {s}")))?),
            None => (base, 1),
        };
        g = g.mul(&Grain::unit(u)?.pow(e)?)?;
    }
    if let Some(d) = den {
        g = g.per(d)?;
    }
    Ok(g)
}

fn parse_kind(s: &str, declared_grain: &crate::Grain) -> R<crate::Kind> {
    use crate::{presets, Grain, Kind};
    let base_u = declared_grain.sqrt_exact().unwrap_or_else(Grain::one);
    Ok(match s {
        "none" => Kind::None,
        "axis" => Kind::Axis(0),
        "path" => Kind::Path,
        "quad_b" => Kind::Quad(presets::blue(base_u)?.id()),
        "quad_r" => Kind::Quad(presets::red(base_u)?.id()),
        "quad_g" => Kind::Quad(presets::green(base_u)?.id()),
        "quad_m" | "quad_M" => Kind::Quad(presets::hexagonal(base_u)?.id()),
        o => {
            if let Some(rest) = o.strip_prefix("axis:") {
                let idx: usize = rest.parse().map_err(|_| Fail::Unsupported(format!("kind {o}")))?;
                Kind::Axis(idx)
            } else {
                return Err(Fail::Unsupported(format!("kind {o}")));
            }
        }
    })
}

fn typed_ev(env: &BTreeMap<String, TV>, e: &E) -> R<TV> {
    use crate::Z;
    let sc = |v: TV| -> R<Z> {
        match v {
            TV::S(z) => Ok(z),
            TV::P(_) => mismatch("expected a scalar".into()),
        }
    };
    let pt = |v: TV| -> R<Vec<Z>> {
        match v {
            TV::P(p) => Ok(p),
            TV::S(_) => mismatch("expected a point".into()),
        }
    };
    Ok(match e {
        E::Int(n) => TV::S(Z::lit(*n)?),
        E::Name(n) => env.get(n).cloned().ok_or_else(|| Fail::Mismatch(format!("unbound {n}")))?,
        E::Neg(x) => TV::S(sc(typed_ev(env, x)?)?.neg()),
        E::List(xs) => TV::P(xs.iter().map(|x| sc(typed_ev(env, x)?)).collect::<R<_>>()?),
        E::Bin('^', a, b) => {
            let E::Int(k) = &**b else { return Err(Fail::Unsupported("non-literal exponent".into())) };
            let exp = u32::try_from(*k).map_err(|_| {
                Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("exponent {k} out of u32 range")))
            })?;
            TV::S(sc(typed_ev(env, a)?)?.pow(exp)?)
        }
        E::Bin(op, a, b) => {
            let (x, y) = (sc(typed_ev(env, a)?)?, sc(typed_ev(env, b)?)?);
            TV::S(match op {
                '+' => x.add(&y)?,
                '-' => x.sub(&y)?,
                '*' => x.mul(&y)?,
                o => return Err(Fail::Unsupported(format!("typed op {o}"))),
            })
        }
        E::Call(f, args) => {
            let a: Vec<TV> = args.iter().map(|x| typed_ev(env, x)).collect::<R<_>>()?;
            let a2 = |a: &[TV]| -> R<(Vec<Z>, Vec<Z>)> {
                if a.len() != 2 {
                    return Err(Fail::Format(FormatError::new(format!("{f} takes 2 arguments, got {}", a.len()))));
                }
                Ok((pt(a[0].clone())?, pt(a[1].clone())?))
            };
            use crate::kernel::measure::{self as ms, Pt};
            use crate::{presets, Grain, SiteId};
            TV::S(match f.as_str() {
                "Q_b" => {
                    let (p, q) = a2(&a)?;
                    let u = p.first().map(|z| z.grain().clone()).unwrap_or_else(Grain::one);
                    let form = presets::blue(u)?;
                    form.quad(&Pt::new(SiteId::HOMOGENEOUS, p)?, &Pt::new(SiteId::HOMOGENEOUS, q)?)?
                }
                "Q_r" => {
                    let (p, q) = a2(&a)?;
                    let u = p.first().map(|z| z.grain().clone()).unwrap_or_else(Grain::one);
                    let form = presets::red(u)?;
                    form.quad(&Pt::new(SiteId::HOMOGENEOUS, p)?, &Pt::new(SiteId::HOMOGENEOUS, q)?)?
                }
                "Q_g" => {
                    let (p, q) = a2(&a)?;
                    let u = p.first().map(|z| z.grain().clone()).unwrap_or_else(Grain::one);
                    let form = presets::green(u)?;
                    form.quad(&Pt::new(SiteId::HOMOGENEOUS, p)?, &Pt::new(SiteId::HOMOGENEOUS, q)?)?
                }
                "path" => {
                    let (p, q) = a2(&a)?;
                    ms::path(&Pt::new(SiteId::HOMOGENEOUS, p)?, &Pt::new(SiteId::HOMOGENEOUS, q)?)?
                }
                "regrain" => {
                    if a.len() != 2 {
                        return Err(Fail::Format(FormatError::new(format!(
                            "regrain takes 2 arguments, got {}",
                            a.len()
                        ))));
                    }
                    let m = sc(a[0].clone())?.value();
                    sc(a[1].clone())?.regrain(u64::try_from(m).map_err(|_| Fail::Mismatch("regrain factor".into()))?)?
                }
                o => return Err(Fail::Unsupported(format!("typed function {o}"))),
            })
        }
        E::Index(..) => return Err(Fail::Unsupported("typed indexing".into())),
    })
}

/// `compute` with `types{inputs, declare}`: evaluated with the kernel's own
/// `Z[w]@g` + kind discipline (width rules, KindMismatch before GrainMismatch).
/// A declared type is a check: kind, then grain, then width (declared narrower
/// than the derived width is WidthMismatch; narrowing must be explicit).
pub(super) fn m_compute_typed(c: &J) -> R<()> {
    use crate::Z;
    let Some(types) = c.get("types") else {
        return Err(Fail::Format(FormatError::new("typed compute missing 'types'")));
    };
    if c.get("defs").is_some() || c.get("decimal").is_some() || c.get("inverse_witness").is_some() {
        return Err(Fail::Unsupported("typed compute does not support defs/decimal/inverse_witness".into()));
    }
    let dom_ctx: Option<QCtx> = match c.get("domain") {
        Some(d) => {
            let g = d.get("grain").map(J::str).unwrap_or("Q");
            if matches!(g, "F" | "Zmod") {
                return Err(Fail::Unsupported(format!("typed compute does not support domain grain '{g}'")));
            }
            Some(parse_qctx(Some(d))?)
        }
        None => None,
    };
    let check_dom = |z: &Z| -> R<()> {
        if let Some(qc) = dom_ctx {
            chk(qc, Rat::from_int(z.value()))?;
        }
        Ok(())
    };
    let mut env: BTreeMap<String, TV> = BTreeMap::new();
    for (k, v) in c.get("inputs").map(J::obj).unwrap_or(&[]) {
        let t = types
            .get("inputs")
            .and_then(|t| t.get(k))
            .ok_or_else(|| Fail::Mismatch(format!("input {k} has no declared type")))?;
        if t.get("carrier").map_or("Z", J::str) != "Z" {
            return Err(Fail::Unsupported(format!("carrier {:?}", t.get("carrier").map(J::str))));
        }
        let w_i = t
            .get("width")
            .and_then(J::int)
            .ok_or_else(|| Fail::Format(FormatError::new(format!("input {k} missing width"))))?;
        let w = u32::try_from(w_i).map_err(|_| {
            Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("width {w_i} out of u32 range")))
        })?;
        let g = parse_grain(t.get("grain").map_or("1", J::str))?;
        let kind_opt = match t.get("kind").map(J::str) {
            Some(ks) => Some(parse_kind(ks, &g)?),
            None => None,
        };
        let mk = |x: &J| -> R<Z> {
            let mut z =
                Z::new(x.int().ok_or_else(|| Fail::Mismatch("typed input must be an integer".into()))?, w, g.clone())?;
            check_dom(&z)?;
            if let Some(kind) = kind_opt {
                z = z.with_kind(kind);
            }
            Ok(z)
        };
        env.insert(
            k.clone(),
            match v {
                J::Arr(xs) => TV::P(xs.iter().map(mk).collect::<R<_>>()?),
                x => TV::S(mk(x)?),
            },
        );
    }
    let eval_scalar = |expr_s: &str| -> R<Z> {
        let e = parse_expr_alg(expr_s)?;
        match typed_ev(&env, &e)? {
            TV::S(z) => Ok(z),
            TV::P(_) => Err(Fail::Mismatch(format!("expected scalar for '{expr_s}'"))),
        }
    };
    let mut nz_set: Vec<String> = Vec::new();
    for s in c.get("nonzero").map(J::arr).unwrap_or(&[]) {
        let expr_s = s.str();
        let val = eval_scalar(expr_s)?;
        if val.value() == 0 {
            return Err(Fail::Kernel(KernelError::new(
                ErrorCode::DivisionByZero,
                format!("nonzero hypothesis '{expr_s}' evaluates to 0"),
            )));
        }
        nz_set.push(expr_s.to_string());
    }
    if let Some(cert) = c.get("certificate") {
        if let Some(J::Arr(items)) = cert.get("factorization") {
            for item in items {
                let of_s = item.get("of").map(J::str).ok_or_else(|| {
                    Fail::Kernel(KernelError::new(
                        ErrorCode::CertificateInvalid(crate::CertDetail::Witness),
                        "factorization certificate missing 'of'",
                    ))
                })?;
                if !nz_set.iter().any(|x| x == of_s) {
                    return Err(Fail::Kernel(KernelError::new(
                        ErrorCode::CertificateInvalid(crate::CertDetail::Witness),
                        format!("factorization target '{of_s}' is not declared in nonzero"),
                    )));
                }
                let target = eval_scalar(of_s)?;
                let c_rat = match item.get("c") {
                    None => Rat::ONE,
                    Some(J::Num(s)) | Some(J::Str(s)) => parse_rat_str(s)
                        .map_err(|_| Fail::Format(FormatError::new(format!("invalid factorization.c '{s}'"))))?,
                    Some(other) => {
                        return Err(Fail::Format(FormatError::new(format!(
                            "factorization.c must be an integer or 'p/q', got {other:?}"
                        ))));
                    }
                };
                let mut prod = c_rat;
                for f in item.get("factors").map(J::arr).unwrap_or(&[]) {
                    let fv = eval_scalar(f.str())?.value();
                    prod = prod.mul(Rat::from_int(fv))?;
                }
                if prod != Rat::from_int(target.value()) {
                    return Err(Fail::Kernel(KernelError::new(
                        ErrorCode::CertificateInvalid(crate::CertDetail::Witness),
                        format!("factorization of '{of_s}': product {prod} != {}", target.value()),
                    )));
                }
            }
        }
    }
    for l in c.get("let").map(J::arr).unwrap_or(&[]) {
        let pair = l.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("let entry must be a [name, expr] pair")));
        }
        let (name, src) = (pair[0].str().to_string(), pair[1].str());
        let v = typed_ev(&env, &parse_expr_alg(src)?)?;
        if let TV::S(z) = &v {
            check_dom(z)?;
        }
        if let (Some(d), TV::S(z)) = (types.get("declare").and_then(|d| d.get(&name)), &v) {
            if let Some(k) = d.get("kind") {
                if parse_kind(k.str(), z.grain())? != z.kind() {
                    return Err(KernelError::new(
                        ErrorCode::KindMismatch,
                        format!("{name}: declared kind {}, derived {:?}", k.str(), z.kind()),
                    )
                    .into());
                }
            }
            if let Some(g) = d.get("grain") {
                if &parse_grain(g.str())? != z.grain() {
                    return Err(KernelError::new(
                        ErrorCode::GrainMismatch,
                        format!("{name}: declared grain {}, derived {:?}", g.str(), z.grain()),
                    )
                    .into());
                }
            }
            if let Some(wj) = d.get("width") {
                let w_i = wj.int().ok_or_else(|| {
                    Fail::Format(FormatError::new(format!("{name}: declared width must be an integer")))
                })?;
                let w = u32::try_from(w_i).map_err(|_| {
                    Fail::Kernel(KernelError::new(
                        ErrorCode::WidthMismatch,
                        format!("{name}: declared width {w_i} out of range"),
                    ))
                })?;
                if w < z.width() {
                    return Err(KernelError::new(
                        ErrorCode::WidthMismatch,
                        format!("{name}: declared width {w} < derived {} (narrow explicitly)", z.width()),
                    )
                    .into());
                }
            }
        }
        env.insert(name, v);
    }
    for (k, want) in c.get("expect").map(J::obj).unwrap_or(&[]) {
        match env.get(k) {
            Some(TV::S(z)) if Some(z.value()) == want.int() => {}
            Some(TV::S(z)) => return mismatch(format!("{k} = {}, expected {want:?}", z.value())),
            _ => return mismatch(format!("{k} not computed as a scalar")),
        }
    }
    Ok(())
}

// ----------------------------------------------------------------------------- symbolic domain
