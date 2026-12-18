//! v0.3 checker: symmetry, transport, and finite abstraction claims.
//!
//! Methods: `symmetry`, `transport`, `abstraction` (see
//! `schemas/granum_v0.3.schema.json`). Every verdict comes from the sealed
//! kernel/library certificates; expectations that disagree with the exact result
//! are mismatches, never silent passes.

use crate::kernel::bigint::BigInt;
use crate::kernel::error::KResult;
use crate::kernel::finset::Set;
use crate::kernel::grain::{Grain, SiteId};
use crate::kernel::measure::Form;
use crate::kernel::order::Order;
use crate::kernel::projection::Projection;
use crate::kernel::relation::Rel;
use crate::kernel::scalar::Z;
use crate::library::abstraction::{
    alexandrov_profile, decimate, order_volume_count, CoarsenCert, CoarsenMode, CongruenceCert, FiniteMachine,
    NondetQuotient,
};
use crate::library::rat::Rat;
use crate::library::symmetry::{presets, GrainMatrix, SiteSpec, Space, SymCert, SymKind, TransportCert, TransportEdge};
use crate::{Bound, ErrorCode, FormatError, KernelError};

use super::algebra::Fail;
use super::common::J;

type R<T> = Result<T, Fail>;

fn fmt_err<T>(m: impl Into<String>) -> R<T> {
    Err(Fail::Format(FormatError::new(m)))
}

fn mism<T>(m: impl Into<String>) -> R<T> {
    Err(Fail::Mismatch(m.into()))
}

/// True iff `c` is a v0.3 claim (directly or wrapped in `reject`).
pub fn is_v03(c: &J) -> bool {
    let m = c.get("method").map(J::str).unwrap_or("");
    if matches!(m, "symmetry" | "transport" | "abstraction") {
        return true;
    }
    m == "reject" && c.get("inner").is_some_and(is_v03)
}

fn closed(o: &J, allowed: &[&str], what: &str) -> R<()> {
    for (k, _) in o.obj() {
        if !allowed.contains(&k.as_str()) {
            return fmt_err(format!("{what}: unknown field '{k}'"));
        }
    }
    Ok(())
}

fn req<'a>(o: &'a J, k: &str, what: &str) -> R<&'a J> {
    o.get(k).ok_or_else(|| Fail::Format(FormatError::new(format!("{what}: missing required '{k}'"))))
}

fn idx(j: &J, what: &str) -> R<usize> {
    match j.int() {
        Some(v) if v >= 0 => usize::try_from(v).map_err(|_| Fail::Format(FormatError::new(format!("{what}: integer too large")))),
        _ => fmt_err(format!("{what}: expected a non-negative integer")),
    }
}

// ----------------------------------------------------------------------------- exact rationals

fn big(s: &str) -> R<BigInt> {
    BigInt::from_decimal(s).map_err(|_| Fail::Format(FormatError::new(format!("invalid integer '{s}'"))))
}

fn rat(j: &J) -> R<Rat> {
    let s = match j {
        J::Num(n) => n.clone(),
        J::Str(s) => s.clone(),
        _ => return fmt_err("expected a rational (integer or 'p/q' string)"),
    };
    let (n, d) = match s.split_once('/') {
        Some((a, b)) => (a.to_string(), b.to_string()),
        None => (s.clone(), "1".to_string()),
    };
    let digits_ok = |t: &str, sign: bool| {
        let t = if sign { t.strip_prefix('-').unwrap_or(t) } else { t };
        !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit())
    };
    if !digits_ok(&n, true) || !digits_ok(&d, false) {
        return fmt_err(format!("invalid rational '{s}'"));
    }
    Ok(Rat::ratio_big(big(&n)?, big(&d)?)?)
}

fn is_integer_rat(r: Rat) -> bool {
    r.den_big().is_one()
}

/// Value and declared grain; grain `None` for a bare zero.
fn grained(j: &J) -> R<(Rat, Option<Grain>)> {
    match j {
        J::Num(n) if n == "0" => Ok((Rat::ZERO, None)),
        J::Str(s) if s == "0" => Ok((Rat::ZERO, None)),
        J::Str(s) => {
            let Some((v, g)) = s.split_once('@') else {
                return fmt_err(format!("nonzero grained entry '{s}' must carry '@grain'"));
            };
            Ok((rat(&J::Str(v.to_string()))?, Some(Grain::parse(g)?)))
        }
        J::Obj(_) => {
            closed(j, &["val", "grain"], "grained entry")?;
            let v = rat(req(j, "val", "grained entry")?)?;
            let g = Grain::parse(req(j, "grain", "grained entry")?.str())?;
            Ok((v, Some(g)))
        }
        _ => fmt_err("invalid grained entry"),
    }
}

fn grain_list(j: &J, what: &str) -> R<Vec<Grain>> {
    let a = j.arr();
    if a.is_empty() {
        return fmt_err(format!("{what}: axes must be a non-empty array"));
    }
    a.iter().map(|g| Ok(Grain::parse(g.str())?)).collect()
}

fn gmatrix(j: &J, rows: &[Grain], cols: &[Grain]) -> R<GrainMatrix> {
    let mut entries = Vec::new();
    for row in j.arr() {
        let mut r = Vec::new();
        for e in row.arr() {
            r.push(grained(e)?);
        }
        entries.push(r);
    }
    if entries.is_empty() {
        return fmt_err("matrix must be a non-empty array of rows");
    }
    Ok(GrainMatrix::new(rows.to_vec(), cols.to_vec(), entries)?)
}

fn stencil(j: &J) -> R<Vec<Vec<i128>>> {
    let mut out = Vec::new();
    for v in j.arr() {
        let mut row = Vec::new();
        for x in v.arr() {
            match x.int() {
                Some(i) => row.push(i),
                None => return fmt_err("stencil entries must be integers"),
            }
        }
        out.push(row);
    }
    Ok(out)
}

fn form_spec(f: &J, axes: &[Grain]) -> R<Form> {
    let tag = f.get("tag").map(|t| t.str().to_string());
    if let Some(p) = f.get("preset") {
        closed(f, &["preset", "grain", "tag"], "form")?;
        let g = Grain::parse(req(f, "grain", "form")?.str())?;
        let form = match p.str() {
            "blue" => presets::blue(g),
            "red" => presets::red(g),
            "green" => presets::green(g),
            "hyperbolic" => presets::hyperbolic(g),
            "hexagonal" => presets::hexagonal(g),
            other => return fmt_err(format!("unknown form preset '{other}'")),
        }?;
        if form.axis_grains() != axes {
            return Err(Fail::Kernel(KernelError::new(
                ErrorCode::GrainMismatch,
                "site axes differ from preset form axis grains",
            )));
        }
        return Ok(form);
    }
    closed(f, &["grain", "M", "tag"], "form")?;
    let target = Grain::parse(req(f, "grain", "form")?.str())?;
    let m = req(f, "M", "form")?;
    let mut entries = Vec::new();
    for row in m.arr() {
        let mut r = Vec::new();
        for e in row.arr() {
            let (v, g) = grained(e)?;
            if !is_integer_rat(v) {
                return fmt_err("form_spec.M entries must be grained integers");
            }
            let Some(vi) = v.num_big().to_i128() else {
                return fmt_err("form_spec.M entry exceeds i128");
            };
            r.push(Z::new(vi, 64, g.unwrap_or_else(Grain::one))?);
        }
        entries.push(r);
    }
    Ok(Form::new(tag, axes.to_vec(), target, entries)?)
}

fn site_spec(s: &J) -> R<SiteSpec> {
    closed(s, &["axes", "form", "stencil", "sites"], "site")?;
    let axes = grain_list(req(s, "axes", "site")?, "site")?;
    let form = form_spec(req(s, "form", "site")?, &axes)?;
    let st = match s.get("stencil") {
        Some(t) => Some(stencil(t)?),
        None => None,
    };
    Ok(SiteSpec::new(form, st)?)
}

fn space(s: &J) -> R<Space> {
    if let Some(sites) = s.get("sites").filter(|x| matches!(x, J::Arr(_))) {
        closed(s, &["sites"], "space")?;
        let mut v = Vec::new();
        for x in sites.arr() {
            v.push(site_spec(x)?);
        }
        return Ok(Space::new(v)?);
    }
    Ok(Space::new(vec![site_spec(s)?])?)
}

fn site_axes(sp: &Space, s: SiteId) -> R<Vec<Grain>> {
    Ok(sp.site(s)?.axis_grains().to_vec())
}

fn mshow(m: &GrainMatrix) -> String {
    let rows: Vec<String> = m
        .entries()
        .iter()
        .map(|r| format!("[{}]", r.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")))
        .collect();
    format!("[{}]", rows.join(", "))
}

// ----------------------------------------------------------------------------- symmetry / transport

fn m_symmetry(c: &J) -> R<bool> {
    closed(c, &["method", "space", "site", "kind", "generators", "expect"], "symmetry")?;
    let sp = space(req(c, "space", "symmetry")?)?;
    let site = SiteId(idx(req(c, "site", "symmetry")?, "symmetry.site")?);
    let lattice = match req(c, "kind", "symmetry")?.str() {
        "lattice" => true,
        "rational" => false,
        k => return fmt_err(format!("symmetry.kind must be 'lattice' or 'rational', got '{k}'")),
    };
    let axes = site_axes(&sp, site)?;
    let mut gens = Vec::new();
    for g in req(c, "generators", "symmetry")?.arr() {
        gens.push(gmatrix(g, &axes, &axes)?);
    }
    let ex = c.get("expect");
    let want_order = match ex.and_then(|e| e.get("group_order")) {
        Some(o) => Some(idx(o, "expect.group_order")?),
        None => None,
    };
    let cert = SymCert::verify(&sp, site, lattice, gens, want_order)?;
    if let Some(e) = ex {
        closed(e, &["group_order", "regrain_factor"], "symmetry.expect")?;
        if let Some(rf) = e.get("regrain_factor") {
            let want = big(&rf.int().map_or_else(|| rf.str().to_string(), |i| i.to_string()))?;
            let got = match cert.kind() {
                SymKind::Lattice => BigInt::ONE,
                SymKind::Rational { regrain_factor } => *regrain_factor,
            };
            if got != want {
                return mism(format!("regrain_factor {got}, expected {want}"));
            }
        }
    }
    Ok(true)
}

fn m_transport(c: &J) -> R<bool> {
    closed(c, &["method", "space", "edges", "expect"], "transport")?;
    let sp = space(req(c, "space", "transport")?)?;
    let mut edges = Vec::new();
    for e in req(c, "edges", "transport")?.arr() {
        closed(e, &["from", "to", "map"], "transport edge")?;
        let from = SiteId(idx(req(e, "from", "edge")?, "edge.from")?);
        let to = SiteId(idx(req(e, "to", "edge")?, "edge.to")?);
        let map = gmatrix(req(e, "map", "edge")?, &site_axes(&sp, to)?, &site_axes(&sp, from)?)?;
        edges.push(TransportEdge { from, to, map });
    }
    let cert = TransportCert::verify(&sp, edges)?;
    if let Some(ex) = c.get("expect") {
        closed(ex, &["flat_loop", "holonomy"], "transport.expect")?;
        if let Some(f) = ex.get("flat_loop") {
            let J::Bool(want) = f else { return fmt_err("expect.flat_loop must be a boolean") };
            let got = cert.is_flat_loop()?;
            if got != *want {
                return mism(format!("flat_loop {got}, expected {want}; holonomy {}", mshow(cert.total_map())));
            }
        }
        if let Some(h) = ex.get("holonomy") {
            let got = cert.holonomy()?;
            let want = gmatrix(h, got.row_grains(), got.col_grains())?;
            if got.entries() != want.entries() {
                return mism(format!("holonomy {}, expected {}", mshow(got), mshow(&want)));
            }
        }
    }
    Ok(true)
}

// ----------------------------------------------------------------------------- abstraction

fn projection(p: &J) -> R<Projection> {
    closed(p, &["codomain", "map", "mode", "dropped"], "projection")?;
    let k = idx(req(p, "codomain", "projection")?, "projection.codomain")?;
    let mut map = Vec::new();
    for x in req(p, "map", "projection")?.arr() {
        map.push(idx(x, "projection.map")?);
    }
    let mode = req(p, "mode", "projection")?.str();
    let dropped = p.get("dropped").map(|d| d.str().to_string());
    let pi = Projection::new(k, map)?;
    match mode {
        "lossy" => {
            pi.classify_lossy(64, dropped.unwrap_or_default())?;
        }
        "recoverable" => {
            pi.classify_recoverable(64)?;
        }
        _ => return fmt_err("projection.mode must be 'recoverable' or 'lossy'"),
    }
    Ok(pi)
}

fn usize_table(j: &J, what: &str) -> R<Vec<Vec<usize>>> {
    if !matches!(j, J::Arr(_)) {
        return fmt_err(format!("{what}: expected an array"));
    }
    let mut t = Vec::new();
    for row in j.arr() {
        let mut r = Vec::new();
        for x in row.arr() {
            r.push(idx(x, what)?);
        }
        t.push(r);
    }
    Ok(t)
}

fn machine(step: &J) -> R<FiniteMachine> {
    let t = usize_table(step, "step")?;
    let m = t.first().map_or(0, Vec::len);
    if t.is_empty() || m == 0 {
        return fmt_err("step must be a non-empty table");
    }
    Ok(FiniteMachine::new(t.len(), m, t)?)
}

fn order_of(j: &J) -> R<Order> {
    let mut m = Vec::new();
    for row in j.arr() {
        m.push(row.arr().iter().map(|x| x.int() == Some(1)).collect::<Vec<bool>>());
    }
    Ok(Order::order(Rel::from_matrix(&m)?)?)
}

fn order_matrix(o: &Order) -> KResult<Vec<Vec<bool>>> {
    let mut m = Vec::new();
    for x in 0..o.n() {
        let mut r = Vec::new();
        for y in 0..o.n() {
            r.push(o.le(x, y)?);
        }
        m.push(r);
    }
    Ok(m)
}

fn bool_matrix(j: &J) -> Vec<Vec<bool>> {
    j.arr().iter().map(|r| r.arr().iter().map(|x| x.int() == Some(1)).collect()).collect()
}

fn compare_quotient(ex: Option<&J>, q: &Order) -> R<bool> {
    if let Some(w) = ex.and_then(|e| e.get("quotient_order")) {
        if order_matrix(q)? != bool_matrix(w) {
            return mism("quotient_order differs from the certified coarse order");
        }
    }
    Ok(true)
}

fn m_abstraction(c: &J) -> R<bool> {
    closed(c, &["method", "projection", "target"], "abstraction")?;
    let t = req(c, "target", "abstraction")?;
    let kind = req(t, "kind", "target")?.str();
    let pi = match c.get("projection") {
        Some(p) => Some(projection(p)?),
        None => None,
    };
    let need_pi = || pi.clone().ok_or_else(|| Fail::Format(FormatError::new("abstraction: missing required 'projection'")));
    match kind {
        "congruence" => {
            closed(t, &["kind", "step", "expect"], "congruence")?;
            let mc = machine(req(t, "step", "congruence")?)?;
            let cert = CongruenceCert::verify(&mc, &need_pi()?)?;
            if let Some(q) = t.get("expect").and_then(|e| e.get("quotient_step")) {
                let want = usize_table(q, "quotient_step")?;
                let k = cert.projection().codomain();
                let m = cert.quotient().num_inputs();
                let mut got = Vec::new();
                for a in 0..k {
                    let mut r = Vec::new();
                    for i in 0..m {
                        r.push(cert.quotient().step(a, i)?);
                    }
                    got.push(r);
                }
                if got != want {
                    return mism(format!("quotient_step {got:?}, expected {want:?}"));
                }
            }
            Ok(true)
        }
        "nondet_quotient" => {
            closed(t, &["kind", "step", "observable", "active", "expect"], "nondet_quotient")?;
            let mc = machine(req(t, "step", "nondet_quotient")?)?;
            let p = need_pi()?;
            let k = p.codomain();
            let nq = NondetQuotient::from_projection(&mc, &p)?;
            let ex = t.get("expect");
            if let Some(tr) = ex.and_then(|e| e.get("transitions")) {
                let want: Vec<Vec<Vec<usize>>> =
                    tr.arr().iter().map(|r| usize_table(r, "transitions")).collect::<R<_>>()?;
                let m = mc.num_inputs();
                if want.len() != k {
                    return mism("transitions shape differs from the quotient");
                }
                for (a, row) in want.iter().enumerate() {
                    if row.len() != m {
                        return mism("transitions shape differs from the quotient");
                    }
                    for (i, set) in row.iter().enumerate() {
                        let got: Vec<usize> = nq.transitions(a, i)?.iter().collect();
                        let mut w = set.clone();
                        w.sort_unstable();
                        w.dedup();
                        if got != w {
                            return mism(format!("transitions[{a}][{i}] {got:?}, expected {w:?}"));
                        }
                    }
                }
            }
            if let Some(ivs) = ex.and_then(|e| e.get("intervals")) {
                let Some(obs_j) = t.get("observable") else {
                    return fmt_err("nondet_quotient: expect.intervals requires 'observable'");
                };
                let obs: Vec<Rat> = obs_j.arr().iter().map(rat).collect::<R<_>>()?;
                let active_list: Vec<Vec<usize>> = match t.get("active") {
                    Some(a) => usize_table(a, "active")?,
                    None => (0..k).map(|c| vec![c]).collect(),
                };
                if active_list.len() != ivs.arr().len() {
                    return mism("intervals count differs from active-set count");
                }
                for (row, want) in active_list.iter().zip(ivs.arr()) {
                    let active = Set::from_members(k, row)?;
                    let est = nq.observable_interval(&active, &obs)?;
                    let Bound::Interval { lo, hi } = est.bound() else {
                        return mism("observable_interval did not return an interval bound");
                    };
                    let w = want.arr();
                    let (Some(w0), Some(w1)) = (w.first(), w.get(1)) else {
                        return fmt_err("each interval expectation is [lo, hi]");
                    };
                    let (wl, wh) = (rat(w0)?, rat(w1)?);
                    if *lo != wl || *hi != wh {
                        return mism(format!("interval [{lo}, {hi}], expected [{wl}, {wh}]"));
                    }
                }
            }
            Ok(true)
        }
        "coarsen_order" => {
            closed(t, &["kind", "mode", "order", "inclusion", "expect"], "coarsen_order")?;
            let ord = order_of(req(t, "order", "coarsen_order")?)?;
            let mode = req(t, "mode", "coarsen_order")?.str();
            let ex = t.get("expect");
            match mode {
                "volume_only" => {
                    let v = order_volume_count(&ord, &need_pi()?, 64)?;
                    if let Some(cs) = ex.and_then(|e| e.get("counts")) {
                        let want: Vec<u128> =
                            cs.arr().iter().map(|x| idx(x, "counts").map(|u| u as u128)).collect::<R<_>>()?;
                        if v.counts() != want.as_slice() {
                            return mism(format!("counts {:?}, expected {want:?}", v.counts()));
                        }
                    }
                    Ok(true)
                }
                "decimate" => {
                    let inc: Vec<usize> =
                        req(t, "inclusion", "decimate")?.arr().iter().map(|x| idx(x, "inclusion")).collect::<R<_>>()?;
                    let d = decimate(&ord, &inc)?;
                    compare_quotient(ex, &d)
                }
                "weak_acyclic" | "strong_congruent" => {
                    let m = if mode == "weak_acyclic" { CoarsenMode::WeakAcyclic } else { CoarsenMode::StrongCongruent };
                    let cert = CoarsenCert::verify(&ord, &need_pi()?, m)?;
                    compare_quotient(ex, cert.coarse_order())
                }
                other => fmt_err(format!("unknown coarsen_order mode '{other}'")),
            }
        }
        "alexandrov_profile" => {
            closed(t, &["kind", "order", "event", "expect"], "alexandrov_profile")?;
            let ord = order_of(req(t, "order", "alexandrov_profile")?)?;
            let ev = idx(req(t, "event", "alexandrov_profile")?, "event")?;
            let (past, future) = alexandrov_profile(&ord, ev)?;
            if let Some(ex) = t.get("expect") {
                closed(ex, &["past_profile", "future_profile"], "alexandrov_profile.expect")?;
                for (key, got) in [("past_profile", &past), ("future_profile", &future)] {
                    if let Some(w) = ex.get(key) {
                        let want: Vec<usize> = w.arr().iter().map(|x| idx(x, key)).collect::<R<_>>()?;
                        if *got != want {
                            return mism(format!("{key} {got:?}, expected {want:?}"));
                        }
                    }
                }
            }
            Ok(true)
        }
        "vertex_transitive" => {
            closed(t, &["kind", "adjacency", "generators"], "vertex_transitive")?;
            let adj = usize_table(req(t, "adjacency", "vertex_transitive")?, "adjacency")?;
            let gens = usize_table(req(t, "generators", "vertex_transitive")?, "generators")?;
            crate::library::abstraction::verify_vertex_transitive(&adj, &gens)?;
            Ok(true)
        }
        other => fmt_err(format!("unknown abstraction target kind '{other}'")),
    }
}

/// Check a v0.3 claim (or a `reject` wrapping one).
pub fn check(c: &J) -> R<bool> {
    match c.get("method").map(J::str).unwrap_or("") {
        "symmetry" => m_symmetry(c),
        "transport" => m_transport(c),
        "abstraction" => m_abstraction(c),
        "reject" => {
            let want = req(c, "expect_error", "reject")?.str();
            let inner = req(c, "inner", "reject")?;
            match check(inner) {
                Err(Fail::Kernel(e)) => {
                    if e.code.name() != want {
                        return mism(format!("raised {}, expected {want}: {e}", e.code));
                    }
                    if let Some(d) = c.get("expect_detail") {
                        super::common::detail_matches(d.str(), &e).map_err(Fail::Mismatch)?;
                    }
                    Ok(true)
                }
                Err(Fail::Mismatch(m)) => mism(format!("inner check mismatched instead of raising {want}: {m}")),
                Err(f @ Fail::Format(_)) => Err(f),
                Err(u @ Fail::Unsupported(_)) => Err(u),
                Ok(_) => mism(format!("inner check succeeded but {want} was required")),
            }
        }
        m => Err(Fail::Unsupported(format!("method {m}"))),
    }
}
