use crate::checker::common::{self, closed_objects, spec_v011, spec_v02_shapes, J};
use crate::FormatError;

use super::compute::m_compute;
use super::grid::m_grid;
use super::order::{bits, m_conv_pair_v02, m_order, m_order_v02};
use super::process::m_process;
use super::sos::{m_sos, symbolic};
use super::symbolic_domain::m_identity;
use super::value::{mismatch, Fail, R};

/// Fields this runner does not implement. An entry using one is SKIP, never a
/// silent pass (ignoring a field could accept what the suite rejects).
fn unsupported_fields(c: &J) -> Option<String> {
    let m = c.get("method").map(J::str).unwrap_or("");
    let d = c.get("domain").or_else(|| c.get("run").and_then(|r| r.get("domain")));
    if let Some(d) = d {
        let grain = d.get("grain").map(J::str).unwrap_or("Q");
        if let Some(wj) = d.get("width") {
            if let Some(w) = wj.int() {
                if grain == "Q" {
                    if w > 1024 {
                        return Some("width > 1024: exceeds 1024-bit BigInt ceiling".into());
                    }
                } else if w > 128 {
                    return Some("width > 128: scalar Z/N MAX_WIDTH is 128".into());
                }
            }
        }
    }
    // v0.2 est literals {est, n, bound} are supported; rel literals are not
    if m == "compute"
        && c.get("inputs").is_some_and(|i| {
            i.obj().iter().any(|(_, v)| matches!(v, J::Obj(_)) && !(spec_v02_shapes() && v.get("est").is_some()))
        })
    {
        return Some("structured inputs (rel / est literals)".into());
    }
    if m == "order" && c.get("expect").is_some() {
        return Some("order.expect not wired in this runner".into());
    }
    None
}

/// Suite-format rules (§4.1), checked before anything else.
fn format_check(c: &J) -> Result<(), FormatError> {
    if spec_v011() {
        closed_objects(c).map_err(FormatError::new)?;
    }
    // uses_hypotheses belongs to the certificate; at claim level it is a format error.
    if c.get("uses_hypotheses").is_some() {
        return Err(FormatError::new("claim-level uses_hypotheses (it belongs in certificate)"));
    }
    if let Some(ex) = c.get("certificate").and_then(|x| x.get("exhaustive")) {
        if !matches!(ex, J::Obj(_)) {
            return Err(FormatError::new(format!("exhaustive must be an object, got {ex:?}")));
        }
    }
    for b in c.get("blocks").map(J::arr).unwrap_or(&[]) {
        format_check(b)?;
    }
    Ok(())
}

/// Ok(true) = fully checked, Ok(false) = partially checked.
pub fn check(c: &J) -> R<bool> {
    format_check(c).map_err(Fail::Format)?;
    if spec_v02_shapes() {
        return check_v02(c);
    }
    check_lowered(c)
}

/// GRANUM_SPEC=0.2: order / conv_pair use the v0.2 slot forms (kind checked before
/// anything else); `process.step {map}` is lowered to the map; the rest is the
/// v0.1.1 path.
fn check_v02(c: &J) -> R<bool> {
    match c.get("method").map(J::str).unwrap_or("") {
        "order" => m_order_v02(c).map(|()| true),
        "conv_pair" => m_conv_pair_v02(c).map(|()| true),
        "process" => match c.get("step").and_then(|st| st.get("map")) {
            Some(map) => {
                let kv = c
                    .obj()
                    .iter()
                    .map(|(k, v)| (k.clone(), if k == "step" { map.clone() } else { v.clone() }))
                    .collect();
                check_lowered(&J::Obj(kv))
            }
            None if c.get("step").is_some_and(|st| st.get("rule").is_some() || matches!(st, J::Str(_))) => {
                Err(Fail::Unsupported("named-rule process step (rule registry not defined in v0.2)".into()))
            }
            None => check_lowered(c),
        },
        _ => check_lowered(c),
    }
}

fn check_lowered(c: &J) -> R<bool> {
    if let Some(why) = unsupported_fields(c) {
        return Err(Fail::Unsupported(why));
    }
    match c.get("method").map(J::str).unwrap_or("") {
        "compute" => m_compute(c).map(|_| true),
        "grid" => m_grid(c).map(|_| true),
        "order" => m_order(c).map(|_| true),
        "conv_pair" => {
            let pj = c.get("P").ok_or_else(|| Fail::Format(FormatError::new("conv_pair: missing required 'P'")))?;
            let sj = c.get("S").ok_or_else(|| Fail::Format(FormatError::new("conv_pair: missing required 'S'")))?;
            let p = crate::Order::order(bits(pj)?)?;
            let st = crate::StrictOrder::strict_order(bits(sj)?)?;
            crate::conv_pair(&p, &st)?;
            Ok(true)
        }
        "process" => m_process(c),
        "all" => {
            let Some(J::Arr(subs)) = c.get("checks") else {
                return Err(Fail::Format(FormatError::new("all: 'checks' must be a non-empty array")));
            };
            if subs.is_empty() {
                return Err(Fail::Format(FormatError::new("all: 'checks' must be non-empty")));
            }
            let mut all = true;
            let mut any = false;
            for sub in subs {
                match check(sub) {
                    Ok(full) => {
                        any = true;
                        all &= full;
                    }
                    Err(Fail::Unsupported(_)) => all = false,
                    Err(e) => return Err(e),
                }
            }
            if any {
                Ok(all)
            } else {
                Err(Fail::Unsupported("no supported sub-check".into()))
            }
        }
        "reject" => {
            let want = c
                .get("expect_error")
                .ok_or_else(|| Fail::Format(FormatError::new("reject: missing required 'expect_error'")))?
                .str();
            let inner =
                c.get("inner").ok_or_else(|| Fail::Format(FormatError::new("reject: missing required 'inner'")))?;
            match check(inner) {
                Err(Fail::Kernel(e)) => {
                    if e.code.name() != want {
                        return mismatch(format!("raised {}, expected {want}: {e}", e.code));
                    }
                    if let Some(st) = c.get("expect_at_step").and_then(J::int) {
                        if e.step.map(i128::from) != Some(st) {
                            return mismatch(format!("error at step {:?}, expected {st}", e.step));
                        }
                    }
                    if let Some(d) = c.get("expect_detail") {
                        // v0.2: a KindMismatch A1 path is compared exactly as written; everything else by tag
                        common::detail_matches(d.str(), &e).map_err(Fail::Mismatch)?;
                    }
                    if let Some(ce) = c.get("expect_counterexample") {
                        let J::Obj(kv) = ce else {
                            return Err(Fail::Format(FormatError::new("expect_counterexample must be an object")));
                        };
                        let mut want = Vec::with_capacity(kv.len());
                        for (k, v) in kv {
                            let vi = v.int().ok_or_else(|| {
                                Fail::Format(FormatError::new(format!(
                                    "expect_counterexample['{k}'] must be an integer"
                                )))
                            })?;
                            want.push(vi);
                        }
                        if e.counterexample.as_deref() != Some(&want[..]) {
                            return mismatch(format!("counterexample {:?}, expected {want:?}", e.counterexample));
                        }
                    }
                    Ok(true)
                }
                Err(Fail::Unsupported(u)) => Err(Fail::Unsupported(u)),
                Err(Fail::Format(f)) => {
                    mismatch(format!("inner entry refused as malformed ({f}) instead of raising {want}"))
                }
                Err(Fail::Mismatch(m)) => mismatch(format!("inner check mismatched instead of raising {want}: {m}")),
                Ok(_) => mismatch(format!("inner check succeeded but {want} was required")),
            }
        }
        "identity" => symbolic(m_identity(c)).map(|_| true),
        "sos" => symbolic(m_sos(c)).map(|_| true),
        "sos_multi" => {
            let Some(J::Arr(blocks)) = c.get("blocks") else {
                return Err(Fail::Format(FormatError::new("sos_multi: 'blocks' must be a non-empty array")));
            };
            if blocks.is_empty() {
                return Err(Fail::Format(FormatError::new("sos_multi: 'blocks' must be non-empty")));
            }
            for b in blocks {
                symbolic(m_sos(b))?;
            }
            Ok(true)
        }
        "mset" => Err(Fail::Unsupported("mset: Box[w] not in v0".into())),
        m => Err(Fail::Unsupported(format!("method {m}"))),
    }
}
