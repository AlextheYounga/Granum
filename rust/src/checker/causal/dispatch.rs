use super::comparisons::jshow;
use super::compute::{m_compute, new_ctx};
use super::identity::m_identity;
use super::order::m_order;
use super::process::m_process;
use super::value::{ferr, kerr, m, need_order, slot_fail, state_matches, state_show, Fail, CV, R};
use crate::checker::common::{self, closed_objects, spec_v011, spec_v02_shapes, J};
use crate::{conv_pair, ErrorCode};

pub fn check(c: &J) -> R<()> {
    if c.get("uses_hypotheses").is_some() {
        return ferr("claim-level uses_hypotheses (it belongs in certificate)");
    }
    if spec_v011() {
        closed_objects(c).map_err(|e| Fail::F(crate::FormatError::new(e)))?;
    }
    match c.get("method").map(J::str).unwrap_or("") {
        "compute" => m_compute(c),
        "order" => m_order(c),
        "identity" => m_identity(c),
        "conv_pair" if spec_v02_shapes() => {
            let k = c.get("construct");
            for (x, strict) in [("P", false), ("S", true)] {
                common::precheck_slot(c.get(x), k.and_then(|k| k.get(x)), strict, &format!("conv_pair.{x}"))
                    .map_err(slot_fail)?;
            }
            let p =
                common::fill_slot(c.get("P"), k.and_then(|k| k.get("P")), false, "conv_pair.P").map_err(slot_fail)?;
            let s =
                common::fill_slot(c.get("S"), k.and_then(|k| k.get("S")), true, "conv_pair.S").map_err(slot_fail)?;
            match (p, s) {
                (common::Sealed::Order(p), common::Sealed::Strict(s)) => Ok(conv_pair(&p, &s)?),
                _ => kerr(ErrorCode::KindMismatch, "conv_pair needs (Order, StrictOrder)"),
            }
        }
        "conv_pair" => {
            let cx = new_ctx(c)?;
            let pv = cx.eval_str(
                c.get("P").ok_or_else(|| Fail::F(crate::FormatError::new("check missing required 'P'")))?.str(),
            )?;
            let CV::Strict(sv) = cx.eval_str(
                c.get("S").ok_or_else(|| Fail::F(crate::FormatError::new("check missing required 'S'")))?.str(),
            )?
            else {
                return kerr(ErrorCode::UncertifiedOrder, "conv_pair: S must be a StrictOrder");
            };
            conv_pair(need_order(&pv)?, &sv)?;
            Ok(())
        }
        "process" => m_process(c),
        "all" => {
            let Some(J::Arr(subs)) = c.get("checks") else {
                return ferr("all: 'checks' must be a non-empty array");
            };
            if subs.is_empty() {
                return ferr("all: 'checks' must be non-empty");
            }
            for sub in subs {
                check(sub)?;
            }
            Ok(())
        }
        "reject" => {
            let want = c
                .get("expect_error")
                .ok_or_else(|| Fail::F(crate::FormatError::new("reject: missing required 'expect_error'")))?
                .str();
            let inner =
                c.get("inner").ok_or_else(|| Fail::F(crate::FormatError::new("reject: missing required 'inner'")))?;
            let r = check(inner);
            if let Some(ce) = c.get("expect_counterexample") {
                match &r {
                    Err(Fail::KS(_, st)) if state_matches(st, ce) => {}
                    Err(Fail::KS(_, st)) => {
                        return m(format!("counterexample: crate {}, suite {}", state_show(st), jshow(ce)))
                    }
                    _ => return m("suite expects a counterexample; crate reported none"),
                }
            }
            let r = match r {
                Err(Fail::KS(e, _)) => Err(Fail::K(e)),
                o => o,
            };
            match r {
                Err(Fail::K(e)) => {
                    if e.code.name() != want {
                        return m(format!("crate raised {e}; suite expects {want}"));
                    }
                    if let Some(d) = c.get("expect_detail") {
                        common::detail_matches(d.str(), &e).map_err(Fail::M)?;
                    }
                    if let Some(st) = c.get("expect_at_step").and_then(J::int) {
                        if e.step.map(i128::from) != Some(st) {
                            return m(format!("crate error at step {:?}; suite expects {st}", e.step));
                        }
                    }
                    Ok(())
                }
                Err(Fail::M(s)) => m(format!("inner check disagreed instead of raising {want}: {s}")),
                Err(Fail::KS(..)) => m("unreachable"),
                Err(Fail::F(f)) => m(format!("entry refused as malformed ({f}); suite expects {want}")),
                Err(Fail::U(u)) => Err(Fail::U(u)),
                Ok(()) => m(format!("crate accepted; suite expects {want}")),
            }
        }
        x => Err(Fail::U(format!("unsupported method {x}"))),
    }
}
