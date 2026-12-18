//! Unit checks for the §4.1 closed-object rules and the GRANUM_SPEC=0.2 extras.
//! One #[test] so the GRANUM_SPEC env var is switched sequentially.
#![allow(clippy::indexing_slicing)]
use granum_kernel::checker::common::*;

fn claim(s: &str) -> Result<(), String> {
    closed_objects(&parse_json(s)?)
}

#[test]
fn closed_object_rules() {
    let inv = |p: &str| claim(&format!(r#"{{"method":"process","invariant":{{"predicate":{p}}}}}"#));
    let fz = |c: &str| {
        claim(&format!(
            r#"{{"method":"identity","certificate":{{"factorization":[{{"of":"x","c":{c},"factors":["x"]}}]}}}}"#
        ))
    };
    with_spec(SpecMode::V011, || {
        // v0.1.1: predicate parts are lists, holds calls are checked with arguments
        assert!(inv(r#"{"holds":["rel_is_order(R)"]}"#).is_ok());
        assert!(inv(r#"{"holds":"rel_is_order(R)"}"#).is_err());
        assert!(inv(r#"{"zero":"x"}"#).is_err());
        assert!(inv(r#"{"holds":["rel_is_order(P)"]}"#).is_err());
        assert!(inv(r#"{"holds":["rel_is_order"]}"#).is_err());
        assert!(inv(r#"{"holds":["newest_is_post(R)"]}"#).is_err());
        // R_prev needs over:"step"; live predicates are one-state
        assert!(inv(r#"{"holds":["pasts_unchanged(R_prev, R)"]}"#).is_err());
        assert!(claim(r#"{"invariant":{"over":"step","predicate":{"holds":["pasts_unchanged(R_prev, R)"]}}}"#).is_ok());
        // input_set is the object form only
        assert!(claim(r#"{"input_set":[[0,1]]}"#).is_err());
        // factorization.c: integer or "p/q", never a float (both modes)
        assert!(fz("2").is_ok() && fz(r#""-1/2""#).is_ok());
        assert!(fz("0.5").is_err() && fz("1e3").is_err());
        // v0.1.1: certificate stays open, empty predicate allowed, floats elsewhere not a format error
        assert!(claim(r#"{"method":"identity","certificate":{"note":"x"}}"#).is_ok());
        assert!(inv("{}").is_ok());
        assert!(claim(r#"{"method":"reject","expect_error":"CertificateInvalid","x":1.5}"#).is_ok());
        assert!(v02_envelope(&parse_json(r#"{"id":"A"}"#).expect("test JSON is valid")).is_ok());
    });
    with_spec(SpecMode::V02, || {
        assert!(claim(r#"{"method":"identity","certificate":{"note":"x"}}"#).is_err());
        assert!(inv("{}").is_err());
        assert!(fz("2").is_ok());
        assert!(claim(r#"{"method":"identity","certificate":{"factorization":[{"of":"x","factors":["x"]}]}}"#).is_err());
        assert!(claim(r#"{"method":"reject","expect_error":"CertificateInvalid","expect_detail":"Witness","x":1.5}"#)
            .is_err());
        assert!(claim(r#"{"method":"reject","expect_error":"CertificateInvalid"}"#).is_err());
        assert!(claim(r#"{"method":"reject","expect_error":"CertificateInvalid","expect_detail":"Witness"}"#).is_ok());
        assert!(claim(r#"{"vars":["_x"]}"#).is_err());
        assert!(claim(r#"{"vars":["R_prev"]}"#).is_err());
        assert!(claim(r#"{"let":[["natural_rel","1"]]}"#).is_err());
        assert!(claim(r#"{"state":["sos"]}"#).is_err());
        assert!(claim(r#"{"vars":["x_1"]}"#).is_ok());
        assert!(v02_envelope(&parse_json(r#"{"id":"A"}"#).expect("test JSON is valid")).is_err());
        assert!(v02_envelope(&parse_json(r#"{"kind":"proof","check":{}}"#).expect("test JSON is valid")).is_err());
        assert!(v02_envelope(
            &parse_json(r#"{"kind":"rejection","check":{"method":"identity"}}"#).expect("test JSON is valid")
        )
        .is_err());
        assert!(v02_envelope(
            &parse_json(r#"{"kind":"exact","check":{"method":"compute"}}"#).expect("test JSON is valid")
        )
        .is_ok());
        // final shape rulings
        let pd = r#"{"perm2d":[[0,1],[1,0]]}"#;
        assert!(claim(&format!(r#"{{"method":"order","construct":{pd}}}"#)).is_ok());
        assert!(claim(&format!(r#"{{"method":"order","construct":{{"to_reflexive":{pd}}}}}"#)).is_ok());
        assert!(claim(&format!(r#"{{"method":"order","R":[[1]],"construct":{pd}}}"#)).is_err());
        assert!(claim(r#"{"method":"order"}"#).is_err());
        assert!(claim(r#"{"method":"order","construct":{"flip":{}}}"#).is_err());
        assert!(claim(r#"{"method":"order","R":[[1]],"let":[["R","1"]]}"#).is_err());
        assert!(claim(r#"{"method":"compute","let":[["R","1"],["P","2"],["S","3"]],"expect":{"R":1}}"#).is_ok());
        assert!(claim(r#"{"method":"conv_pair","P":[[1]],"let":[["S","1"]]}"#).is_err());
        assert!(claim(r#"{"method":"order","R":[[1]],"expect":{"tests":2,"height":1,"R":[[1]]}}"#).is_ok());
        assert!(claim(r#"{"method":"order","R":[[1]],"expect":{"w":1}}"#).is_err());
        assert!(claim(&format!(r#"{{"method":"conv_pair","P":[[1]],"construct":{{"S":{pd}}}}}"#)).is_ok());
        assert!(claim(r#"{"method":"conv_pair","P":[[1]]}"#).is_err());
        assert!(claim(r#"{"method":"process","invariant":{"predicate":{"zero":["x"]}}}"#).is_err());
        assert!(claim(r#"{"method":"process","invariant":["x"]}"#).is_err());
        assert!(claim(r#"{"method":"process","invariant":[{"predicate":{"zero":["x"]}}]}"#).is_ok());
        assert!(source_objects(Some(&parse_json(r#"[["W","p.1"]]"#).expect("test JSON is valid"))).is_err());
        assert!(
            source_objects(Some(&parse_json(r#"[{"ref":"W","where":"p.1"}]"#).expect("test JSON is valid"))).is_ok()
        );
        // spec-owner ruling: comparisons are exactly le, lt, eq; ge/gt are format errors
        let cmpc = |e: &str| claim(&format!(r#"{{"method":"compute","let":[["x","{e}"]],"expect":{{"x":true}}}}"#));
        for ok in ["le(1/2, r)", "lt(r, 3/4)", "eq(2, 2)", "le(r, mm_f(1))", "merge(1)", "edge(2)", "gte(1)", "x_ge(1)"]
        {
            assert!(cmpc(ok).is_ok(), "{ok}");
        }
        for bad in ["ge(3, 2)", "gt(2, 2)", "gt (s, r)", "le(1, ge(2, 1))", "not(gt(r, s))"] {
            let e = cmpc(bad).unwrap_err();
            assert!(e.contains("is not a v0.2 built-in"), "{bad}: {e}");
        }
        // A4.4 arity, retired est_le, A4.3 estimator(name, r) only: format errors before evaluation
        for bad in ["le(1)", "lt(1, 2, 3)", "eq()", "le(1, eq(2))", "est_le(1/2, r)", "estimator(BERN, r, 1/100)"] {
            assert!(cmpc(bad).is_err(), "{bad}");
        }
        assert!(cmpc("est_le(1/2, r)").unwrap_err().contains("est_le is retired in v0.2"));
        assert!(cmpc("estimator(BERN, r)").is_ok());
        // nested claims and other expression fields are scanned too; free-text detail is not
        assert!(claim(r#"{"method":"all","checks":[{"method":"compute","let":[["y","gt(1, 0)"]]}]}"#).is_err());
        assert!(claim(r#"{"method":"reject","expect_error":"KindMismatch","expect_detail":"order.R: ge(x) text","inner":{"method":"compute","expect":{"x":1}}}"#).is_ok());
        // 0.2-r1: first-round rules only (no shape rulings)
    });
    with_spec(SpecMode::V02R1, || {
        assert!(claim(r#"{"method":"process","invariant":"x"}"#).is_ok());
        assert!(claim(r#"{"vars":["R_prev"]}"#).is_err());
        // ge/gt ruling is GRANUM_SPEC=0.2 only: not a format-layer rule in 0.2-r1 / v0.1.1
        assert!(claim(r#"{"method":"compute","let":[["x","ge(3, 2)"]],"expect":{"x":true}}"#).is_ok());
    });
    with_spec(SpecMode::V011, || {
        assert!(claim(r#"{"method":"compute","let":[["x","gt(3, 2)"]]}"#).is_ok());
    });
}

/// v0.2 construct kinds: checked at every layer, innermost first; the detail
/// names the failing layer as A1 and the schema write it (A4.6 corrected:
/// `construct.…`, `construct.P.…`, `strict_form.construct.…`; the slot path
/// for an outermost failure).
#[test]
fn construct_kind_layers() {
    let k = |s: &str| parse_json(s).expect("test JSON is valid");
    let pd = r#"{"perm2d":[[0,1],[1,0]]}"#;
    assert_eq!(construct_root("order.R"), "construct");
    assert_eq!(construct_root("conv_pair.P"), "construct.P");
    assert_eq!(construct_root("conv_pair.S"), "construct.S");
    assert_eq!(construct_root("order.strict_form"), "strict_form.construct");
    let (r, p, sx, sf) = ("construct", "construct.P", "construct.S", "strict_form.construct");
    let detail = |r: Result<(), ConstructErr>| match r {
        Err(ConstructErr::Kind(e)) => {
            assert_eq!(e.code, granum_kernel::ErrorCode::KindMismatch);
            e.detail
        }
        other => panic!("expected KindMismatch, got {other:?}"),
    };
    // to_strict(perm2d): KindMismatch at the inner layer, before the slot (RJ-50)
    let d = detail(slot_kind(&k(&format!(r#"{{"to_strict":{pd}}}"#)), r, "order.R", false));
    assert!(d.starts_with("construct.to_strict.arg:"), "{d}");
    // to_reflexive(perm2d) is fine in a reflexive slot
    assert!(slot_kind(&k(&format!(r#"{{"to_reflexive":{pd}}}"#)), r, "order.R", false).is_ok());
    assert!(slot_kind(&k(&format!(r#"{{"to_reflexive":{pd}}}"#)), p, "conv_pair.P", false).is_ok());
    // bare perm2d in a reflexive slot: KindMismatch at the slot (RJ-49 order.R, RJ-31 conv_pair.P)
    assert!(detail(slot_kind(&k(pd), r, "order.R", false)).starts_with("order.R: takes an Order, got a StrictOrder"));
    assert!(detail(slot_kind(&k(pd), p, "conv_pair.P", false))
        .starts_with("conv_pair.P: takes an Order, got a StrictOrder"));
    // ... and fine in a strict slot
    assert!(slot_kind(&k(pd), sx, "conv_pair.S", true).is_ok());
    assert!(slot_kind(&k(pd), sf, "order.strict_form", true).is_ok());
    // to_reflexive(to_reflexive(perm2d)): KindMismatch at the outer to_reflexive's argument
    let d = detail(slot_kind(&k(&format!(r#"{{"to_reflexive":{{"to_reflexive":{pd}}}}}"#)), r, "order.R", false));
    assert!(d.starts_with("construct.to_reflexive.arg:"), "{d}");
    // a deeper inner failure is reported at its own layer
    let d = detail(slot_kind(&k(&format!(r#"{{"to_reflexive":{{"to_strict":{pd}}}}}"#)), r, "order.R", false));
    assert!(d.starts_with("construct.to_reflexive.arg.to_strict.arg:"), "{d}");
    // a wrong-kind result at the outermost level fails at the slot
    assert!(detail(slot_kind(&k(&format!(r#"{{"to_reflexive":{pd}}}"#)), sx, "conv_pair.S", true))
        .starts_with("conv_pair.S:"));
    assert!(detail(slot_kind(&k(&format!(r#"{{"to_reflexive":{pd}}}"#)), sf, "order.strict_form", true))
        .starts_with("order.strict_form:"));
    let d = detail(slot_kind(&k(&format!(r#"{{"to_strict":{pd}}}"#)), sf, "order.strict_form", true));
    assert!(d.starts_with("strict_form.construct.to_strict.arg:"), "{d}");
    // to_strict(to_reflexive(perm2d)) fits the strict slot conv_pair.S
    assert!(slot_kind(&k(&format!(r#"{{"to_strict":{{"to_reflexive":{pd}}}}}"#)), sx, "conv_pair.S", true).is_ok());
    // a rule builds an unkinded raw Rel: fits either slot (sealed there), but is not an Order for to_strict
    let rl = r#"{"rule":{"name":"refl_closure","n":3,"pairs":[[0,1]]}}"#;
    assert!(slot_kind(&k(rl), r, "order.R", false).is_ok());
    assert!(slot_kind(&k(rl), sx, "conv_pair.S", true).is_ok());
    assert!(detail(slot_kind(&k(&format!(r#"{{"to_strict":{rl}}}"#)), sx, "conv_pair.S", true))
        .starts_with("construct.S.to_strict.arg:"));
    assert!(matches!(slot_kind(&k(r#"{"rule":"x"}"#), r, "order.R", false), Err(ConstructErr::Rule)));
}

/// A4.6 (corrected): only KindMismatch carries a path; certificate failures
/// inside a construct or at a slot keep the bare tag and carry no A1 path.
#[test]
fn certificate_errors_carry_no_path() {
    use granum_kernel::{CertDetail, ErrorCode};
    let k = |s: &str| parse_json(s).expect("test JSON is valid");
    let err = |r: Result<Sealed, SlotErr>| match r {
        Err(SlotErr::Kernel(e)) => e,
        Err(o) => panic!("expected a kernel error, got {o:?}"),
        Ok(_) => panic!("expected a kernel error, got Ok"),
    };
    let (e1, e2, e3, e4, paths, tags) = with_spec(SpecMode::V02, || {
        let bad = r#"{"perm2d":[[0,0],[1,0]]}"#;
        let e1 = err(fill_slot(None, Some(&k(bad)), true, "conv_pair.S"));
        let e2 = err(fill_slot(None, Some(&k(&format!(r#"{{"to_reflexive":{bad}}}"#))), false, "order.R"));
        let e3 = err(fill_slot(None, Some(&k(r#"{"rule":{"name":"rel","n":2,"pairs":[[0,1]]}}"#)), false, "order.R"));
        let e4 = err(fill_slot(Some(&k("[[0,0],[0,0]]")), None, false, "conv_pair.P"));
        let paths = [&e1, &e2, &e3, &e4].map(|e| (error_path(e), e.detail.contains("construct")));
        let tags = [&e1, &e2, &e3, &e4].map(|e| detail_matches(e.code.detail_tag().unwrap_or("-"), e).is_ok());
        (e1, e2, e3, e4, paths, tags)
    });
    assert_eq!(
        (e1.code, e2.code),
        (ErrorCode::CertificateInvalid(CertDetail::Perm), ErrorCode::CertificateInvalid(CertDetail::Perm))
    );
    assert_eq!(
        (e3.code, e4.code),
        (ErrorCode::CertificateInvalid(CertDetail::Refl), ErrorCode::CertificateInvalid(CertDetail::Refl))
    );
    assert!(paths.iter().all(|(p, located)| p.is_none() && !located), "{paths:?}");
    assert!(tags.iter().all(|t| *t));
}

/// A1 grammar and the reject comparison (both runners use `detail_matches`).
#[test]
fn construct_detail_path_compare() {
    use granum_kernel::{CertDetail, ErrorCode, KernelError};
    // grammar: <path> ": " <text>, segments [A-Za-z][A-Za-z0-9_]*
    assert_eq!(a1_parse("order.R: x"), Some((vec!["order", "R"], "x")));
    assert!(a1_parse("order.R").is_none()); // no ": "
    assert!(a1_parse("order.R:x").is_none());
    assert!(a1_parse(" order.R: x").is_none());
    assert!(a1_parse("order..R: x").is_none());
    assert!(a1_parse("order.1R: x").is_none());
    assert!(a1_parse("order.R_2: free text: with colons").is_some());
    // the schema's constructor_layer grammar, segment-wise (no prefix matches)
    let lp = |p: &str| is_layer_path(&p.split('.').collect::<Vec<_>>());
    for ok in [
        "order.R",
        "order.strict_form",
        "conv_pair.P",
        "conv_pair.S",
        "construct.to_strict.arg",
        "construct.S.to_reflexive.arg",
        "strict_form.construct.to_strict.arg",
        "construct.to_reflexive.arg.to_strict.arg",
    ] {
        assert!(lp(ok), "{ok}");
    }
    for bad in [
        "order.Rx",
        "constructX.to_strict.arg",
        "construct",
        "construct.P",
        "construct.to_strict",
        "construct.to_strict.argx",
        "conv_pair.PS",
        "order.R.construct.to_strict.arg",
        "construct.perm2d",
        "strict_form.construct.P.to_strict.arg",
    ] {
        assert!(!lp(bad), "{bad}");
    }
    let ke = |code, d: &str| KernelError::new(code, d);
    let km = ke(ErrorCode::KindMismatch, "construct.to_strict.arg: takes an Order, got a StrictOrder");
    let r = with_spec(SpecMode::V02, || {
        let ok = |w: &str, e: &KernelError| detail_matches(w, e).is_ok();
        [
            ok("construct.to_strict.arg: takes an Order, got a StrictOrder", &km), // RJ-50
            ok("construct.to_strict.arg: other text", &km),
            !ok("order.R.construct.to_strict.arg: x", &km), // no re-rooting
            !ok("construct.to_strict: x", &km),
            !ok("construct.to_strict.arg.x: x", &km),
            !ok("constructX.to_strict.arg: x", &km),
            !ok("order.R: x", &km),
            !ok("construct.to_strict.arg", &km), // not in the A1 grammar: tag compare, KindMismatch has none
            ok(
                "order.R: takes an Order, got a StrictOrder",
                &ke(ErrorCode::KindMismatch, "order.R: takes an Order, got a StrictOrder"),
            ), // RJ-49
            ok("conv_pair.P: t", &ke(ErrorCode::KindMismatch, "conv_pair.P: takes an Order, got a StrictOrder")), // RJ-31
            !ok("conv_pair.S: t", &ke(ErrorCode::KindMismatch, "conv_pair.P: takes an Order, got a StrictOrder")),
            ok(
                "order.strict_form: t",
                &ke(ErrorCode::KindMismatch, "order.strict_form: takes a StrictOrder, got an Order"),
            ),
            ok(
                "strict_form.construct.to_strict.arg: t",
                &ke(ErrorCode::KindMismatch, "strict_form.construct.to_strict.arg: t"),
            ),
            // CertificateInvalid: bare tag only, never a path
            ok("perm", &ke(ErrorCode::CertificateInvalid(CertDetail::Perm), "not a permutation")),
            !ok(
                "construct.perm2d: x",
                &ke(ErrorCode::CertificateInvalid(CertDetail::Perm), "construct.perm2d: not a permutation"),
            ),
            !ok("refl", &ke(ErrorCode::CertificateInvalid(CertDetail::Perm), "x")),
            // undetermined comparison
            ok("undetermined", &ke(ErrorCode::EstimateAsExact(Some(granum_kernel::EstDetail::Undetermined)), "u")),
            !ok("undetermined", &ke(ErrorCode::EstimateAsExact(None), "u")),
            // a measure-kind KindMismatch has no A1 path
            !ok("order.R: x", &ke(ErrorCode::KindMismatch, "Axis vs Path")),
        ]
    });
    for (i, b) in r.iter().enumerate() {
        assert!(*b, "case {i}");
    }
    // legacy modes: tag compare only
    assert!(detail_matches("construct.to_strict.arg: x", &km).is_err());
    assert!(error_path(&km).is_none());
}

#[test]
fn round4_regressions_liveness_schema_float_format_and_rat_frac() {
    use granum_kernel::checker::judge_claim_text;
    use granum_kernel::kernel::measure::{axis, Pt};
    use granum_kernel::{ErrorCode, Grain, Rat, SiteId, Z};

    // 1. Rat::frac checks global v0.3 precedence: site -> kind -> grain.
    let a = Pt::new(SiteId::HOMOGENEOUS, vec![Z::new(0, 16, Grain::unit("px").unwrap()).unwrap()]).unwrap();
    let b = Pt::new(SiteId::HOMOGENEOUS, vec![Z::new(5, 16, Grain::unit("px").unwrap()).unwrap()]).unwrap();
    let z = axis(0, &a, &b).unwrap();
    let e = Rat::frac(&z).unwrap_err();
    assert_eq!(e.code, ErrorCode::UndeclaredSymmetry);
    let g_only = Z::new(5, 16, Grain::unit("px").unwrap()).unwrap();
    assert_eq!(Rat::frac(&g_only).unwrap_err().code, ErrorCode::GrainMismatch);

    // 2. Missing required JSON keys return format_error (exit 2), not internal_error (exit 4).
    let o1 = judge_claim_text(r#"{"id":"X","kind":"exact"}"#, None);
    assert_eq!(o1.verdict, "format_error", "got {o1:?}");
    assert_eq!(o1.exit_code(), 2);

    let o2 = judge_claim_text(r#"{"id":"X","kind":"identity","check":{"method":"identity","vars":["x"]}}"#, None);
    assert_eq!(o2.verdict, "format_error", "got {o2:?}");
    assert_eq!(o2.exit_code(), 2);

    // 3. v0.2 compute allows "certificate" key (matching envelope_and_algebra.schema.json).
    let o3 = judge_claim_text(
        r#"{"id":"C-CERT","kind":"exact","check":{"method":"compute","inputs":{"a":6},"nonzero":["a"],"let":[["b","a/2"]],"expect":{"b":3},"certificate":{"factorization":[{"of":"a","factors":["2","3"],"c":1}]}}}"#,
        None,
    );
    assert_eq!(o3.verdict, "pass", "got {o3:?}");

    // 4. v0.2 compute let decimal literal yields FloatLiteral (not plain Mismatch).
    let o4 = judge_claim_text(
        r#"{"id":"C-FLT","kind":"exact","check":{"method":"compute","let":[["x","0.5"]],"expect":{"x":0}}}"#,
        None,
    );
    assert_eq!(o4.verdict, "reject", "got {o4:?}");
    assert_eq!(o4.tag.as_deref(), Some("FloatLiteral"));

    // 5. proc_live with inputs: "all" must NOT vacuously pass on a deadlocked state (zero admissible inputs).
    let o5 = judge_claim_text(
        r#"{"id":"P-DEAD","kind":"exact","check":{"method":"process","state":["s"],"input":["u"],"pre_zero":["u - 99"],"step":{"s":"s + u"},"input_set":{"ranges":{"u":[0,1]}},"live":{"within":2,"inputs":"all","starts":{"ranges":{"s":[0,0]}},"zero":["s - 1"]}}}"#,
        None,
    );
    assert_eq!(o5.verdict, "reject", "got {o5:?}");
    assert_eq!(o5.tag.as_deref(), Some("LivenessFails"));

    // 6. compute certificate.factorization soundness: bogus witness -> CertificateInvalid[witness], undeclared nonzero -> format_error
    let o6 = judge_claim_text(
        r#"{"id":"C-CERT-BAD","kind":"exact","check":{"method":"compute","inputs":{"a":6},"nonzero":["a"],"let":[["b","a/2"]],"expect":{"b":3},"certificate":{"factorization":[{"of":"a","c":1,"factors":["2","999"]}]}}}"#,
        None,
    );
    assert_eq!(o6.verdict, "reject", "got {o6:?}");
    assert_eq!(o6.tag.as_deref(), Some("CertificateInvalid[witness]"), "got {o6:?}");

    let o7 = judge_claim_text(
        r#"{"id":"C-CERT-NONZ","kind":"exact","check":{"method":"compute","inputs":{"a":6},"let":[["b","a/2"]],"expect":{"b":3},"certificate":{"factorization":[{"of":"a","c":1,"factors":["2","3"]}]}}}"#,
        None,
    );
    assert_eq!(o7.verdict, "format_error", "got {o7:?}");

    // 7. QW::lit error preservation: "1/0" -> DivisionByZero, "abc" -> NotInGrain (not Overflow)
    let o8 = judge_claim_text(
        r#"{"id":"QW-DIV0","kind":"exact","check":{"method":"compute","inputs":{"a":"1/0"},"expect":{"a":0}}}"#,
        None,
    );
    assert_eq!(o8.verdict, "reject", "got {o8:?}");
    assert_eq!(o8.tag.as_deref(), Some("DivisionByZero"), "got {o8:?}");

    let o9 = judge_claim_text(
        r#"{"id":"QW-BAD","kind":"exact","check":{"method":"compute","inputs":{"a":"abc"},"expect":{"a":0}}}"#,
        None,
    );
    assert_eq!(o9.verdict, "reject", "got {o9:?}");
    assert_eq!(o9.tag.as_deref(), Some("NotInGrain"), "got {o9:?}");

    // 8. Malformed grid/sos/let/arity claims return format_error (not internal_error panic)
    for bad in [
        r#"{"id":"G-BAD","kind":"exact","check":{"method":"grid","expect":{"checked":0,"skipped":0}}}"#,
        r#"{"id":"S-BAD","kind":"exact","check":{"method":"sos","vars":["x"]}}"#,
        r#"{"id":"L-BAD","kind":"exact","check":{"method":"compute","let":[["x"]]}}"#,
        r#"{"id":"A-BAD","kind":"exact","check":{"method":"compute","let":[["q","Q_b([1, 2])"]]}}"#,
    ] {
        let out = judge_claim_text(bad, None);
        assert_eq!(out.verdict, "format_error", "expected format_error for {bad}, got {out:?}");
    }
}
