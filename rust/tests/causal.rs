//! Conformance test wrapper: runs `granum_kernel::checker::causal` tests.

#[test]
fn stem_count_up_to_four() {
    granum_kernel::checker::causal::run_stem_count_up_to_four().expect("stem count conformance");
}

#[test]
fn causal_set_suite() {
    granum_kernel::checker::causal::run_causal_set_suite().expect("causal set conformance");
}

#[test]
fn closed_objects_rules() {
    granum_kernel::checker::causal::run_closed_objects_rules().expect("closed object conformance");
}
