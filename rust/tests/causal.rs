//! Conformance test wrapper: runs `ul_kernel::checker::causal` tests.

#[test]
fn stem_count_up_to_four() {
    ul_kernel::checker::causal::run_stem_count_up_to_four();
}

#[test]
fn causal_set_suite() {
    ul_kernel::checker::causal::run_causal_set_suite();
}

#[test]
fn closed_objects_rules() {
    ul_kernel::checker::causal::run_closed_objects_rules();
}
