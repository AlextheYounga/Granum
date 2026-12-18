//! Conformance test wrapper: runs `granum_kernel::checker::algebra::run_shared_suite`.

#[test]
fn shared_suite() {
    granum_kernel::checker::algebra::run_shared_suite().expect("shared suite conformance");
}
