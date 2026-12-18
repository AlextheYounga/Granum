/// Which spec the runner is pinned to: `GRANUM_SPEC=0.1` for the frozen v0.1 run,
/// otherwise v0.1.1.
/// Spec version selector for the checker.
///
/// Preferred over mutating `GRANUM_SPEC` in the process environment: safe under
/// `#![forbid(unsafe_code)]`, Rust 2024, and parallel test execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecMode {
    V01,
    V011,
    V02R1,
    V02,
}

std::thread_local! {
    static SPEC_OVERRIDE: std::cell::Cell<Option<SpecMode>> = const { std::cell::Cell::new(None) };
}

/// Run `f` with a thread-local spec mode override, restoring the previous value
/// even if `f` unwinds.
pub fn with_spec<R>(mode: SpecMode, f: impl FnOnce() -> R) -> R {
    struct Guard(Option<SpecMode>);
    impl Drop for Guard {
        fn drop(&mut self) {
            SPEC_OVERRIDE.with(|c| c.set(self.0));
        }
    }
    let prev = SPEC_OVERRIDE.with(|c| c.replace(Some(mode)));
    let _guard = Guard(prev);
    f()
}

fn active_spec() -> SpecMode {
    if let Some(m) = SPEC_OVERRIDE.with(|c| c.get()) {
        return m;
    }
    match std::env::var("GRANUM_SPEC").ok().as_deref() {
        Some("0.1") => SpecMode::V01,
        Some("0.2-r1") => SpecMode::V02R1,
        Some("0.2") => SpecMode::V02,
        _ => SpecMode::V011,
    }
}

#[allow(dead_code)]
pub fn spec_v011() -> bool {
    active_spec() != SpecMode::V01
}

/// `GRANUM_SPEC=0.2`: v0.1.1 plus the v0.2-only rules (closed `certificate`,
/// required `kind`, required `expect_detail`, name lexical rule and reserved
/// names, JSON floats are format errors everywhere).
#[allow(dead_code)]
pub fn spec_v02() -> bool {
    matches!(active_spec(), SpecMode::V02 | SpecMode::V02R1)
}

/// `GRANUM_SPEC=0.2` (but not `0.2-r1`): also the final v0.2 shape rulings
/// (order/conv_pair `construct`, reserved slot names, `order.expect`,
/// invariant lists of inline objects, `source` objects, `step {map}`).
/// `0.2-r1` keeps only the first-round v0.2 rules, so the v0.1.1 r2 suites can
/// still be run under them.
#[allow(dead_code)]
pub fn spec_v02_shapes() -> bool {
    active_spec() == SpecMode::V02
}
