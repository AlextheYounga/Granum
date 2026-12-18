use crate::kernel::error::{cert_err, CertDetail, ErrorCode, KResult, KernelError};

/// Result counts of a grid check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GridCounts {
    /// Points where every claim was checked.
    pub checked: u128,
    /// Points skipped by a `skip_if_zero` guard.
    pub skipped: u128,
}

/// What a grid point yields: skipped (null) or the claims' `≥ 0` verdicts.
pub enum GridPoint {
    /// A `skip_if_zero` guard was zero.
    Skip,
    /// Every claim's value is `≥ 0` (`true`), or some claim is negative (`false`).
    Checked(bool),
}

/// `grid`: enumerate the integer box `∏[lo_i, hi_i]` (last coordinate fastest),
/// evaluate `f` at each point, and compare the counts with `expect`.
/// A negative point or a count mismatch is `CertificateInvalid[grid]`; an empty
/// range (`lo > hi`) is an empty box. A counterexample error carries the first
/// failing point (`KernelError::counterexample`).
pub fn grid_check(
    ranges: &[(i128, i128)],
    expect: GridCounts,
    mut f: impl FnMut(&[i128]) -> KResult<GridPoint>,
) -> KResult<GridCounts> {
    let mut got = GridCounts { checked: 0, skipped: 0 };
    let bump = |x: u128| x.checked_add(1).ok_or_else(|| KernelError::new(ErrorCode::Overflow, "grid count"));
    if ranges.iter().all(|(lo, hi)| lo <= hi) {
        let mut pt: Vec<i128> = ranges.iter().map(|r| r.0).collect();
        'outer: loop {
            match f(&pt)? {
                GridPoint::Skip => got.skipped = bump(got.skipped)?,
                GridPoint::Checked(true) => got.checked = bump(got.checked)?,
                GridPoint::Checked(false) => {
                    // The first failing point in declared range order is reported.
                    return Err(KernelError::new(
                        ErrorCode::CertificateInvalid(CertDetail::Grid),
                        format!("grid counterexample at {pt:?}"),
                    )
                    .with_point(pt));
                }
            }
            let mut i = ranges.len();
            loop {
                let Some(j) = i.checked_sub(1) else { break 'outer };
                i = j;
                match (pt.get_mut(i), ranges.get(i)) {
                    (Some(x), Some(&(lo, hi))) => {
                        if *x < hi {
                            *x = x.saturating_add(1); // x < hi
                            break;
                        }
                        *x = lo;
                    }
                    _ => break 'outer,
                }
            }
        }
    }
    if got != expect {
        return cert_err(
            CertDetail::Grid,
            format!("grid counts checked={}, skipped={} differ from the declared {expect:?}", got.checked, got.skipped),
        );
    }
    Ok(got)
}
