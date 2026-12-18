use crate::library::orders;
use crate::Order;

use super::value::R;

pub(super) fn lightcone(u: &[i128], v: &[i128]) -> R<Order> {
    Ok(orders::lightcone(u, v)?)
}

pub(super) fn ranks(u: &[i128]) -> Vec<usize> {
    u.iter().map(|x| u.iter().filter(|y| *y < x).count()).collect()
}

// ----------------------------------------------------------------------------- evaluator
