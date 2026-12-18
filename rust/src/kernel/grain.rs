//! Grains (base units) and measure kinds (spec §2.1).
//!
//! A grain is an element of the free abelian group on unit names, times a
//! positive rational scale: `px`, `px²`, `tick/2`, `1`. Grains are normalised
//! (zero exponents dropped, scale reduced), so structural equality is grain
//! equality. There is no implicit conversion between grains.

use std::collections::BTreeMap;
use std::fmt;

use super::error::{err, overflow, ErrorCode, KResult};

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a.checked_rem(b).unwrap_or(0);
        a = b;
        b = r;
    }
    a
}

/// A normalised grain: `scale_num/scale_den · Π unitᵉ`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Grain {
    units: BTreeMap<String, i32>,
    scale_num: u64,
    scale_den: u64,
}

impl Grain {
    /// The dimensionless grain `1`.
    pub fn one() -> Grain {
        Grain { units: BTreeMap::new(), scale_num: 1, scale_den: 1 }
    }

    /// A base unit, e.g. `Grain::unit("px")`.
    pub fn unit(name: &str) -> Grain {
        let mut units = BTreeMap::new();
        units.insert(name.to_string(), 1);
        Grain { units, scale_num: 1, scale_den: 1 }
    }

    fn normalise(mut self) -> Grain {
        self.units.retain(|_, e| *e != 0);
        let g = gcd(self.scale_num, self.scale_den).max(1);
        self.scale_num = self.scale_num.checked_div(g).unwrap_or(self.scale_num);
        self.scale_den = self.scale_den.checked_div(g).unwrap_or(self.scale_den);
        self
    }

    /// Is this the dimensionless grain `1`?
    pub fn is_one(&self) -> bool {
        self.units.is_empty() && self.scale_num == 1 && self.scale_den == 1
    }

    /// The scale as `(num, den)`.
    pub fn scale(&self) -> (u64, u64) {
        (self.scale_num, self.scale_den)
    }

    /// `g · h` (cross-cancels `gcd` before multiplying scales to avoid spurious overflow).
    pub fn mul(&self, other: &Grain) -> KResult<Grain> {
        let mut units = self.units.clone();
        for (u, e) in &other.units {
            let slot = units.entry(u.clone()).or_insert(0);
            *slot = slot.checked_add(*e).ok_or_else(|| overflow("grain exponent"))?;
        }
        let g1 = gcd(self.scale_num, other.scale_den).max(1);
        let g2 = gcd(other.scale_num, self.scale_den).max(1);
        let sn1 = self.scale_num.checked_div(g1).unwrap_or(self.scale_num);
        let od1 = other.scale_den.checked_div(g1).unwrap_or(other.scale_den);
        let on2 = other.scale_num.checked_div(g2).unwrap_or(other.scale_num);
        let sd2 = self.scale_den.checked_div(g2).unwrap_or(self.scale_den);
        let scale_num = sn1.checked_mul(on2).ok_or_else(|| overflow("grain scale"))?;
        let scale_den = sd2.checked_mul(od1).ok_or_else(|| overflow("grain scale"))?;
        Ok(Grain { units, scale_num, scale_den }.normalise())
    }

    /// `g⁻¹`.
    pub fn inv(&self) -> KResult<Grain> {
        let mut units = BTreeMap::new();
        for (u, e) in &self.units {
            units.insert(u.clone(), e.checked_neg().ok_or_else(|| overflow("grain exponent"))?);
        }
        Ok(Grain { units, scale_num: self.scale_den, scale_den: self.scale_num }.normalise())
    }

    /// `g / h`.
    pub fn div(&self, other: &Grain) -> KResult<Grain> {
        self.mul(&other.inv()?)
    }

    /// `g / d` (finer grain by an integer factor `d ≥ 1`; `d == 0` is `DivisionByZero`).
    pub fn per(&self, d: u64) -> KResult<Grain> {
        if d == 0 {
            return err(ErrorCode::DivisionByZero, "grain scale 1/0");
        }
        let g = gcd(self.scale_num, d).max(1);
        let scale_num = self.scale_num.checked_div(g).unwrap_or(self.scale_num);
        let d_red = d.checked_div(g).unwrap_or(d);
        let scale_den = self.scale_den.checked_mul(d_red).ok_or_else(|| overflow("grain scale"))?;
        Ok(Grain { units: self.units.clone(), scale_num, scale_den }.normalise())
    }

    /// `g · m` (coarser grain by an integer factor `m ≥ 1`; `m == 0` is `NotInGrain`).
    pub fn times(&self, m: u64) -> KResult<Grain> {
        if m == 0 {
            return err(ErrorCode::NotInGrain, "grain scale 0");
        }
        let g = gcd(m, self.scale_den).max(1);
        let m_red = m.checked_div(g).unwrap_or(m);
        let scale_den = self.scale_den.checked_div(g).unwrap_or(self.scale_den);
        let scale_num = self.scale_num.checked_mul(m_red).ok_or_else(|| overflow("grain scale"))?;
        Ok(Grain { units: self.units.clone(), scale_num, scale_den }.normalise())
    }
}

impl fmt::Display for Grain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts: Vec<String> = Vec::new();
        for (u, e) in &self.units {
            parts.push(if *e == 1 { u.clone() } else { format!("{u}^{e}") });
        }
        let body = if parts.is_empty() { "1".to_string() } else { parts.join("·") };
        match (self.scale_num, self.scale_den) {
            (1, 1) => write!(f, "{body}"),
            (n, 1) => write!(f, "{n}·{body}"),
            (1, d) => write!(f, "{body}/{d}"),
            (n, d) => write!(f, "{n}·{body}/{d}"),
        }
    }
}

/// Colour of a bilinear form (blue, red, green, hyperbolic).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Colour {
    /// Blue (Euclidean) `x₁x₂ + y₁y₂`.
    B,
    /// Red (relativistic) `x₁x₂ − y₁y₂`.
    R,
    /// Green `x₁y₂ + y₁x₂`.
    G,
    /// Hyperbolic (projective) `x₁x₂ + y₁y₂ − z₁z₂`.
    H,
}

/// Measure kind (spec §2.1 `k`). Values of different kinds are different types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Kind {
    /// Unkinded scalar.
    None,
    /// Signed step count along one axis.
    Axis,
    /// Taxicab lattice-path count.
    Path,
    /// Blue quadrance.
    QuadB,
    /// Red quadrance.
    QuadR,
    /// Green quadrance.
    QuadG,
    /// Quadrance in a general symmetric form.
    QuadM,
    /// Spread in a coloured geometry.
    Spread(Colour),
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn grain_group_laws() {
        let px = Grain::unit("px");
        let px2 = px.mul(&px).unwrap();
        assert_eq!(px2.to_string(), "px^2");
        assert!(px2.div(&px2).unwrap().is_one());
        assert_eq!(px.per(2).unwrap().times(2).unwrap(), px);
        assert_ne!(px.per(2).unwrap(), px);
        assert_eq!(px.per(4).unwrap().to_string(), "px/4");
        assert_eq!(px.per(2).unwrap().inv().unwrap().to_string(), "2·px^-1");
        assert_ne!(Grain::unit("tick"), px);
    }

    /// Regression: zero scale error codes and cross-cancellation before u64 multiply.
    #[test]
    fn zero_scale_errors_and_cross_cancel() {
        let px = Grain::unit("px");
        assert_eq!(px.per(0).unwrap_err().code, ErrorCode::DivisionByZero);
        assert_eq!(px.times(0).unwrap_err().code, ErrorCode::NotInGrain);
        let big: u64 = 1_000_000_000_000;
        let a = px.times(big).unwrap();
        let b = Grain::one().per(big).unwrap();
        assert_eq!(a.mul(&b).unwrap(), px);
        assert_eq!(a.per(big).unwrap(), px);
        assert_eq!(b.times(big).unwrap(), Grain::one());
    }
}
