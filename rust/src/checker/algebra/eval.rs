use std::collections::BTreeMap;

use crate::checker::common::{parse_expr, E, J};
use crate::library::{chromo, poly};
use crate::{ErrorCode, FormatError, KernelError};

use super::domains::Dom;
use super::value::{div, flat, matrix, mismatch, nat_arg, pow, scalar, vec_bin, vecv, Fail, R, V};

pub(super) struct Ev<'a, F: Dom> {
    pub(super) c: &'a F::Ctx,
    pub(super) env: &'a BTreeMap<String, V<F>>,
}

impl<F: Dom> Ev<'_, F> {
    pub(super) fn ev(&self, e: &E) -> R<V<F>> {
        match e {
            E::Int(n) => Ok(V::S(F::from_int(self.c, *n)?)),
            E::Name(n) => self.env.get(n).cloned().ok_or_else(|| Fail::Mismatch(format!("unbound {n}"))),
            E::Neg(x) => match self.ev(x)? {
                V::S(s) => Ok(V::S(s.neg()?)),
                V::L(v) => Ok(V::L(v.iter().map(|y| Ok(V::S(scalar(y)?.neg()?))).collect::<R<_>>()?)),
            },
            E::List(xs) => Ok(V::L(xs.iter().map(|x| self.ev(x)).collect::<R<_>>()?)),
            E::Index(x, k) => match self.ev(x)? {
                V::L(v) => v.get(*k).cloned().ok_or_else(|| Fail::Mismatch("index".into())),
                V::S(_) => mismatch("index into scalar".into()),
            },
            E::Bin('^', a, b) => {
                let n = match &**b {
                    E::Int(n) => usize::try_from(*n).map_err(|_| Fail::Mismatch("exponent".into()))?,
                    other => nat_arg(&self.ev(other)?)?,
                };
                Ok(V::S(pow(self.c, &scalar(&self.ev(a)?)?, n)?))
            }
            E::Bin(op, a, b) => {
                let (x, y) = (self.ev(a)?, self.ev(b)?);
                if matches!(x, V::L(_)) || matches!(y, V::L(_)) {
                    return vec_bin(*op, &x, &y);
                }
                let (x, y) = (scalar(&x)?, scalar(&y)?);
                Ok(V::S(match op {
                    '+' => x.add(&y)?,
                    '-' => x.sub(&y)?,
                    '*' => x.mul(&y)?,
                    '/' => div(&x, &y)?,
                    _ => return mismatch(format!("op {op}")),
                }))
            }
            E::Call(name, args) => {
                let a: Vec<V<F>> = args.iter().map(|x| self.ev(x)).collect::<R<_>>()?;
                self.call(name, &a)
            }
        }
    }

    fn call(&self, name: &str, a: &[V<F>]) -> R<V<F>> {
        let c = self.c;
        let arg =
            |i: usize| a.get(i).ok_or_else(|| Fail::Format(FormatError::new(format!("{name}: missing argument {i}"))));
        let f = |i: usize| flat(arg(i)?);
        let s = |x: F| Ok(V::S(x));
        use crate::Colour as C;
        match name {
            "Q_b" => s(chromo::Q_b(&f(0)?, &f(1)?)?),
            "Q_r" => s(chromo::Q_r(&f(0)?, &f(1)?)?),
            "Q_g" => s(chromo::Q_g(&f(0)?, &f(1)?)?),
            "s_b" => s(chromo::s_b(&f(0)?, &f(1)?)?),
            "s_r" => s(chromo::s_r(&f(0)?, &f(1)?)?),
            "s_g" => s(chromo::s_g(&f(0)?, &f(1)?)?),
            "q_h" => s(chromo::q_h(&f(0)?, &f(1)?)?),
            "S_h" => s(chromo::S_h(&f(0)?, &f(1)?)?),
            "dot_b" => s(chromo::dot(chromo::Form::Colour(C::B), &f(0)?, &f(1)?)?),
            "dot_r" => s(chromo::dot(chromo::Form::Colour(C::R), &f(0)?, &f(1)?)?),
            "dot_g" => s(chromo::dot(chromo::Form::Colour(C::G), &f(0)?, &f(1)?)?),
            "dot_h" => s(chromo::dot(chromo::Form::Colour(C::H), &f(0)?, &f(1)?)?),
            "join" => Ok(vecv(chromo::join(&f(0)?, &f(1)?)?)),
            "det2" => s(chromo::det2(&f(0)?, &f(1)?)?),
            "sline_b" => s(chromo::sline_b(&f(0)?, &f(1)?)?),
            "sline_r" => s(chromo::sline_r(&f(0)?, &f(1)?)?),
            "sline_g" => s(chromo::sline_g(&f(0)?, &f(1)?)?),
            "dotm" => s(chromo::dot(chromo::Form::Matrix(&matrix(arg(0)?)?), &f(1)?, &f(2)?)?),
            "qm" => s(chromo::quadrance(chromo::Form::Matrix(&matrix(arg(0)?)?), &f(1)?, &f(2)?)?),
            "spm" => s(chromo::spread(chromo::Form::Matrix(&matrix(arg(0)?)?), &f(1)?, &f(2)?, ErrorCode::NullLine)?),
            "projq" => {
                s(chromo::spread(chromo::Form::Matrix(&matrix(arg(0)?)?), &f(1)?, &f(2)?, ErrorCode::NullPoint)?)
            }
            "projS" => s(chromo::projS(&matrix(arg(0)?)?, &f(1)?, &f(2)?, &f(3)?)?),
            "fact" => {
                let n = nat_arg(arg(0)?)?;
                if n > 200 {
                    return Err(Fail::Kernel(KernelError::new(
                        ErrorCode::Overflow,
                        format!("fact({n}) exceeds cap 200"),
                    )));
                }
                let mut r = F::from_int(c, 1)?;
                for k in 2..=n {
                    r = r.mul(&F::from_int(c, k as i128)?)?;
                    if r.is_zero() {
                        break;
                    }
                }
                s(r)
            }
            "binom" => {
                let b = poly::binom(nat_arg(arg(0)?)? as u64, nat_arg(arg(1)?)? as u64)?;
                s(F::from_int(c, i128::try_from(b).map_err(|_| Fail::Unsupported("binom > i128".into()))?)?)
            }
            "poly" => Ok(vecv(poly::strip(a.iter().map(scalar).collect::<R<Vec<F>>>()?))),
            "padd" => Ok(vecv(poly::padd(c, &f(0)?, &f(1)?)?)),
            "pmul" => Ok(vecv(poly::pmul(c, &f(0)?, &f(1)?)?)),
            "pscale" => Ok(vecv(poly::pscale(&scalar(arg(0)?)?, &f(1)?)?)),
            "peval" => s(poly::peval(c, &f(0)?, &scalar(arg(1)?)?)?),
            "pcomp" => Ok(vecv(poly::pcomp(c, &f(0)?, &f(1)?)?)),
            "psubd" => Ok(vecv(poly::psubd(c, &f(0)?, nat_arg(arg(1)?)?)?)),
            "pderiv" => Ok(vecv(poly::pderiv(c, &f(0)?)?)),
            "ptaylor" => Ok(V::L(poly::ptaylor(c, &f(0)?)?.into_iter().map(vecv).collect())),
            "strunc" => Ok(vecv(poly::strunc(&f(0)?, nat_arg(arg(1)?)?))),
            "scomp" => Ok(vecv(poly::scomp(c, &f(0)?, &f(1)?, nat_arg(arg(2)?)?)?)),
            "sinv" => Ok(vecv(poly::sinv(c, &f(0)?, nat_arg(arg(1)?)?)?)),
            other => Err(Fail::Unsupported(format!("function {other}"))),
        }
    }
}

pub(super) fn parse_expr_alg(src: &str) -> R<E> {
    parse_expr(src).map_err(|msg| {
        if msg.contains("decimal/float literal") {
            Fail::Kernel(KernelError::new(ErrorCode::FloatLiteral, msg))
        } else {
            Fail::Mismatch(msg)
        }
    })
}

pub(super) fn eval<F: Dom>(c: &F::Ctx, env: &BTreeMap<String, V<F>>, src: &str) -> R<V<F>> {
    let e = parse_expr_alg(src)?;
    Ev { c, env }.ev(&e)
}

pub(super) fn lit_value<F: Dom>(c: &F::Ctx, v: &J) -> R<V<F>> {
    match v {
        J::Arr(xs) => Ok(V::L(xs.iter().map(|x| lit_value(c, x)).collect::<R<_>>()?)),
        _ => Ok(V::S(F::lit(c, v)?)),
    }
}

pub(super) fn run_lets<F: Dom>(c: &F::Ctx, lets: &J, env: &mut BTreeMap<String, V<F>>) -> R<()> {
    for l in lets.arr() {
        let pair = l.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("let entry must be a [name, expr] pair")));
        }
        let (name, expr) = (pair[0].str().to_string(), pair[1].str());
        let v = eval(c, env, expr)?;
        env.insert(name, v);
    }
    Ok(())
}
