use super::json::MAX_PARSE_DEPTH;

#[derive(Debug, Clone)]
pub enum E {
    Int(i128),
    Name(String),
    Neg(Box<E>),
    Bin(char, Box<E>, Box<E>),
    Call(String, Vec<E>),
    List(Vec<E>),
    Index(Box<E>, usize),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Tok {
    Int(i128),
    Name(String),
    Op(char),
}

pub fn lex(src: &str) -> Result<Vec<Tok>, String> {
    if src.contains('.') {
        return Err(format!("decimal/float literal in {src:?}"));
    }
    let c: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    while i < c.len() {
        let ch = c[i];
        if ch.is_whitespace() {
            i += 1;
        } else if ch.is_ascii_digit() {
            let st = i;
            while i < c.len() && c[i].is_ascii_digit() {
                i += 1;
            }
            if matches!(c.get(i), Some('e' | 'E')) {
                let next = c.get(i + 1).copied();
                let after = c.get(i + 2).copied();
                if next.is_some_and(|d| d.is_ascii_digit())
                    || (matches!(next, Some('+' | '-')) && after.is_some_and(|d| d.is_ascii_digit()))
                {
                    return Err(format!("decimal/float literal in {src:?}"));
                }
            }
            let s: String = c[st..i].iter().collect();
            out.push(Tok::Int(s.parse().map_err(|_| format!("literal too large: {s}"))?));
        } else if ch.is_alphabetic() || ch == '_' {
            let st = i;
            while i < c.len() && (c[i].is_alphanumeric() || c[i] == '_') {
                i += 1;
            }
            out.push(Tok::Name(c[st..i].iter().collect()));
        } else if "+-*/^()[],".contains(ch) {
            out.push(Tok::Op(ch));
            i += 1;
        } else {
            return Err(format!("bad char {ch:?} in {src:?}"));
        }
    }
    Ok(out)
}

pub struct Ep {
    pub t: Vec<Tok>,
    pub i: usize,
    pub depth: usize,
}

impl Ep {
    fn enter(&mut self) -> Result<(), String> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(format!("expression nesting depth exceeds limit {MAX_PARSE_DEPTH}"));
        }
        self.depth += 1;
        Ok(())
    }
    pub fn peek(&self) -> Option<&Tok> {
        self.t.get(self.i)
    }
    pub fn eat(&mut self, c: char) -> bool {
        if self.peek() == Some(&Tok::Op(c)) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    // Python precedence: + - < * / < unary - < ^ (right-assoc) < postfix
    pub fn sum(&mut self) -> Result<E, String> {
        self.enter()?;
        let res = (|| {
            let mut l = self.prod()?;
            loop {
                if self.eat('+') {
                    l = E::Bin('+', Box::new(l), Box::new(self.prod()?));
                } else if self.eat('-') {
                    l = E::Bin('-', Box::new(l), Box::new(self.prod()?));
                } else {
                    return Ok(l);
                }
            }
        })();
        self.depth -= 1;
        res
    }
    pub fn prod(&mut self) -> Result<E, String> {
        let mut l = self.unary()?;
        loop {
            if self.eat('*') {
                l = E::Bin('*', Box::new(l), Box::new(self.unary()?));
            } else if self.eat('/') {
                l = E::Bin('/', Box::new(l), Box::new(self.unary()?));
            } else {
                return Ok(l);
            }
        }
    }
    pub fn unary(&mut self) -> Result<E, String> {
        self.enter()?;
        let res = if self.eat('-') {
            Ok(E::Neg(Box::new(self.unary()?)))
        } else if self.eat('+') {
            self.unary()
        } else {
            self.power()
        };
        self.depth -= 1;
        res
    }
    pub fn power(&mut self) -> Result<E, String> {
        let base = self.postfix()?;
        if self.eat('^') {
            Ok(E::Bin('^', Box::new(base), Box::new(self.unary()?)))
        } else {
            Ok(base)
        }
    }
    pub fn postfix(&mut self) -> Result<E, String> {
        let mut e = self.atom()?;
        loop {
            if self.eat('[') {
                let E::Int(k) = self.sum()? else {
                    return Err("index must be an integer literal".into());
                };
                if k < 0 {
                    return Err(format!("negative index {k}"));
                }
                let idx = usize::try_from(k).map_err(|_| format!("index out of range: {k}"))?;
                if !self.eat(']') {
                    return Err("expected ']' after index".into());
                }
                e = E::Index(Box::new(e), idx);
            } else {
                return Ok(e);
            }
        }
    }
    pub fn args(&mut self, close: char) -> Result<Vec<E>, String> {
        let mut a = Vec::new();
        if self.eat(close) {
            return Ok(a);
        }
        loop {
            a.push(self.sum()?);
            if self.eat(close) {
                return Ok(a);
            }
            if !self.eat(',') {
                return Err(format!("expected ',' or '{close}' in argument list"));
            }
        }
    }
    pub fn atom(&mut self) -> Result<E, String> {
        match self.peek().cloned() {
            Some(Tok::Int(n)) => {
                self.i += 1;
                Ok(E::Int(n))
            }
            Some(Tok::Name(n)) => {
                self.i += 1;
                if self.eat('(') {
                    Ok(E::Call(n, self.args(')')?))
                } else {
                    Ok(E::Name(n))
                }
            }
            Some(Tok::Op('(')) => {
                self.i += 1;
                let e = self.sum()?;
                if !self.eat(')') {
                    return Err("expected ')'".into());
                }
                Ok(e)
            }
            Some(Tok::Op('[')) => {
                self.i += 1;
                Ok(E::List(self.args(']')?))
            }
            t => Err(format!("unexpected token {t:?}")),
        }
    }
}

pub fn parse_expr(src: &str) -> Result<E, String> {
    let t = lex(src)?;
    if t.is_empty() {
        return Err("empty expression".into());
    }
    let mut p = Ep { t, i: 0, depth: 0 };
    let e = p.sum()?;
    if p.i != p.t.len() {
        return Err(format!("trailing tokens in {src:?}"));
    }
    Ok(e)
}

// ----------------------------------------------------------------------------- closed objects
