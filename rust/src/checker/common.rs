//! Shared test-harness parsers: a minimal JSON reader and the suites'
//! expression language (no external crates).
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    clippy::panic,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    dead_code,
    missing_docs
)]

// ----------------------------------------------------------------------------- JSON

#[derive(Debug, Clone)]
pub enum J {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

impl J {
    pub fn get(&self, k: &str) -> Option<&J> {
        match self {
            J::Obj(kv) => kv.iter().find(|(a, _)| a == k).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn str(&self) -> &str {
        match self {
            J::Str(s) => s,
            _ => "",
        }
    }
    pub fn arr(&self) -> &[J] {
        match self {
            J::Arr(a) => a,
            _ => &[],
        }
    }
    pub fn obj(&self) -> &[(String, J)] {
        match self {
            J::Obj(o) => o,
            _ => &[],
        }
    }
    pub fn int(&self) -> Option<i128> {
        match self {
            J::Num(s) => s.parse().ok(),
            _ => None,
        }
    }
}

/// Maximum nesting depth for JSON values and expression ASTs (prevents stack overflow).
const MAX_PARSE_DEPTH: usize = 128;

pub struct P<'a> {
    pub s: &'a [u8],
    pub i: usize,
    pub depth: usize,
}

impl P<'_> {
    /// Strict RFC 8259 whitespace: SP (0x20), HTAB (0x09), LF (0x0A), CR (0x0D).
    pub fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }

    pub fn val(&mut self) -> J {
        self.try_val().expect("valid json")
    }

    fn parse_u_escape(&mut self) -> Result<u16, String> {
        let hex_bytes =
            self.s.get(self.i + 1..self.i + 5).ok_or_else(|| "truncated \\u escape in JSON string".to_string())?;
        if !hex_bytes.iter().all(u8::is_ascii_hexdigit) {
            return Err("invalid hex digit in \\u escape".into());
        }
        let h = std::str::from_utf8(hex_bytes).map_err(|_| "invalid UTF-8 in \\u escape".to_string())?;
        let code = u16::from_str_radix(h, 16).map_err(|_| format!("invalid hex in \\u escape: {h}"))?;
        self.i += 4;
        Ok(code)
    }

    pub fn try_val(&mut self) -> Result<J, String> {
        self.ws();
        let b = *self.s.get(self.i).ok_or_else(|| "unexpected end of JSON input".to_string())?;
        match b {
            b'{' => {
                if self.depth >= MAX_PARSE_DEPTH {
                    return Err(format!("JSON nesting depth exceeds limit {MAX_PARSE_DEPTH}"));
                }
                self.depth += 1;
                self.i += 1;
                let mut kv: Vec<(String, J)> = Vec::new();
                let mut first = true;
                let res = loop {
                    self.ws();
                    let Some(&next) = self.s.get(self.i) else {
                        break Err("unterminated JSON object".to_string());
                    };
                    if next == b'}' {
                        self.i += 1;
                        break Ok(J::Obj(kv));
                    }
                    if !first {
                        if next != b',' {
                            break Err("expected ',' or '}' in JSON object".into());
                        }
                        self.i += 1;
                        self.ws();
                    }
                    first = false;
                    let k = match self.try_val() {
                        Ok(J::Str(k)) => k,
                        Ok(_) => break Err("JSON object key must be a string".into()),
                        Err(e) => break Err(e),
                    };
                    if kv.iter().any(|(existing, _)| existing == &k) {
                        break Err(format!("duplicate JSON object key '{k}'"));
                    }
                    self.ws();
                    if self.s.get(self.i) != Some(&b':') {
                        break Err("expected ':' after JSON object key".into());
                    }
                    self.i += 1;
                    match self.try_val() {
                        Ok(v) => kv.push((k, v)),
                        Err(e) => break Err(e),
                    }
                };
                self.depth -= 1;
                res
            }
            b'[' => {
                if self.depth >= MAX_PARSE_DEPTH {
                    return Err(format!("JSON nesting depth exceeds limit {MAX_PARSE_DEPTH}"));
                }
                self.depth += 1;
                self.i += 1;
                let mut a = Vec::new();
                let mut first = true;
                let res = loop {
                    self.ws();
                    let Some(&next) = self.s.get(self.i) else {
                        break Err("unterminated JSON array".to_string());
                    };
                    if next == b']' {
                        self.i += 1;
                        break Ok(J::Arr(a));
                    }
                    if !first {
                        if next != b',' {
                            break Err("expected ',' or ']' in JSON array".into());
                        }
                        self.i += 1;
                        self.ws();
                    }
                    first = false;
                    match self.try_val() {
                        Ok(v) => a.push(v),
                        Err(e) => break Err(e),
                    }
                };
                self.depth -= 1;
                res
            }
            b'"' => {
                self.i += 1;
                let mut out = Vec::new();
                loop {
                    let ch = *self.s.get(self.i).ok_or_else(|| "unterminated JSON string".to_string())?;
                    if ch == b'"' {
                        self.i += 1;
                        break;
                    }
                    if ch == b'\\' {
                        self.i += 1;
                        let esc = *self.s.get(self.i).ok_or_else(|| "unterminated JSON escape".to_string())?;
                        match esc {
                            b'n' => out.push(b'\n'),
                            b'r' => out.push(b'\r'),
                            b't' => out.push(b'\t'),
                            b'"' => out.push(b'"'),
                            b'\\' => out.push(b'\\'),
                            b'/' => out.push(b'/'),
                            b'b' => out.push(0x08),
                            b'f' => out.push(0x0c),
                            b'u' => {
                                let code = self.parse_u_escape()?;
                                let c = if (0xD800..=0xDBFF).contains(&code) {
                                    // High surrogate: must be immediately followed by \uXXXX low surrogate.
                                    if self.s.get(self.i + 1) != Some(&b'\\') || self.s.get(self.i + 2) != Some(&b'u') {
                                        return Err("unpaired high UTF-16 surrogate in \\u escape".into());
                                    }
                                    self.i += 2; // point at 'u'
                                    let low = self.parse_u_escape()?;
                                    if !(0xDC00..=0xDFFF).contains(&low) {
                                        return Err("invalid low UTF-16 surrogate in \\u escape".into());
                                    }
                                    let cp =
                                        0x10000u32 + ((u32::from(code) - 0xD800) << 10) + (u32::from(low) - 0xDC00);
                                    char::from_u32(cp)
                                        .ok_or_else(|| "invalid Unicode scalar from surrogate pair".to_string())?
                                } else if (0xDC00..=0xDFFF).contains(&code) {
                                    return Err("unpaired low UTF-16 surrogate in \\u escape".into());
                                } else {
                                    char::from_u32(u32::from(code))
                                        .ok_or_else(|| "invalid Unicode scalar in \\u escape".to_string())?
                                };
                                let mut buf = [0u8; 4];
                                out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
                            }
                            other => return Err(format!("invalid JSON escape: \\{}", other as char)),
                        }
                    } else if ch < 0x20 {
                        return Err("unescaped control character in JSON string".into());
                    } else {
                        out.push(ch);
                    }
                    self.i += 1;
                }
                String::from_utf8(out).map(J::Str).map_err(|_| "invalid UTF-8 in JSON string".to_string())
            }
            b't' => {
                if self.s.get(self.i..self.i + 4) == Some(b"true") {
                    self.i += 4;
                    Ok(J::Bool(true))
                } else {
                    Err("invalid JSON token starting with 't'".into())
                }
            }
            b'f' => {
                if self.s.get(self.i..self.i + 5) == Some(b"false") {
                    self.i += 5;
                    Ok(J::Bool(false))
                } else {
                    Err("invalid JSON token starting with 'f'".into())
                }
            }
            b'n' => {
                if self.s.get(self.i..self.i + 4) == Some(b"null") {
                    self.i += 4;
                    Ok(J::Null)
                } else {
                    Err("invalid JSON token starting with 'n'".into())
                }
            }
            b'-' | b'0'..=b'9' => {
                // Strict RFC 8259 number grammar: -? (0 | [1-9][0-9]*) (\.[0-9]+)? ([eE][+-]?[0-9]+)?
                let st = self.i;
                if self.s.get(self.i) == Some(&b'-') {
                    self.i += 1;
                }
                match self.s.get(self.i) {
                    Some(b'0') => {
                        self.i += 1;
                        if matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                            return Err("invalid JSON number: leading zero".into());
                        }
                    }
                    Some(b'1'..=b'9') => {
                        self.i += 1;
                        while matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                            self.i += 1;
                        }
                    }
                    _ => return Err("invalid JSON number".into()),
                }
                if self.s.get(self.i) == Some(&b'.') {
                    self.i += 1;
                    let frac_st = self.i;
                    while matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                        self.i += 1;
                    }
                    if self.i == frac_st {
                        return Err("invalid JSON number: missing fractional digits".into());
                    }
                }
                if matches!(self.s.get(self.i), Some(b'e' | b'E')) {
                    self.i += 1;
                    if matches!(self.s.get(self.i), Some(b'+' | b'-')) {
                        self.i += 1;
                    }
                    let exp_st = self.i;
                    while matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                        self.i += 1;
                    }
                    if self.i == exp_st {
                        return Err("invalid JSON number: missing exponent digits".into());
                    }
                }
                let raw = std::str::from_utf8(&self.s[st..self.i]).map_err(|_| "invalid number".to_string())?;
                Ok(J::Num(raw.to_string()))
            }
            other => Err(format!("unexpected JSON byte {:?}", other as char)),
        }
    }
}

/// Non-panicking strict JSON parser: refuses RFC 8259 syntax errors, duplicate
/// object keys, invalid escapes/surrogates, excessive nesting, and trailing bytes.
pub fn parse_json_strict(s: &str) -> Result<J, String> {
    let mut p = P { s: s.as_bytes(), i: 0, depth: 0 };
    let v = p.try_val()?;
    p.ws();
    if p.i < p.s.len() {
        return Err("trailing characters after the JSON value".into());
    }
    Ok(v)
}

pub fn parse_json(s: &str) -> J {
    parse_json_strict(s).expect("valid json")
}

// ----------------------------------------------------------------------------- expressions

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

/// Is this JSON number a float (has a fraction or exponent)?
fn is_float(n: &str) -> bool {
    n.contains(['.', 'e', 'E'])
}

/// An integer, or a rational string "p/q" / "n" with integer parts (no floats).
fn int_or_ratio(j: &J) -> bool {
    match j {
        J::Num(n) => !is_float(n),
        J::Str(s) => {
            let ok = |t: &str| {
                let t = t.trim();
                let t = t.strip_prefix('-').unwrap_or(t);
                !t.is_empty() && t.chars().all(|c| c.is_ascii_digit())
            };
            match s.split_once('/') {
                Some((a, b)) => ok(a) && ok(b),
                None => ok(s),
            }
        }
        _ => false,
    }
}

fn exprs_list(j: Option<&J>, what: &str) -> Result<(), String> {
    match j {
        None => Ok(()),
        Some(J::Arr(xs)) if xs.iter().all(|x| matches!(x, J::Str(_))) => Ok(()),
        Some(_) => Err(format!("{what} must be a list of expression strings")),
    }
}

fn only(obj: &J, allowed: &[&str], what: &str) -> Result<(), String> {
    let J::Obj(kv) = obj else { return Err(format!("{what} must be an object")) };
    let mut bad: Vec<&str> = kv.iter().map(|(k, _)| k.as_str()).filter(|k| !allowed.contains(k)).collect();
    bad.sort_unstable();
    let bad: Vec<String> = bad.iter().map(|k| format!("'{k}'")).collect();
    if bad.is_empty() {
        Ok(())
    } else {
        Err(format!("field(s) [{}] not defined in {what}", bad.join(", ")))
    }
}

/// The closed `holds` registry (§4.1, v0.1.1).
pub const HOLDS_REGISTRY: [&str; 5] =
    ["rel_is_order", "top_maximal", "pasts_unchanged", "natural_rel", "newborn_is_post"];

/// The closed input-policy registry (§4.1, v0.1.1).
pub const POLICIES: [&str; 1] = ["gregarious_mod3"];

/// The spec's argument list for each registry predicate (§4.1 table).
fn holds_args(name: &str) -> &'static [&'static str] {
    if name == "pasts_unchanged" {
        &["R_prev", "R"]
    } else {
        &["R"]
    }
}

/// Does this predicate (or expression list) mention `R_prev`?
fn mentions_r_prev(p: &J) -> bool {
    ["zero", "nonzero", "holds"]
        .iter()
        .any(|k| p.get(k).map(J::arr).unwrap_or(&[]).iter().any(|x| x.str().contains("R_prev")))
}

/// `predicate {zero, nonzero, member, holds}` (§4.1): each part optional; the
/// expression parts are lists of strings, `member` a list of tuples, `holds` a
/// list of registry calls with the spec's argument lists.
fn closed_predicate(p: &J) -> Result<(), String> {
    only(p, &["zero", "nonzero", "member", "holds"], "predicate")?;
    exprs_list(p.get("zero"), "predicate.zero")?;
    exprs_list(p.get("nonzero"), "predicate.nonzero")?;
    if let Some(m) = p.get("member") {
        if !matches!(m, J::Arr(xs) if xs.iter().all(|x| matches!(x, J::Arr(_)))) {
            return Err("predicate.member must be a list of tuples".into());
        }
    }
    let hs: &[J] = match p.get("holds") {
        None => &[],
        Some(J::Arr(xs)) if xs.iter().all(|x| matches!(x, J::Str(_))) => xs,
        Some(_) => return Err("predicate.holds must be a list of calls".into()),
    };
    for h in hs {
        let call = h.str().trim();
        let name = call.split('(').next().unwrap_or("").trim();
        if !HOLDS_REGISTRY.contains(&name) {
            return Err(format!("unknown built-in predicate '{name}' in holds"));
        }
        let args: Option<Vec<&str>> = call
            .strip_prefix(name)
            .map(str::trim)
            .and_then(|r| r.strip_prefix('('))
            .and_then(|r| r.strip_suffix(')'))
            .map(|r| r.split(',').map(str::trim).collect());
        let want = holds_args(name);
        if args.as_deref() != Some(want) {
            return Err(format!("holds call '{call}': {name} takes ({})", want.join(", ")));
        }
    }
    if spec_v02() && p.obj().is_empty() {
        return Err("predicate needs at least one part (v0.2)".into());
    }
    Ok(())
}

fn closed_invariant(i: &J) -> Result<(), String> {
    match i {
        J::Str(_) => Ok(()),
        J::Arr(xs) => xs.iter().try_for_each(closed_invariant),
        J::Obj(_) => {
            only(i, &["predicate", "name", "over"], "invariant").map_err(|e| {
                format!(
                    "{} not allowed",
                    e.replace("field(s) ", "invariant keys ").replace(" not defined in invariant", "")
                )
            })?;
            let Some(p) = i.get("predicate") else { return Err("invariant object needs predicate".into()) };
            closed_predicate(p)?;
            match i.get("over") {
                None if mentions_r_prev(p) => Err("a two-state predicate (R_prev) needs over = 'step'".into()),
                None => Ok(()),
                Some(J::Str(o)) if o == "step" => Ok(()),
                Some(o) => Err(format!("over must be 'step', got {o:?}")),
            }
        }
        _ => Err("invariant must be a string, an object or a list".into()),
    }
}

/// v0.1.1 §4.1 closed schema: an unknown field in one of the fully defined
/// objects is a format error. All other objects (and entry metadata) are open.
#[allow(dead_code)]
pub fn closed_objects(c: &J) -> Result<(), String> {
    if spec_v02_shapes() && c.get("method").map(J::str) == Some("compute") {
        const COMPUTE_KEYS: &[&str] = &[
            "method",
            "inputs",
            "let",
            "expect",
            "expect_est",
            "expect_exact",
            "domain",
            "types",
            "defs",
            "nonzero",
            "certificate",
            "inverse_witness",
            "decimal",
            "tags",
        ];
        for (k, _) in c.obj() {
            if !COMPUTE_KEYS.contains(&k.as_str()) {
                return Err(format!("unknown key '{k}' on compute check (v0.2)"));
            }
        }
        if let Some(ex) = c.get("expect") {
            if !matches!(ex, J::Obj(_)) {
                return Err("compute.expect must be an object (v0.2)".into());
            }
        }
    }
    if let Some(inv) = c.get("invariant") {
        closed_invariant(inv)?;
    }
    if let Some(is) = c.get("input_set") {
        // §4.1 defines only the object form {ranges, where_zero}
        only(is, &["ranges", "where_zero"], "input_set")?;
        exprs_list(is.get("where_zero"), "input_set.where_zero")?;
    }
    let closed_process = c.get("input").is_none() && c.get("input_set").is_none();
    if let Some(lv) = c.get("live") {
        only(
            lv,
            &["within", "zero", "predicate", "starts", "inputs", "states_k_max", "domain", "expect_starts"],
            "live",
        )?;
        match (lv.get("zero"), lv.get("predicate")) {
            (Some(_), Some(_)) | (None, None) => return Err("live needs exactly one of zero | predicate".into()),
            (Some(z), None) => exprs_list(Some(z), "live.zero")?,
            (None, Some(p)) => {
                closed_predicate(p)?;
                if mentions_r_prev(p) {
                    return Err("live.predicate is one-state: R_prev is not available".into());
                }
            }
        }
        match lv.get("starts") {
            None => return Err("live.starts is required".into()),
            Some(J::Str(s)) if s == "reachable" => {
                if lv.get("states_k_max").is_none() {
                    return Err("starts = 'reachable' requires states_k_max".into());
                }
            }
            Some(s @ J::Obj(_)) => {
                only(s, &["ranges", "where_zero"], "live.starts")?;
                exprs_list(s.get("where_zero"), "live.starts.where_zero")?;
            }
            Some(_) => return Err("live.starts must be {ranges, where_zero} or 'reachable'".into()),
        }
        match lv.get("inputs") {
            None if closed_process => {}
            Some(_) if closed_process => {
                return Err("a closed process (no input) has one input sequence and omits 'inputs'".into())
            }
            None => return Err("live: 'inputs' is required for a process with inputs".into()),
            Some(J::Str(s)) if s == "all" || s == "exists" => {
                // a finite input set per state: input_set, or input "stem" | "selection"
                let enumerated = matches!(c.get("input"), Some(J::Str(k)) if k == "stem" || k == "selection");
                if c.get("input_set").is_none() && !enumerated {
                    return Err(format!("live: inputs = '{s}' needs a declared finite input set (input_set, or input 'stem' | 'selection')"));
                }
            }
            Some(J::Str(s)) => return Err(format!("live: inputs = '{s}' is not allowed (all | exists | {{policy}})")),
            Some(p @ J::Obj(_)) => {
                only(p, &["policy"], "live.inputs")?;
                let name = p.get("policy").map_or("", J::str);
                if !POLICIES.contains(&name) {
                    return Err(format!("unknown input policy '{name}'"));
                }
            }
            Some(_) => return Err("live.inputs must be 'all', 'exists' or {policy}".into()),
        }
    }
    if let Some(cert) = c.get("certificate") {
        if let Some(ex) = cert.get("exhaustive") {
            if !matches!(ex, J::Obj(_)) {
                return Err("exhaustive must be an object".into());
            }
            if ex.get("states_k_max").is_some() {
                only(ex, &["states_k_max", "expect"], "certificate.exhaustive")?;
                if let Some(e) = ex.get("expect") {
                    only(e, &["states", "pairs", "widen"], "exhaustive.expect")?;
                }
            } else {
                only(ex, &["domain", "ranges", "expect"], "certificate.exhaustive")?;
                if let Some(e) = ex.get("expect") {
                    only(e, &["states", "satisfying"], "exhaustive.expect")?;
                }
            }
        }
        if let Some(fz) = cert.get("factorization") {
            let J::Arr(items) = fz else { return Err("certificate.factorization must be a list".into()) };
            for f in items {
                only(f, &["of", "c", "factors"], "certificate.factorization item")?;
                if !matches!(f.get("of"), Some(J::Str(_))) {
                    return Err("factorization item needs 'of' (an expression string)".into());
                }
                exprs_list(f.get("factors"), "factorization.factors")?;
                if f.get("factors").is_none() {
                    return Err("factorization item needs 'factors'".into());
                }
                match f.get("c") {
                    // Items are closed with integer entries, so a float is a format error (both modes)
                    Some(k) if !int_or_ratio(k) => {
                        return Err(format!("factorization.c must be an integer or \"p/q\", got {k:?}"))
                    }
                    None if spec_v02() => return Err("factorization item needs 'c' (v0.2)".into()),
                    _ => {}
                }
            }
        }
        if let Some(u) = cert.get("uses_hypotheses") {
            if !matches!(u, J::Arr(xs) if xs.iter().all(|x| matches!(x, J::Str(_)))) {
                return Err("certificate.uses_hypotheses must be a list of strings".into());
            }
        }
    }
    exprs_list(c.get("assumptions_nonneg"), "assumptions_nonneg")?;
    if spec_v02() {
        v02_claim(c)?;
    }
    if let Some(x) = c.get("inner") {
        closed_objects(x)?;
    }
    for k in ["checks", "blocks"] {
        for x in c.get(k).map(J::arr).unwrap_or(&[]) {
            closed_objects(x)?;
        }
    }
    Ok(())
}

// ----------------------------------------------------------------------------- v0.2-only rules

/// Spec §4.1 METHOD names.
pub const METHODS: [&str; 11] =
    ["compute", "identity", "sos", "sos_multi", "grid", "process", "order", "conv_pair", "reject", "all", "mset"];

/// Envelope `kind` values (v0.2, closed).
pub const KINDS: [&str; 6] = ["exact", "identity", "inequality", "process", "rejection", "estimate"];

fn name_ok(n: &str) -> Result<(), String> {
    let mut cs = n.chars();
    let lexical =
        cs.next().is_some_and(|c| c.is_ascii_alphabetic()) && cs.all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !lexical {
        return Err(format!("name '{n}' must match [A-Za-z][A-Za-z0-9_]* (v0.2)"));
    }
    if n == "R_prev" || HOLDS_REGISTRY.contains(&n) || METHODS.contains(&n) {
        return Err(format!("name '{n}' is reserved and cannot be bound (v0.2)"));
    }
    Ok(())
}

pub(crate) fn no_floats(j: &J, at: &str) -> Result<(), String> {
    match j {
        J::Num(n) if is_float(n) => Err(format!("JSON float {n} at {at} (v0.2: floats are format errors everywhere)")),
        J::Arr(xs) => xs.iter().try_for_each(|x| no_floats(x, at)),
        J::Obj(kv) => kv.iter().try_for_each(|(k, v)| no_floats(v, k)),
        _ => Ok(()),
    }
}

/// v0.2 claim rules: closed `certificate` per method, bound names, required
/// `expect_detail` for CertificateInvalid, and no JSON floats.
fn v02_claim(c: &J) -> Result<(), String> {
    let m = c.get("method").map_or("", J::str);
    no_floats(c, m)?;
    if m == "compute" && c.get("expect").is_none() && c.get("expect_exact").is_none() && c.get("expect_est").is_none() {
        return Err(
            "compute (v0.2) requires at least one expectation ('expect', 'expect_exact', or 'expect_est')".into()
        );
    }
    if let Some(cert) = c.get("certificate") {
        let allowed: &[&str] = match m {
            "identity" | "compute" => &["factorization"],
            // "" = a sos_multi block (blocks carry no method)
            "sos" | "" => {
                &["multiplier", "multiplier_sos", "squares", "constraints", "uses_hypotheses", "factorization"]
            }
            "process" => &["inductive", "pre_multipliers", "exhaustive"],
            _ => &[],
        };
        only(cert, allowed, &format!("{m}.certificate (v0.2)"))?;
    }
    // binders
    for l in c.get("let").map(J::arr).unwrap_or(&[]) {
        name_ok(l.arr().first().map_or("", J::str))?;
    }
    for k in ["vars", "state", "params"] {
        for v in c.get(k).map(J::arr).unwrap_or(&[]) {
            name_ok(v.str())?;
        }
    }
    if let Some(J::Arr(xs)) = c.get("input") {
        xs.iter().try_for_each(|v| name_ok(v.str()))?;
    }
    for d in c.get("defs").map(J::arr).unwrap_or(&[]) {
        name_ok(d.get("name").map_or("", J::str))?;
        for p in d.get("params").map(J::arr).unwrap_or(&[]) {
            name_ok(p.str())?;
        }
    }
    for (k, sj) in c.get("series").map(J::obj).unwrap_or(&[]) {
        name_ok(k)?;
        for i in sj.get("indices").map(J::arr).unwrap_or(&[]) {
            name_ok(i.str())?;
        }
    }
    if m == "compute" {
        for (k, _) in c.get("inputs").map(J::obj).unwrap_or(&[]) {
            name_ok(k)?;
        }
    }
    if m == "reject"
        && c.get("expect_error").map(J::str) == Some("CertificateInvalid")
        && !matches!(c.get("expect_detail"), Some(J::Str(s)) if !s.is_empty())
    {
        return Err("'expect_detail' is a required property for CertificateInvalid (v0.2)".into());
    }
    if spec_v02_shapes() {
        no_ge_gt(c, m)?;
        v02_shapes(c, m)?;
    }
    Ok(())
}

/// Keys whose string values are free text, never expressions.
const FREE_TEXT_KEYS: [&str; 5] = ["expect_detail", "expect_format_error", "note", "notes", "title"];

/// Does `src` call `name(` (identifier boundary on the left, optional spaces)?
fn calls(src: &str, name: &str) -> bool {
    let b = src.as_bytes();
    src.match_indices(name).any(|(i, _)| {
        let left_ok = i == 0 || b.get(i - 1).is_none_or(|c| !(c.is_ascii_alphanumeric() || *c == b'_'));
        let rest = src.get(i + name.len()..).unwrap_or("").trim_start();
        left_ok && rest.starts_with('(')
    })
}

/// The v0.2 comparison builtins (ADDENDUM A2; spec-owner ruling).
pub const COMPARISONS: [&str; 3] = ["le", "lt", "eq"];

/// One call `f(args…)` against the v0.2 comparison rules (A2, A4.3, A4.4).
fn call_rule(f: &str, argc: Option<usize>) -> Result<(), String> {
    match f {
        "ge" | "gt" => Err(format!("{f} is not a v0.2 built-in (comparisons are le, lt, eq; the migrator swaps the arguments)")),
        "est_le" => Err("est_le is retired in v0.2 (no alias; the migrator rewrites it to le)".into()),
        _ if COMPARISONS.contains(&f) => match argc {
            Some(n) if n != 2 => Err(format!("{f} takes two arguments, got {n} (v0.2 A4.4: arity is a format error)")),
            _ => Ok(()),
        },
        // A4.3: a half-width written in a claim is not a certificate; estimator(name, r) only
        "estimator" => match argc {
            Some(n) if n != 2 => Err(format!("estimator takes (name, r), got {n} arguments (v0.2 A4.3: a bound written in a claim is not a certificate)")),
            _ => Ok(()),
        },
        _ => Ok(()),
    }
}

fn expr_calls(e: &E, out: &mut Vec<(String, usize)>) {
    match e {
        E::Call(f, args) => {
            out.push((f.clone(), args.len()));
            args.iter().for_each(|a| expr_calls(a, out));
        }
        E::Neg(x) | E::Index(x, _) => expr_calls(x, out),
        E::Bin(_, a, b) => {
            expr_calls(a, out);
            expr_calls(b, out);
        }
        E::List(xs) => xs.iter().for_each(|a| expr_calls(a, out)),
        E::Int(_) | E::Name(_) => {}
    }
}

/// The v0.2 comparison rules on one string: parsed when it is an expression
/// (arity checked); otherwise a lexical scan for the banned names.
pub fn comparison_rules(src: &str) -> Result<(), String> {
    match parse_expr(src) {
        Ok(e) => {
            let mut cs = Vec::new();
            expr_calls(&e, &mut cs);
            cs.iter().try_for_each(|(f, n)| call_rule(f, Some(*n)))
        }
        Err(_) => ["ge", "gt", "est_le"].into_iter().filter(|f| calls(src, f)).try_for_each(|f| call_rule(f, None)),
    }
}

/// Spec-owner ruling (GRANUM_SPEC=0.2): the comparison builtins are exactly `le`,
/// `lt`, `eq`, each with two arguments; `ge`/`gt`/`est_le` and a wrong arity are
/// format errors, raised before anything is evaluated.
fn no_ge_gt(j: &J, at: &str) -> Result<(), String> {
    match j {
        J::Str(s) => comparison_rules(s).map_err(|e| format!("{e} at {at}: {s:?}")),
        J::Arr(xs) => xs.iter().try_for_each(|x| no_ge_gt(x, at)),
        J::Obj(kv) => {
            kv.iter().filter(|(k, _)| !FREE_TEXT_KEYS.contains(&k.as_str())).try_for_each(|(k, v)| no_ge_gt(v, k))
        }
        _ => Ok(()),
    }
}

/// Reserved slot names of a claim form (ruling: only within their own form).
fn slot_names(m: &str) -> &'static [&'static str] {
    match m {
        "order" => &["R"],
        "conv_pair" => &["P", "S"],
        _ => &[],
    }
}

/// `order.expect` keys with fixed meanings.
pub const ORDER_EXPECT_RESERVED: [&str; 3] = ["R", "tests", "height"];

fn construct_expr(k: &J, at: &str) -> Result<(), String> {
    let J::Obj(kv) = k else {
        return Err(format!("{at} must be an object {{perm2d | rule | to_reflexive | to_strict}}"));
    };
    let [(key, v)] = kv.as_slice() else {
        return Err(format!("{at} must have exactly one of perm2d | rule | to_reflexive | to_strict"));
    };
    match key.as_str() {
        "perm2d" => match v {
            J::Arr(ps)
                if ps.len() == 2
                    && ps.iter().all(|p| matches!(p, J::Arr(xs) if xs.iter().all(|x| x.int().is_some()))) =>
            {
                Ok(())
            }
            _ => Err(format!("{at}.perm2d must be [sigma, tau] (two integer lists)")),
        },
        "rule" => {
            // Registry {name: rel | refl_rel | refl_closure, n, pairs}
            only(v, &["name", "n", "pairs"], &format!("{at}.rule"))?;
            let name = v.get("name").map_or("", J::str);
            if !CONSTRUCT_RULES.contains(&name) {
                return Err(format!("{at}.rule: unknown rule '{name}' (registry {CONSTRUCT_RULES:?})"));
            }
            if v.get("n").and_then(J::int).is_none_or(|n| n < 0) || !matches!(v.get("pairs"), Some(J::Arr(_))) {
                return Err(format!("{at}.rule needs n (int >= 0) and pairs (list)"));
            }
            Ok(())
        }
        "to_reflexive" | "to_strict" => construct_expr(v, &format!("{at}.{key}")),
        other => Err(format!("{at}: unknown constructor '{other}'")),
    }
}

/// Final v0.2 shape rulings (GRANUM_SPEC=0.2 only).
fn v02_shapes(c: &J, m: &str) -> Result<(), String> {
    if let Some(inv) = c.get("invariant") {
        let J::Arr(items) = inv else { return Err("invariant is not of type 'array' (v0.2: always a list)".into()) };
        for it in items {
            if !matches!(it, J::Obj(_)) {
                return Err(format!(
                    "invariant item must be an inline object {{predicate, name?, over?}} (v0.2), got {it:?}"
                ));
            }
        }
    }
    if let Some(st) = c.get("step") {
        if let J::Obj(_) = st {
            if st.get("map").is_some() {
                only(st, &["map"], "step {map}")?;
            }
        }
    }
    let slots = slot_names(m);
    for l in c.get("let").map(J::arr).unwrap_or(&[]) {
        let n = l.arr().first().map_or("", J::str);
        if slots.contains(&n) {
            return Err(format!("'{n}' is a reserved slot of {m} and cannot be bound in let (v0.2)"));
        }
    }
    match m {
        "order" => {
            match (c.get("R").is_some(), c.get("construct")) {
                (true, Some(_)) => return Err("order: exactly one of R | construct (both given) (v0.2)".into()),
                (false, None) => return Err("order: 'construct' is a required property when R is absent (v0.2)".into()),
                (false, Some(k)) => construct_expr(k, "order.construct")?,
                (true, None) => {}
            }
            if c.get("perm2d").is_some() {
                return Err("order.perm2d moved to construct.perm2d (v0.2)".into());
            }
            if let Some(sf @ J::Obj(_)) = c.get("strict_form") {
                only(sf, &["construct"], "order.strict_form")?;
                construct_expr(
                    sf.get("construct").ok_or("order.strict_form needs construct")?,
                    "order.strict_form.construct",
                )?;
            }
            let bound: Vec<&str> =
                c.get("let").map(J::arr).unwrap_or(&[]).iter().map(|l| l.arr().first().map_or("", J::str)).collect();
            for (k, _) in c.get("expect").map(J::obj).unwrap_or(&[]) {
                if !ORDER_EXPECT_RESERVED.contains(&k.as_str()) && !bound.contains(&k.as_str()) {
                    return Err(format!("order.expect: '{k}' is neither a reserved key {ORDER_EXPECT_RESERVED:?} nor bound in order.let (v0.2)"));
                }
            }
        }
        "conv_pair" => {
            let k = c.get("construct");
            if let Some(k) = k {
                only(k, &["P", "S"], "conv_pair.construct")?;
            }
            for x in ["P", "S"] {
                match (c.get(x).is_some(), k.and_then(|k| k.get(x))) {
                    (true, Some(_)) => {
                        return Err(format!("conv_pair: exactly one of {x} | construct.{x} (both given) (v0.2)"))
                    }
                    (false, None) => {
                        return Err(format!("conv_pair: '{x}' is a required property (or construct.{x}) (v0.2)"))
                    }
                    (false, Some(e)) => construct_expr(e, &format!("conv_pair.construct.{x}"))?,
                    (true, None) => {}
                }
            }
        }
        _ => {}
    }
    Ok(())
}

/// v0.2 envelope rules for a suite entry: `kind` required, closed list, and
/// `rejection` ⇒ `check.method = reject`. Other metadata stays non-semantic.
#[allow(dead_code)]
pub fn v02_envelope(e: &J) -> Result<(), String> {
    if !spec_v02() {
        return Ok(());
    }
    no_floats(e, "entry")?;
    let kind = e.get("kind").ok_or("'kind' is a required property of an entry (v0.2)")?.str();
    if !KINDS.contains(&kind) {
        return Err(format!("unknown entry kind '{kind}' (v0.2)"));
    }
    if kind == "rejection" && e.get("check").and_then(|c| c.get("method")).map(J::str) != Some("reject") {
        return Err("kind 'rejection' requires check.method = reject (v0.2)".into());
    }
    if spec_v02_shapes() {
        source_objects(e.get("source"))?;
    }
    Ok(())
}

/// v0.2: `source` is a list of `{ref, where}` objects, not pairs.
#[allow(dead_code)]
pub fn source_objects(src: Option<&J>) -> Result<(), String> {
    for s in src.map(J::arr).unwrap_or(&[]) {
        if !matches!(s, J::Obj(_)) {
            return Err("source items must be {ref, where} objects, not pairs (v0.2)".into());
        }
        only(s, &["ref", "where"], "source item")?;
    }
    Ok(())
}

// ----------------------------------------------------------------------------- v0.2 construct kinds

/// `construct.rule` registry (CAUSAL_NOTES `construct_rule`): each builds an
/// unsealed Rel `{name, n, pairs}`; the slot's certificate seals it.
pub const CONSTRUCT_RULES: [&str; 3] = ["rel", "refl_rel", "refl_closure"];

/// Kind produced by a construct layer.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CKind {
    /// unsealed relation (rule): fits any slot, sealed there
    Rel,
    /// reflexive partial order
    Order,
    /// strict partial order
    Strict,
}

/// Why a construct's kind check did not produce a kind.
#[allow(dead_code)]
#[derive(Debug)]
pub enum ConstructErr {
    /// KindMismatch, detail names the failing layer (path).
    Kind(crate::KernelError),
    /// a rule outside the registry (normally refused earlier by the format check).
    Rule,
}

fn kind_name(k: CKind) -> &'static str {
    match k {
        CKind::Rel => "a Rel",
        CKind::Order => "an Order",
        CKind::Strict => "a StrictOrder",
    }
}

fn kind_mismatch(path: &str, want: CKind, got: CKind) -> ConstructErr {
    ConstructErr::Kind(crate::KernelError::new(
        crate::ErrorCode::KindMismatch,
        format!("{path}: takes {}, got {}", kind_name(want), kind_name(got)),
    ))
}

/// Kind of a construct expression, checked at every layer, innermost first:
/// perm2d builds a StrictOrder, a rule an unsealed Rel, `to_strict` takes an
/// Order, `to_reflexive` takes a StrictOrder (a Rel is neither). `path` names
/// this layer (e.g. `construct`); an argument is `<path>.<ctor>.arg`.
#[allow(dead_code)]
pub fn construct_kind(k: &J, path: &str) -> Result<CKind, ConstructErr> {
    if k.get("perm2d").is_some() {
        return Ok(CKind::Strict);
    }
    if let Some(r) = k.get("rule") {
        return if CONSTRUCT_RULES.contains(&r.get("name").map_or("", J::str)) {
            Ok(CKind::Rel)
        } else {
            Err(ConstructErr::Rule)
        };
    }
    for (ctor, takes, gives) in
        [("to_strict", CKind::Order, CKind::Strict), ("to_reflexive", CKind::Strict, CKind::Order)]
    {
        if let Some(x) = k.get(ctor) {
            let arg = format!("{path}.{ctor}.arg");
            let got = construct_kind(x, &arg)?;
            if got != takes {
                return Err(kind_mismatch(&arg, takes, got));
            }
            return Ok(gives);
        }
    }
    Err(ConstructErr::Rule)
}

/// Slot check (after the construct's own layers): a construct in a slot of kind
/// `strict` must produce that kind, or an unsealed Rel (sealed by the slot).
#[allow(dead_code)]
pub fn slot_kind(k: &J, path: &str, slot: &str, strict: bool) -> Result<(), ConstructErr> {
    let want = if strict { CKind::Strict } else { CKind::Order };
    let got = construct_kind(k, path)?;
    if got != want && got != CKind::Rel {
        return Err(kind_mismatch(slot, want, got));
    }
    Ok(())
}

/// A built construct value.
#[allow(dead_code)]
pub enum Built {
    /// unsealed relation
    Rel(crate::Rel),
    /// reflexive order
    Order(crate::Order),
    /// strict order
    Strict(crate::StrictOrder),
}

fn kind_err(m: &str) -> crate::KernelError {
    crate::KernelError::new(crate::ErrorCode::KindMismatch, m.to_string())
}

/// Prefix a KindMismatch raised at `path` with its A1 path (`<path>: <text>`),
/// unless an inner layer already located it. (A4.6, corrected: in v0.2 only
/// KindMismatch carries a path.)
fn located(path: &str, mut e: crate::KernelError) -> crate::KernelError {
    if a1_parse(&e.detail).is_none() {
        e.detail = format!("{path}: {}", e.detail);
    }
    e
}

/// The A1 root of a slot's construct layers, as A1 and the schema's
/// `constructor_layer` pattern write them: `order.R` → `construct`,
/// `conv_pair.P` → `construct.P`, `conv_pair.S` → `construct.S`,
/// `order.strict_form` → `strict_form.construct`.
#[allow(dead_code)]
pub fn construct_root(slot: &str) -> String {
    match slot.split_once('.') {
        Some(("conv_pair", x)) => format!("construct.{x}"),
        Some(("order", "strict_form")) => "strict_form.construct".into(),
        _ => "construct".into(),
    }
}

/// Build a construct (kinds already checked by [`construct_kind`]). `path` is
/// this layer's A1 path (e.g. `construct`, `construct.P`, `strict_form.construct`).
/// Only a KindMismatch carries a path (`<path>.to_strict.arg…`); other errors
/// (CertificateInvalid[perm], …) keep the bare spec 4.2 tag and their text (A4.6).
#[allow(dead_code)]
pub fn construct_build(k: &J, path: &str) -> crate::KResult<Built> {
    use crate::{Order2D, Perm, Rel};
    let ints = |j: &J| -> Vec<usize> {
        j.arr().iter().map(|x| x.int().and_then(|v| usize::try_from(v).ok()).unwrap_or(usize::MAX)).collect()
    };
    if let Some(pp) = k.get("perm2d") {
        let v: Vec<Vec<usize>> = pp.arr().iter().map(ints).collect();
        let (s, t) = (v.first().cloned().unwrap_or_default(), v.get(1).cloned().unwrap_or_default());
        return Ok(Built::Strict(Order2D::new(Perm::new(s)?, Perm::new(t)?)?.to_order()?.to_strict()));
    }
    if let Some(r) = k.get("rule") {
        let name = r.get("name").map_or("", J::str);
        let n = r.get("n").and_then(J::int).and_then(|v| usize::try_from(v).ok()).unwrap_or(0);
        // Registry rules are unkinded: a raw Rel[n], sealed by the outer layer's certificate
        let mut rel = if name == "rel" { Rel::empty(n) } else { Rel::identity(n) };
        for p in r.get("pairs").map(J::arr).unwrap_or(&[]) {
            let xy = ints(p);
            rel.insert(xy.first().copied().unwrap_or(usize::MAX), xy.get(1).copied().unwrap_or(usize::MAX))?;
        }
        return Ok(Built::Rel(if name == "refl_closure" { rel.closure() } else { rel }));
    }
    if let Some(x) = k.get("to_strict") {
        let arg = format!("{path}.to_strict.arg");
        return match construct_build(x, &arg)? {
            Built::Order(o) => Ok(Built::Strict(o.to_strict())),
            _ => Err(located(&arg, kind_err("to_strict takes an Order"))),
        };
    }
    if let Some(x) = k.get("to_reflexive") {
        let arg = format!("{path}.to_reflexive.arg");
        return match construct_build(x, &arg)? {
            Built::Strict(s) => Ok(Built::Order(s.to_reflexive())),
            _ => Err(located(&arg, kind_err("to_reflexive takes a StrictOrder"))),
        };
    }
    Err(located(path, kind_err("unknown constructor")))
}

/// A sealed slot value.
#[allow(dead_code)]
pub enum Sealed {
    /// reflexive slot
    Order(crate::Order),
    /// strict slot
    Strict(crate::StrictOrder),
}

fn bit_matrix(m: &J) -> Result<crate::Rel, SlotErr> {
    let J::Arr(rows) = m else {
        return Err(SlotErr::Format("relation matrix must be a 2D array of 0/1 integers".into()));
    };
    let mut mat = Vec::with_capacity(rows.len());
    for r in rows {
        let J::Arr(cells) = r else {
            return Err(SlotErr::Format("relation matrix row must be an array of 0/1 integers".into()));
        };
        let mut row = Vec::with_capacity(cells.len());
        for x in cells {
            match x.int() {
                Some(0) => row.push(false),
                Some(1) => row.push(true),
                _ => return Err(SlotErr::Format(format!("relation matrix cell must be 0 or 1, got {x:?}"))),
            }
        }
        mat.push(row);
    }
    Ok(crate::Rel::from_matrix(&mat)?)
}

/// Fill a v0.2 slot (`slot` = its A1 path, e.g. `order.R`) from its literal bit
/// matrix or its construct (exactly one, already format-checked): kinds
/// innermost first, then the slot, then build; a Rel (literal or rule) is
/// sealed by the slot's certificate (POCert/SPOCert). The construct's layers
/// are rooted at [`construct_root`]; a kind failure of the outermost result
/// names the slot. Certificate failures carry no path (A4.6).
#[allow(dead_code)]
pub fn fill_slot(lit: Option<&J>, k: Option<&J>, strict: bool, slot: &str) -> Result<Sealed, SlotErr> {
    precheck_slot(lit, k, strict, slot)?;
    let rel = match (lit, k) {
        (Some(m), _) => bit_matrix(m)?,
        (None, Some(k)) => match construct_build(k, &construct_root(slot))? {
            Built::Rel(r) => r,
            Built::Order(o) => return Ok(Sealed::Order(o)),
            Built::Strict(s) => return Ok(Sealed::Strict(s)),
        },
        (None, None) => return Err(SlotErr::Format(format!("'{slot}' or construct is required"))),
    };
    Ok(if strict {
        Sealed::Strict(crate::StrictOrder::strict_order(rel)?)
    } else {
        Sealed::Order(crate::Order::order(rel)?)
    })
}

/// Kind check of one slot only (no building), so a claim can check the kinds of
/// all its slots before any certificate runs.
#[allow(dead_code)]
pub fn precheck_slot(lit: Option<&J>, k: Option<&J>, strict: bool, slot: &str) -> Result<(), SlotErr> {
    if let (None, Some(k)) = (lit, k) {
        slot_kind(k, &construct_root(slot), slot, strict).map_err(|e| match e {
            ConstructErr::Kind(e) => SlotErr::Kernel(e),
            ConstructErr::Rule => SlotErr::Unsupported("construct.rule outside the registry".into()),
        })?;
    }
    Ok(())
}

/// Errors from [`fill_slot`].
#[allow(dead_code)]
#[derive(Debug)]
pub enum SlotErr {
    /// a kernel error (KindMismatch, CertificateInvalid, ...)
    Kernel(crate::KernelError),
    /// not implemented
    Unsupported(String),
    /// malformed
    Format(String),
}

impl From<crate::KernelError> for SlotErr {
    fn from(e: crate::KernelError) -> Self {
        SlotErr::Kernel(e)
    }
}

/// A1 grammar (ADDENDUM A1): `<path> ": " <free text>`, `<path>` = one or more
/// `.`-separated segments `[A-Za-z][A-Za-z0-9_]*`. Returns the segments and the
/// (non-semantic) text, or None if `d` is not in the grammar.
#[allow(dead_code)]
pub fn a1_parse(d: &str) -> Option<(Vec<&str>, &str)> {
    let (path, text) = d.split_once(": ")?;
    let seg_ok = |s: &&str| {
        let mut cs = s.chars();
        cs.next().is_some_and(|c| c.is_ascii_alphabetic()) && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
    };
    let segs: Vec<&str> = path.split('.').collect();
    segs.iter().all(seg_ok).then_some((segs, text))
}

/// Is this path in the schema's `constructor_layer` (KindMismatch) grammar,
/// segment-wise? `order.R | order.strict_form | conv_pair.(P|S) |
/// (strict_form.)?construct(.(P|S))?(.(to_strict|to_reflexive).arg)+`.
#[allow(dead_code)]
pub fn is_layer_path(segs: &[&str]) -> bool {
    let layers = |mut r: &[&str]| {
        if r.is_empty() {
            return false;
        }
        while let [ctor, "arg", rest @ ..] = r {
            if !matches!(*ctor, "to_strict" | "to_reflexive") {
                return false;
            }
            r = rest;
        }
        r.is_empty()
    };
    match segs {
        ["order", "R" | "strict_form"] | ["conv_pair", "P" | "S"] => true,
        ["strict_form", "construct", rest @ ..] => layers(rest),
        ["construct", "P" | "S", rest @ ..] if layers(rest) => true,
        ["construct", rest @ ..] => layers(rest),
        _ => false,
    }
}

/// The A1 path a kernel error carries (GRANUM_SPEC=0.2): only a KindMismatch whose
/// detail parses in the A1 grammar with a `constructor_layer` path (A4.6).
#[allow(dead_code)]
pub fn error_path(e: &crate::KernelError) -> Option<Vec<String>> {
    if !spec_v02_shapes() || e.code != crate::ErrorCode::KindMismatch {
        return None;
    }
    let (segs, _) = a1_parse(&e.detail)?;
    is_layer_path(&segs).then(|| segs.iter().map(|s| (*s).to_string()).collect())
}

/// Compare a reject's `expect_detail` with a kernel error (both runners).
/// GRANUM_SPEC=0.2: an `expect_detail` in the A1 grammar is compared with the
/// KindMismatch's path, exactly and segment-wise, as written (no re-rooting;
/// the text is never compared). Otherwise, and for every other code
/// (CertificateInvalid, EstimateAsExact, …) and in legacy modes, the bare
/// spec 4.2 detail tag is compared (`perm`, `trans`, `undetermined`, …).
#[allow(dead_code)]
pub fn detail_matches(want: &str, e: &crate::KernelError) -> Result<(), String> {
    if spec_v02_shapes() && e.code == crate::ErrorCode::KindMismatch {
        if let Some((segs, _)) = a1_parse(want) {
            return match error_path(e) {
                Some(got) if got.iter().map(String::as_str).eq(segs.iter().copied()) => Ok(()),
                Some(got) => Err(format!("crate detail path [{}]; suite expects [{}]", got.join("."), segs.join("."))),
                None => Err(format!("crate KindMismatch carries no A1 path ({e}); suite expects [{}]", segs.join("."))),
            };
        }
    }
    match e.code.detail_tag() {
        Some(got) if got == want => Ok(()),
        Some(got) => Err(format!("crate detail [{got}]; suite expects [{want}] ({e})")),
        None => Err(format!("crate error {} carries no detail tag; suite expects [{want}] ({e})", e.code)),
    }
}
