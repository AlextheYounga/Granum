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
pub(super) const MAX_PARSE_DEPTH: usize = 128;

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
