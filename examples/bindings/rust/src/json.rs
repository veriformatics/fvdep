//! A strict JSON reader + string writer for the adapter + the boundary program (this crate has no
//! dependencies): RFC 8259 values; a lone surrogate escape = an error (protocol v1's text = Unicode
//! scalar values).

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<Value>),
    Obj(Vec<(String, Value)>),
}

impl Value {
    pub fn get(&self, key: &str) -> Option<&Value> {
        match self {
            Value::Obj(members) => members.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
}

pub fn parse(text: &str) -> Result<Value, &'static str> {
    let b = text.as_bytes();
    let mut i = 0;
    let v = value(b, &mut i, 0)?;
    ws(b, &mut i);
    if i == b.len() { Ok(v) } else { Err("text after the value") }
}

fn ws(b: &[u8], i: &mut usize) {
    while *i < b.len() && matches!(b[*i], b' ' | b'\t' | b'\n' | b'\r') {
        *i += 1;
    }
}

fn value(b: &[u8], i: &mut usize, depth: usize) -> Result<Value, &'static str> {
    if depth > 64 {
        return Err("nested too deep");
    }
    ws(b, i);
    match b.get(*i) {
        Some(b'{') => {
            *i += 1;
            let mut members = Vec::new();
            ws(b, i);
            if b.get(*i) == Some(&b'}') {
                *i += 1;
                return Ok(Value::Obj(members));
            }
            loop {
                ws(b, i);
                if b.get(*i) != Some(&b'"') {
                    return Err("a key must be a string");
                }
                let key = string(b, i)?;
                ws(b, i);
                if b.get(*i) != Some(&b':') {
                    return Err("a key needs a colon");
                }
                *i += 1;
                members.push((key, value(b, i, depth + 1)?));
                ws(b, i);
                match b.get(*i) {
                    Some(b',') => *i += 1,
                    Some(b'}') => {
                        *i += 1;
                        return Ok(Value::Obj(members));
                    }
                    _ => return Err("an object needs a comma or a closing brace"),
                }
            }
        }
        Some(b'[') => {
            *i += 1;
            let mut items = Vec::new();
            ws(b, i);
            if b.get(*i) == Some(&b']') {
                *i += 1;
                return Ok(Value::Arr(items));
            }
            loop {
                items.push(value(b, i, depth + 1)?);
                ws(b, i);
                match b.get(*i) {
                    Some(b',') => *i += 1,
                    Some(b']') => {
                        *i += 1;
                        return Ok(Value::Arr(items));
                    }
                    _ => return Err("an array needs a comma or a closing bracket"),
                }
            }
        }
        Some(b'"') => Ok(Value::Str(string(b, i)?)),
        Some(b't') => literal(b, i, "true", Value::Bool(true)),
        Some(b'f') => literal(b, i, "false", Value::Bool(false)),
        Some(b'n') => literal(b, i, "null", Value::Null),
        Some(c) if *c == b'-' || c.is_ascii_digit() => number(b, i),
        _ => Err("not a value"),
    }
}

fn literal(b: &[u8], i: &mut usize, word: &str, v: Value) -> Result<Value, &'static str> {
    if b[*i..].starts_with(word.as_bytes()) {
        *i += word.len();
        Ok(v)
    } else {
        Err("not a value")
    }
}

fn digits(b: &[u8], i: &mut usize) -> usize {
    let start = *i;
    while *i < b.len() && b[*i].is_ascii_digit() {
        *i += 1;
    }
    *i - start
}

fn number(b: &[u8], i: &mut usize) -> Result<Value, &'static str> {
    let start = *i;
    if b[*i] == b'-' {
        *i += 1;
    }
    match b.get(*i) {
        Some(b'0') => *i += 1,
        Some(c) if c.is_ascii_digit() => {
            digits(b, i);
        }
        _ => return Err("a number needs a digit"),
    }
    if b.get(*i) == Some(&b'.') {
        *i += 1;
        if digits(b, i) == 0 {
            return Err("a fraction needs a digit");
        }
    }
    if matches!(b.get(*i), Some(b'e' | b'E')) {
        *i += 1;
        if matches!(b.get(*i), Some(b'+' | b'-')) {
            *i += 1;
        }
        if digits(b, i) == 0 {
            return Err("an exponent needs a digit");
        }
    }
    Ok(Value::Num(String::from_utf8_lossy(&b[start..*i]).into_owned()))
}

fn hex4(b: &[u8], i: &mut usize) -> Result<u32, &'static str> {
    let h = b.get(*i..*i + 4).ok_or("a \\u escape needs four hex digits")?;
    let mut v = 0;
    for c in h {
        // from_str_radix would take a leading + as well
        v = v * 16 + char::from(*c).to_digit(16).ok_or("a \\u escape needs four hex digits")?;
    }
    *i += 4;
    Ok(v)
}

fn string(b: &[u8], i: &mut usize) -> Result<String, &'static str> {
    *i += 1;
    let mut out = String::new();
    loop {
        let start = *i;
        while *i < b.len() && b[*i] != b'"' && b[*i] != b'\\' && b[*i] >= 0x20 {
            *i += 1;
        }
        // the text is UTF-8 + the run stops at ASCII bytes alone: a whole run of scalar values
        out.push_str(std::str::from_utf8(&b[start..*i]).map_err(|_| "not UTF-8")?);
        match b.get(*i) {
            Some(b'"') => {
                *i += 1;
                return Ok(out);
            }
            Some(b'\\') => {
                *i += 1;
                let c = *b.get(*i).ok_or("an escape needs a character")?;
                *i += 1;
                match c {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{8}'),
                    b'f' => out.push('\u{c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let hi = hex4(b, i)?;
                        let scalar = if (0xd800..0xdc00).contains(&hi) {
                            if b.get(*i..*i + 2) != Some(&b"\\u"[..]) {
                                return Err("a lone surrogate");
                            }
                            *i += 2;
                            let lo = hex4(b, i)?;
                            if !(0xdc00..0xe000).contains(&lo) {
                                return Err("a lone surrogate");
                            }
                            0x10000 + ((hi - 0xd800) << 10) + (lo - 0xdc00)
                        } else if (0xdc00..0xe000).contains(&hi) {
                            return Err("a lone surrogate");
                        } else {
                            hi
                        };
                        out.push(char::from_u32(scalar).ok_or("a lone surrogate")?);
                    }
                    _ => return Err("an unknown escape"),
                }
            }
            _ => return Err("a string needs its closing quote"),
        }
    }
}

/// Lowercase hex, two digits per byte.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Lowercase hex of even length (protocol v1's bytes), else `None`.
pub fn unhex(s: &str) -> Option<Vec<u8>> {
    let b = s.as_bytes();
    if b.len() % 2 != 0 || !b.iter().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')) {
        return None;
    }
    b.chunks(2).map(|p| u8::from_str_radix(std::str::from_utf8(p).ok()?, 16).ok()).collect()
}

/// `s` as a JSON string.
pub fn quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
