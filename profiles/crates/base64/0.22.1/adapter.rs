//! Protocol-v1 adapter (docs/interface.md §8) for crates:base64@0.22.1 (contract
//! docs/contracts/U10-profiles.md L1 + H1): the pinned crate's `STANDARD` + `URL_SAFE` engines (tools/trees.lock
//! tree `base64-crate`), compiled by the pinned rustc into an rlib + this program (tests/profile-check: the
//! rustc release + host target embedded at build time as FVDEP_RUSTC_VERSION + FVDEP_RUSTC_TARGET). Refuses another
//! runtime before any reply.
//! Usage: fvdep-profile-crates-base64 --runtime rustc <version>
use base64::engine::general_purpose::{STANDARD, URL_SAFE};
use base64::Engine as _;
use std::io::{self, Read, Write};

const RUSTC: &str = env!("FVDEP_RUSTC_VERSION");
const TARGET: &str = env!("FVDEP_RUSTC_TARGET");

enum Json {
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
    Other,
}

struct Parser<'a> {
    s: &'a [u8],
    i: usize,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }

    fn eat(&mut self, c: u8) -> bool {
        self.ws();
        if self.s.get(self.i) == Some(&c) {
            self.i += 1;
            true
        } else {
            false
        }
    }

    fn hex4(&mut self) -> Option<u32> {
        let t = std::str::from_utf8(self.s.get(self.i..self.i + 4)?).ok()?;
        self.i += 4;
        u32::from_str_radix(t, 16).ok()
    }

    fn string(&mut self) -> Option<String> {
        let mut out = String::new();
        loop {
            let c = *self.s.get(self.i)?;
            self.i += 1;
            match c {
                b'"' => return Some(out),
                b'\\' => {
                    let e = *self.s.get(self.i)?;
                    self.i += 1;
                    match e {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hi = self.hex4()?;
                            let cp = if (0xd800..0xdc00).contains(&hi) {
                                if self.s.get(self.i..self.i + 2) != Some(b"\\u") {
                                    return None;
                                }
                                self.i += 2;
                                let lo = self.hex4()?;
                                if !(0xdc00..0xe000).contains(&lo) {
                                    return None;
                                }
                                0x10000 + ((hi - 0xd800) << 10) + (lo - 0xdc00)
                            } else {
                                hi
                            };
                            out.push(char::from_u32(cp)?);
                        }
                        _ => return None,
                    }
                }
                0..=0x1f => return None,
                _ => {
                    let start = self.i - 1;
                    let len = match c {
                        0x00..=0x7f => 1,
                        0xc0..=0xdf => 2,
                        0xe0..=0xef => 3,
                        _ => 4,
                    };
                    let chunk = std::str::from_utf8(self.s.get(start..start + len)?).ok()?;
                    out.push_str(chunk);
                    self.i = start + len;
                }
            }
        }
    }

    fn value(&mut self, depth: usize) -> Option<Json> {
        if depth > 32 {
            return None;
        }
        self.ws();
        match *self.s.get(self.i)? {
            b'"' => {
                self.i += 1;
                Some(Json::Str(self.string()?))
            }
            b'[' => {
                self.i += 1;
                let mut items = Vec::new();
                if self.eat(b']') {
                    return Some(Json::Arr(items));
                }
                loop {
                    items.push(self.value(depth + 1)?);
                    if self.eat(b']') {
                        return Some(Json::Arr(items));
                    }
                    if !self.eat(b',') {
                        return None;
                    }
                }
            }
            b'{' => {
                self.i += 1;
                let mut members = Vec::new();
                if self.eat(b'}') {
                    return Some(Json::Obj(members));
                }
                loop {
                    if !self.eat(b'"') {
                        return None;
                    }
                    let key = self.string()?;
                    if !self.eat(b':') {
                        return None;
                    }
                    members.push((key, self.value(depth + 1)?));
                    if self.eat(b'}') {
                        return Some(Json::Obj(members));
                    }
                    if !self.eat(b',') {
                        return None;
                    }
                }
            }
            _ => {
                // Numbers + literals: read over, never an argument of this profile's operations.
                while self.i < self.s.len() && !matches!(self.s[self.i], b',' | b']' | b'}') {
                    self.i += 1;
                }
                Some(Json::Other)
            }
        }
    }
}

fn parse(line: &[u8]) -> Option<Json> {
    let mut p = Parser { s: line, i: 0 };
    let v = p.value(0)?;
    p.ws();
    if p.i == line.len() {
        Some(v)
    } else {
        None
    }
}

fn quote(s: &str) -> String {
    let mut out = String::from("\"");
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

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{:02x}", b)).collect()
}

fn bytes_of(v: &Json) -> Option<Vec<u8>> {
    let Json::Str(s) = v else { return None };
    let b = s.as_bytes();
    if b.len() % 2 != 0 || !b.iter().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')) {
        return None;
    }
    (0..b.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()).collect()
}

fn answer(line: &[u8]) -> String {
    let Some(Json::Obj(members)) = parse(line) else {
        return String::from("{\"invalid\":\"not a request\"}");
    };
    let (mut op, mut args) = (None, None);
    for (k, v) in &members {
        match (k.as_str(), v) {
            ("op", Json::Str(s)) if op.is_none() => op = Some(s.as_str()),
            ("args", Json::Arr(a)) if args.is_none() => args = Some(a),
            _ => return String::from("{\"invalid\":\"not a request\"}"),
        }
    }
    let (Some(op), Some(args)) = (op, args) else {
        return String::from("{\"invalid\":\"not a request\"}");
    };
    let data = match args.as_slice() {
        [one] => match bytes_of(one) {
            Some(d) => d,
            None => return String::from("{\"invalid\":\"bytes expected\"}"),
        },
        _ => return String::from("{\"invalid\":\"one argument expected\"}"),
    };
    let decoded = |r: Result<Vec<u8>, base64::DecodeError>| match r {
        Ok(b) => format!("{{\"ok\":{}}}", quote(&hex(&b))),
        Err(e) => format!("{{\"err\":{}}}", quote(&e.to_string())),
    };
    match op {
        "STANDARD.encode" => format!("{{\"ok\":{}}}", quote(&STANDARD.encode(&data))),
        "STANDARD.decode" => decoded(STANDARD.decode(&data)),
        "URL_SAFE.encode" => format!("{{\"ok\":{}}}", quote(&URL_SAFE.encode(&data))),
        "URL_SAFE.decode" => decoded(URL_SAFE.decode(&data)),
        _ => format!("{{\"invalid\":{}}}", quote(&format!("unknown op {}", op))),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() != 3 || args[0] != "--runtime" || args[1] != "rustc" {
        eprintln!("usage: fvdep-profile-crates-base64 --runtime rustc <version>");
        std::process::exit(2);
    }
    if args[2] != RUSTC || TARGET != "x86_64-unknown-linux-gnu" {
        eprintln!("runtime: rustc {} {} is not the profile's rustc {} x86_64-unknown-linux-gnu", RUSTC, TARGET, args[2]);
        std::process::exit(3);
    }
    let mut input = Vec::new();
    if io::stdin().read_to_end(&mut input).is_err() {
        std::process::exit(2);
    }
    let mut lines: Vec<&[u8]> = input.split(|&c| c == b'\n').collect();
    if lines.last() == Some(&&b""[..]) {
        lines.pop();
    }
    let mut out = String::new();
    for line in lines {
        out.push_str(&answer(line));
        out.push('\n');
    }
    let mut stdout = io::stdout().lock();
    if stdout.write_all(out.as_bytes()).and_then(|_| stdout.flush()).is_err() {
        std::process::exit(2);
    }
}
