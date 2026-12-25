//! Protocol-v1 adapter (docs/interface.md §8) for crates:semver@1.0.28 (contract
//! docs/contracts/U10-profiles.md H1): the pinned crate's `Version` (tools/trees.lock tree `semver-crate`),
//! compiled by the pinned rustc into an rlib + this program (tests/profile-check: the rustc release + host
//! target embedded at build time as FVDEP_RUSTC_VERSION + FVDEP_RUSTC_TARGET). Refuses another runtime
//! before any reply.
//! Usage: fvdep-profile-crates-semver --runtime rustc <version>
use semver::{BuildMetadata, Prerelease, Version};
use std::cmp::Ordering;
use std::io::{self, Read, Write};

const RUSTC: &str = env!("FVDEP_RUSTC_VERSION");
const TARGET: &str = env!("FVDEP_RUSTC_TARGET");

enum Json {
    Int(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

struct Parser<'a> {
    s: &'a str,
    i: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.s.as_bytes().get(self.i).copied()
    }

    fn skip(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.i += 1;
        }
    }

    fn eat(&mut self, c: u8) -> bool {
        self.skip();
        let hit = self.peek() == Some(c);
        self.i += usize::from(hit);
        hit
    }

    fn hex4(&mut self) -> Option<u32> {
        let t = self.s.get(self.i..self.i + 4)?;
        self.i += 4;
        u32::from_str_radix(t, 16).ok()
    }

    fn string(&mut self) -> Option<String> {
        let mut out = String::new();
        loop {
            let c = self.s.get(self.i..)?.chars().next()?;
            self.i += c.len_utf8();
            match c {
                '"' => return Some(out),
                '\u{0}'..='\u{1f}' => return None,
                '\\' => {
                    let e = self.peek()?;
                    self.i += 1;
                    out.push(match e {
                        b'"' | b'\\' | b'/' => e as char,
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let hi = self.hex4()?;
                            if (0xd800..0xdc00).contains(&hi) && self.s.get(self.i..self.i + 2) == Some("\\u") {
                                self.i += 2;
                                let lo = self.hex4()?.checked_sub(0xdc00).filter(|lo| *lo < 0x400)?;
                                char::from_u32(0x10000 + ((hi - 0xd800) << 10) + lo)?
                            } else {
                                char::from_u32(hi)?
                            }
                        }
                        _ => return None,
                    });
                }
                c => out.push(c),
            }
        }
    }

    fn value(&mut self, depth: usize) -> Option<Json> {
        if depth > 32 {
            return None;
        }
        if self.eat(b'"') {
            return Some(Json::Str(self.string()?));
        }
        if self.eat(b'[') {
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
        if self.eat(b'{') {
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
        let start = self.i;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.i += 1;
        }
        if start == self.i {
            return None;
        }
        Some(Json::Int(self.s[start..self.i].to_string()))
    }
}

fn parse(line: &[u8]) -> Option<Json> {
    let mut p = Parser { s: std::str::from_utf8(line).ok()?, i: 0 };
    let v = p.value(0)?;
    p.skip();
    (p.i == line.len()).then_some(v)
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

/// A natural number's canonical digits: a JSON integer within 2^53 - 1, else a decimal string.
fn small(digits: &str) -> bool {
    digits.parse::<u64>().is_ok_and(|n| n < 1 << 53)
}

fn nat_out(digits: &str) -> String {
    if small(digits) { digits.to_string() } else { quote(digits) }
}

fn nat_in(v: &Json) -> Option<&str> {
    let (s, int) = match v {
        Json::Int(s) => (s, true),
        Json::Str(s) => (s, false),
        _ => return None,
    };
    let canonical = !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()) && (s == "0" || !s.starts_with('0'));
    (canonical && small(s) == int).then_some(s)
}

fn members<const N: usize>(v: &Json, names: [&str; N]) -> Option<[usize; N]> {
    let Json::Obj(ms) = v else { return None };
    let mut out = [0; N];
    for (slot, name) in out.iter_mut().zip(names) {
        *slot = ms.iter().position(|(k, _)| k == name)?;
    }
    (ms.len() == N).then_some(out)
}

/// One identifier's text: nonempty, no dot (the joined text must hold the same identifiers).
fn label(v: &Json) -> Option<&str> {
    let Json::Str(s) = v else { return None };
    (!s.is_empty() && !s.contains('.')).then_some(s)
}

fn version_in(v: &Json) -> Option<Version> {
    let [build, major, minor, patch, pre] = members(v, ["build", "major", "minor", "patch", "pre"])?;
    let Json::Obj(ms) = v else { return None };
    let (Json::Arr(build), Json::Arr(pre)) = (&ms[build].1, &ms[pre].1) else { return None };
    let build: Option<Vec<&str>> = build.iter().map(label).collect();
    let pre: Option<Vec<&str>> = pre
        .iter()
        .map(|i| match i {
            Json::Obj(one) => match one.as_slice() {
                [(k, n)] if k == "num" => nat_in(n),
                [(k, s)] if k == "alnum" => label(s).filter(|s| s.bytes().any(|c| !c.is_ascii_digit())),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let core = |i: usize| nat_in(&ms[i].1)?.parse::<u64>().ok();
    Some(Version {
        major: core(major)?,
        minor: core(minor)?,
        patch: core(patch)?,
        pre: Prerelease::new(&pre?.join(".")).ok()?,
        build: BuildMetadata::new(&build?.join(".")).ok()?,
    })
}

fn version_out(v: &Version) -> String {
    let list = |text: &str, one: &dyn Fn(&str) -> String| {
        if text.is_empty() { String::new() } else { text.split('.').map(one).collect::<Vec<_>>().join(",") }
    };
    let pre = list(v.pre.as_str(), &|s| {
        if s.bytes().all(|c| c.is_ascii_digit()) {
            format!("{{\"num\":{}}}", nat_out(s))
        } else {
            format!("{{\"alnum\":{}}}", quote(s))
        }
    });
    let core = |n: u64| nat_out(&n.to_string());
    format!(
        "{{\"build\":[{}],\"major\":{},\"minor\":{},\"patch\":{},\"pre\":[{}]}}",
        list(v.build.as_str(), &quote),
        core(v.major),
        core(v.minor),
        core(v.patch),
        pre
    )
}

fn invalid(why: &str) -> String {
    format!("{{\"invalid\":{}}}", quote(why))
}

fn answer(line: &[u8]) -> String {
    let Some(req) = parse(line) else { return invalid("not JSON") };
    let Some([op, args]) = members(&req, ["op", "args"]) else { return invalid("not a request") };
    let Json::Obj(ms) = &req else { return invalid("not a request") };
    let (Json::Str(op), Json::Arr(args)) = (&ms[op].1, &ms[args].1) else { return invalid("not a request") };
    let order = |f: fn(&Version, &Version) -> Ordering| {
        let [a, b] = args.as_slice() else { return invalid("two versions expected") };
        let (Some(a), Some(b)) = (version_in(a), version_in(b)) else { return invalid("two versions expected") };
        let name = match f(&a, &b) {
            Ordering::Less => "lt",
            Ordering::Equal => "eq",
            Ordering::Greater => "gt",
        };
        format!("{{\"ok\":\"{name}\"}}")
    };
    match op.as_str() {
        "Version.parse" => match args.as_slice() {
            [Json::Str(text)] => match Version::parse(text) {
                Ok(v) => format!("{{\"ok\":{}}}", version_out(&v)),
                Err(e) => format!("{{\"err\":{}}}", quote(&e.to_string())),
            },
            _ => invalid("one text expected"),
        },
        "Version.cmp_precedence" => order(Version::cmp_precedence),
        "Version.cmp" => order(Ord::cmp),
        _ => invalid(&format!("unknown op {op}")),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() != 3 || args[0] != "--runtime" || args[1] != "rustc" {
        eprintln!("usage: fvdep-profile-crates-semver --runtime rustc <version>");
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
