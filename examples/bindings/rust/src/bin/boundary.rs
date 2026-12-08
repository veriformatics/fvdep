//! Boundary tests (docs/contracts/U9-clib.md G2) of the Rust binding: argv = <cases.jsonl>; modes +
//! output as examples/bindings/python/boundary.py's (threads = 4 OS threads).

#[path = "../json.rs"]
mod json;

use fvdep_base64::{Op, call};
use json::Value;
use std::ffi::{c_int, c_long};
use std::process::ExitCode;
use std::sync::Mutex;

unsafe extern "C" {
    fn sysconf(name: c_int) -> c_long;
}
const SC_PAGESIZE: c_int = 30;

struct Case {
    op: Op,
    name: String,
    input: Vec<u8>,
    want: Option<Vec<u8>>,
}

fn read(path: &str) -> Result<Vec<Case>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    text.lines()
        .map(|line| {
            let v = json::parse(line).map_err(|e| format!("{path}: {e}"))?;
            let s = |k: &str| match v.get(k) {
                Some(Value::Str(s)) => Ok(s.clone()),
                _ => Err(format!("{path}: no {k}")),
            };
            let op = Op::from_stem(&s("stem")?).ok_or("unknown stem")?;
            let input = json::unhex(&s("in")?).ok_or("bad hex")?;
            let want = match v.get("out") {
                Some(Value::Null) => None,
                _ => Some(json::unhex(&s("out")?).ok_or("bad hex")?),
            };
            Ok(Case { op, name: s("name")?, input, want })
        })
        .collect()
}

fn check(c: &Case, input: &[u8]) -> Option<String> {
    match call(c.op, input) {
        Ok(got) if got == c.want => None,
        Ok(None) => Some(format!("{}.{}: got rejected", c.op.stem(), c.name)),
        Ok(Some(got)) => Some(format!("{}.{}: got {}", c.op.stem(), c.name, json::hex(&got[..got.len().min(24)]))),
        Err(e) => Some(format!("{}.{}: {e}", c.op.stem(), c.name)),
    }
}

fn rss() -> usize {
    let statm = std::fs::read_to_string("/proc/self/statm").unwrap_or_default();
    let pages: usize = statm.split_whitespace().nth(1).and_then(|p| p.parse().ok()).unwrap_or(0);
    pages * unsafe { sysconf(SC_PAGESIZE) } as usize
}

fn main() -> ExitCode {
    let Some(path) = std::env::args().nth(1) else {
        eprintln!("usage: boundary <cases.jsonl>");
        return ExitCode::FAILURE;
    };
    let cases = match read(&path) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("boundary: {e}");
            return ExitCode::FAILURE;
        }
    };
    let mut failed = 0;
    let mut report = |mode: &str, bad: Vec<String>, count: usize| {
        for b in bad.iter().take(10) {
            println!("FAIL {mode} {b}");
        }
        failed += bad.len();
        if bad.is_empty() {
            println!("PASS {mode} {count}");
        }
    };

    report("plain", cases.iter().filter_map(|c| check(c, &c.input)).collect(), cases.len());

    let small: Vec<&Case> = cases.iter().filter(|c| c.input.len() <= 65536).collect();
    let bad = small
        .iter()
        .filter_map(|c| {
            let mut buf = vec![0xa5u8; 3];
            buf.extend_from_slice(&c.input);
            buf.extend_from_slice(&[0x5a; 5]);
            check(c, &buf[3..3 + c.input.len()])
        })
        .collect();
    report("offset", bad, small.len());

    let tiny: Vec<&Case> = cases.iter().filter(|c| c.input.len() <= 4096).collect();
    let bad = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                for _ in 0..3 {
                    for c in &tiny {
                        if let Some(b) = check(c, &c.input) {
                            bad.lock().unwrap().push(b);
                        }
                    }
                }
            });
        }
    });
    report("threads", bad.into_inner().unwrap(), 4 * 3 * tiny.len());

    let data: Vec<u8> = (0..256 * 1024).map(|i| i as u8).collect();
    let round = || -> Option<Vec<u8>> {
        let text = call(Op::Encode, &data).ok()??;
        call(Op::Decode, &text).ok()?
    };
    for _ in 0..30 {
        round();
    }
    let before = rss();
    let mut bad = Vec::new();
    for i in 0..300 {
        if round().as_deref() != Some(&data[..]) {
            bad.push(format!("round trip {i}"));
            break;
        }
    }
    let grown = rss().saturating_sub(before);
    if grown >= 64 << 20 {
        bad.push(format!("resident set grew {} MiB over 300 round trips", grown >> 20));
    }
    report("own", bad, 300);
    if failed == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
