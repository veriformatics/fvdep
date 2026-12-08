//! Adapter protocol v1 (docs/interface.md §8) over one fvdep base64 C library: argv[1] = its path,
//! one of the libraries this binary links (checked against the process's mappings, so the file the
//! receipt names is the code that runs). Its module picks the one operation it serves; any other op =
//! an unknown op (invalid), so a differential run compares every request it sends.
//! Run: ./adapter lib/libfvdep_base64_<op>.so

#[path = "../json.rs"]
mod json;

use fvdep_base64::{Op, call};
use json::Value;
use std::io::{BufRead, Write};
use std::path::Path;
use std::process::ExitCode;

fn protocol_op(op: Op) -> &'static str {
    match op {
        Op::Encode => "encode",
        Op::Decode => "decode",
        Op::EncodeUrl => "encodeUrl",
        Op::DecodeUrl => "decodeUrl",
    }
}

/// The library at `path` is mapped into this process.
fn mapped(path: &str) -> Result<bool, String> {
    let want = std::fs::canonicalize(path).map_err(|e| format!("{path}: {e}"))?;
    let maps = std::fs::read_to_string("/proc/self/maps").map_err(|e| e.to_string())?;
    Ok(maps.lines().filter_map(|l| l.split_whitespace().nth(5)).any(|p| Path::new(p) == want))
}

/// The reply line for one request line; `Err` = a fault of this adapter (it stops).
fn reply(op: Op, line: &[u8]) -> Result<String, String> {
    let invalid = |why: &str| Ok(format!("{{\"invalid\":{}}}", json::quote(why)));
    let Ok(text) = std::str::from_utf8(line) else { return invalid("not UTF-8") };
    let Ok(req) = json::parse(text) else { return invalid("not JSON") };
    let (Some(Value::Str(name)), Some(Value::Arr(args)), Value::Obj(members)) = (req.get("op"), req.get("args"), &req)
    else {
        return invalid("not a request");
    };
    if members.len() != 2 {
        return invalid("not a request");
    }
    if name != protocol_op(op) {
        return invalid(&format!("unknown op {name}"));
    }
    let [Value::Str(arg)] = args.as_slice() else { return invalid("arity or type") };
    if op.decoder() {
        // text = Unicode scalar values (the reader refuses a lone surrogate) -> UTF-8 bytes
        return Ok(match call(op, arg.as_bytes()).map_err(|e| e.to_string())? {
            None => "{\"err\":\"rejected\"}".to_string(),
            Some(out) => format!("{{\"ok\":\"{}\"}}", json::hex(&out)),
        });
    }
    let Some(bytes) = json::unhex(arg) else { return invalid("bytes are not lowercase hex") };
    let out = call(op, &bytes).map_err(|e| e.to_string())?.ok_or("the encoder rejected bytes")?;
    let text = String::from_utf8(out).map_err(|_| "the encoder's bytes are not UTF-8")?;
    Ok(format!("{{\"ok\":{}}}", json::quote(&text)))
}

fn run() -> Result<(), String> {
    let path = std::env::args().nth(1).ok_or("usage: adapter <library>")?;
    let name = Path::new(&path).file_name().and_then(|n| n.to_str()).unwrap_or("");
    let op = name
        .strip_prefix("libfvdep_")
        .and_then(|n| n.strip_suffix(".so"))
        .and_then(Op::from_stem)
        .ok_or_else(|| format!("{path}: no base64 library"))?;
    if !mapped(&path)? {
        return Err(format!("{path}: not a library this adapter links"));
    }
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().split(b'\n') {
        let line = line.map_err(|e| e.to_string())?;
        writeln!(out, "{}", reply(op, &line)?).map_err(|e| e.to_string())?;
    }
    out.flush().map_err(|e| e.to_string())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("adapter: {e}");
            ExitCode::FAILURE
        }
    }
}
