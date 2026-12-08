//! Link search for fvdep's base64 C libraries (docs/contracts/U9-clib.md G2). `FVDEP_LIB_DIRS` = the
//! directories holding `libfvdep_base64_{encode,decode,encode_url,decode_url}.so` (`:`-separated);
//! `FVDEP_RUNTIME_DIR` = the directory of the Lean runtime they need (`libleanshared.so`), searched at
//! link time alone. The binaries' RUNPATH = `$ORIGIN/lib` (a project staging the libraries + the
//! runtime beside them); elsewhere the loader path finds them.

fn main() {
    println!("cargo::rerun-if-env-changed=FVDEP_LIB_DIRS");
    println!("cargo::rerun-if-env-changed=FVDEP_RUNTIME_DIR");
    let dirs = std::env::var("FVDEP_LIB_DIRS")
        .expect("FVDEP_LIB_DIRS: the directories of the fvdep base64 C libraries");
    for dir in dirs.split(':').filter(|d| !d.is_empty()) {
        println!("cargo::rustc-link-search=native={dir}");
    }
    for op in ["encode", "decode", "encode_url", "decode_url"] {
        println!("cargo::rustc-link-lib=dylib=fvdep_base64_{op}");
    }
    if let Ok(runtime) = std::env::var("FVDEP_RUNTIME_DIR") {
        println!("cargo::rustc-link-arg=-Wl,-rpath-link,{runtime}");
    }
    println!("cargo::rustc-link-arg=-Wl,-rpath,$ORIGIN/lib");
}
