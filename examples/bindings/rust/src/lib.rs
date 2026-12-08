//! Example binding (docs/contracts/U9-clib.md G2): fvdep's base64 C libraries, linked at build time
//! (`build.rs`). Every module's initializer runs once per process, one after another, before the
//! first call (`init`); `call` copies the C buffer into a `Vec` + frees it through a guard (once,
//! also on a panic).

use std::ffi::c_int;
use std::sync::OnceLock;

pub const OK: c_int = 0;
pub const REJECTED: c_int = 1;

/// A status other than OK + REJECTED (S3: ERR_INIT 2, ERR_ARG 3, ERR_NOMEM 4, ERR_FORKED 5).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Error {
    pub status: c_int,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "fvdep status {}", self.status)
    }
}

impl std::error::Error for Error {}

type InitFn = unsafe extern "C" fn() -> c_int;
type CallFn = unsafe extern "C" fn(*const u8, usize, *mut *mut u8, *mut usize) -> c_int;
type FreeFn = unsafe extern "C" fn(*mut u8);

unsafe extern "C" {
    fn fvdep_init_base64_encode() -> c_int;
    fn fvdep_call_base64_encode(input: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> c_int;
    fn fvdep_free_base64_encode(p: *mut u8);
    fn fvdep_init_base64_decode() -> c_int;
    fn fvdep_call_base64_decode(input: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> c_int;
    fn fvdep_free_base64_decode(p: *mut u8);
    fn fvdep_init_base64_encode_url() -> c_int;
    fn fvdep_call_base64_encode_url(input: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> c_int;
    fn fvdep_free_base64_encode_url(p: *mut u8);
    fn fvdep_init_base64_decode_url() -> c_int;
    fn fvdep_call_base64_decode_url(input: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> c_int;
    fn fvdep_free_base64_decode_url(p: *mut u8);
}

/// One library = one operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Op {
    Encode,
    Decode,
    EncodeUrl,
    DecodeUrl,
}

impl Op {
    pub const ALL: [Op; 4] = [Op::Encode, Op::Decode, Op::EncodeUrl, Op::DecodeUrl];

    /// The library's module: `libfvdep_<stem>.so`.
    pub fn stem(self) -> &'static str {
        match self {
            Op::Encode => "base64_encode",
            Op::Decode => "base64_decode",
            Op::EncodeUrl => "base64_encode_url",
            Op::DecodeUrl => "base64_decode_url",
        }
    }

    pub fn from_stem(stem: &str) -> Option<Op> {
        Op::ALL.into_iter().find(|op| op.stem() == stem)
    }

    /// A decoder's result is optional (a rejection); an encoder's is not.
    pub fn decoder(self) -> bool {
        matches!(self, Op::Decode | Op::DecodeUrl)
    }

    fn fns(self) -> (InitFn, CallFn, FreeFn) {
        match self {
            Op::Encode => (fvdep_init_base64_encode, fvdep_call_base64_encode, fvdep_free_base64_encode),
            Op::Decode => (fvdep_init_base64_decode, fvdep_call_base64_decode, fvdep_free_base64_decode),
            Op::EncodeUrl => (fvdep_init_base64_encode_url, fvdep_call_base64_encode_url, fvdep_free_base64_encode_url),
            Op::DecodeUrl => (fvdep_init_base64_decode_url, fvdep_call_base64_decode_url, fvdep_free_base64_decode_url),
        }
    }
}

/// Every module's initializer, once per process, one after another; a failure = every call's error.
pub fn init() -> Result<(), Error> {
    static INIT: OnceLock<Result<(), Error>> = OnceLock::new();
    *INIT.get_or_init(|| {
        for op in Op::ALL {
            let status = unsafe { (op.fns().0)() };
            if status != OK {
                return Err(Error { status });
            }
        }
        Ok(())
    })
}

/// A buffer a module's call returned, freed by that module once.
struct Owned {
    ptr: *mut u8,
    free: FreeFn,
}

impl Drop for Owned {
    fn drop(&mut self) {
        unsafe { (self.free)(self.ptr) }
    }
}

/// The operation's result bytes, `None` for a rejection.
pub fn call(op: Op, input: &[u8]) -> Result<Option<Vec<u8>>, Error> {
    init()?;
    let (_, call, free) = op.fns();
    let mut out: *mut u8 = std::ptr::null_mut();
    let mut len: usize = 0;
    let status = unsafe { call(input.as_ptr(), input.len(), &mut out, &mut len) };
    match status {
        OK => {
            // some [] = a buffer + 0: the guard frees it too
            let owned = Owned { ptr: out, free };
            let bytes = if len == 0 { Vec::new() } else { unsafe { std::slice::from_raw_parts(owned.ptr, len) }.to_vec() };
            Ok(Some(bytes))
        }
        REJECTED => Ok(None),
        status => Err(Error { status }),
    }
}
