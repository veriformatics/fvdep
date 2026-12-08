"""Example binding (docs/contracts/U9-clib.md G2): fvdep's base64 C libraries through ctypes.

One library = one module: ``libfvdep_<m>.so`` exports ``fvdep_{init,call,free}_<m>`` (S3, S7).
``Module(path)`` loads it + runs the module's initializer (once per process: a later init returns OK
at once); ``call(data)`` returns the result's bytes (a copy) or None for a rejection. The C buffer is
freed once, also when the copy raises. Needs CPython >= 3.14 (``ctypes.memoryview_at``: a length
beyond a C int).
"""

from __future__ import annotations

import ctypes
import os
import re

OK = 0
REJECTED = 1


class FvdepError(Exception):
    """A status other than OK + REJECTED (ERR_INIT 2, ERR_ARG 3, ERR_NOMEM 4, ERR_FORKED 5)."""

    def __init__(self, stem: str, status: int) -> None:
        super().__init__(f"fvdep_{stem}: status {status}")
        self.status = status


class Module:
    def __init__(self, path: str) -> None:
        m = re.fullmatch(r"libfvdep_([a-z0-9_]+)\.so", os.path.basename(path))
        if m is None:
            raise ValueError(f"not an fvdep C library: {path}")
        self.stem = m.group(1)
        lib = ctypes.CDLL(path)
        init = getattr(lib, f"fvdep_init_{self.stem}")
        init.argtypes = []
        init.restype = ctypes.c_int
        self._call = getattr(lib, f"fvdep_call_{self.stem}")
        self._call.argtypes = [ctypes.c_char_p, ctypes.c_size_t,
                               ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(ctypes.c_size_t)]
        self._call.restype = ctypes.c_int
        self._free = getattr(lib, f"fvdep_free_{self.stem}")
        self._free.argtypes = [ctypes.c_void_p]
        self._free.restype = None
        status = init()
        if status != OK:
            raise FvdepError(self.stem, status)

    def call(self, data: bytes | bytearray | memoryview) -> bytes | None:
        # bytes pass their own buffer; any other buffer (a slice at an offset included) is copied
        raw = data if type(data) is bytes else bytes(data)
        out = ctypes.c_void_p()
        n = ctypes.c_size_t()
        status = self._call(raw, len(raw), ctypes.byref(out), ctypes.byref(n))
        if status == REJECTED:
            return None
        if status != OK:
            raise FvdepError(self.stem, status)
        try:
            # some [] = a buffer + 0: freed like any other
            return ctypes.memoryview_at(out, n.value, readonly=True).tobytes() if n.value else b""
        finally:
            self._free(out)
