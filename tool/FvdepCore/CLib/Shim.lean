/-! The shim's sources (contract `docs/contracts/U9-clib.md` S; residue `c-shim`), embedded in
fvdep: `c/clib/` byte for byte (`lake test` holds each text = its file), staged at
`/fvdep/src/shim/` for the C step. -/

namespace FvdepCore.CLib.Shim

def sources : List (String × String) :=
  [("fvdep_glibc.h", include_str ".." / ".." / ".." / "c" / "clib" / "fvdep_glibc.h"),
    ("fvdep_shim.c", include_str ".." / ".." / ".." / "c" / "clib" / "fvdep_shim.c"),
    ("fvdep_shim.h", include_str ".." / ".." / ".." / "c" / "clib" / "fvdep_shim.h"),
    ("fvdep_stub.c", include_str ".." / ".." / ".." / "c" / "clib" / "fvdep_stub.c")]

end FvdepCore.CLib.Shim
