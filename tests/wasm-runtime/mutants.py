"""One-line faults of c/wasm that the lanes must find (contract docs/contracts/U21-wasm.md W7). Run by hand
after a change of the runtime or of a lane: mutants.py [<part of a label>…]; exit 1 = one survives."""

import concurrent.futures
import pathlib
import shutil
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import lanes  # noqa: E402  (beside this file: -I leaves its directory out)

HEAD, MEMORY, OBJECT = "c/wasm/head.c", "c/wasm/memory.c", "c/wasm/object.c"
ARRAY, STRING, NUMBER, ENTRY = (f"c/wasm/{name}.c" for name in ("array", "string", "number", "entry"))

MUTANTS = [
    ("head: compared the wrong way round", [(HEAD, "x[i] < y[i] ? -1 : 1", "x[i] < y[i] ? 1 : -1")]),
    ("head: 128-bit words of a compiler library", [(HEAD, "#undef __SIZEOF_INT128__", "#undef FV_NOTHING")]),
    ("memory: a class below the size", [(MEMORY, "(n + 7) / 8)", "n / 8)")]),
    ("memory: a block of no bytes", [(MEMORY, "(unsigned)((n + 7) / 8) : 1;", "(unsigned)((n + 7) / 8) : 0;")]),
    ("memory: a large class too small", [(MEMORY, "(size_t)(5 + quarter)", "(size_t)(4 + quarter)")]),
    ("memory: 3 GiB asked for", [(MEMORY, "  if (n > FV_LARGEST) return 0;\n", "")]),
    ("memory: freed into another class", [(MEMORY, "  fv_class class = fv_class_of(n);\n  *(void **)block", "  fv_class class = fv_class_of(n + 8);\n  *(void **)block")]),
    ("memory: free blocks outlive the call", [(MEMORY, "  memset(fv_arena_now.free, 0, sizeof fv_arena_now.free);\n", "")]),
    ("memory: a call cuts from a constant's piece", [(MEMORY, "call->next = fv_ahead->end;", "call->next = (char *)fv_ahead;")]),
    ("memory: a passed piece is forgotten", [(MEMORY, "      fv_passed = fv_ahead;\n", "")]),
    ("memory: the first piece is forgotten", [(MEMORY, "  else fv_lowest = pin;\n", "")]),
    ("memory: any piece is made longer", [(MEMORY, "if (fv_latest && fv_latest->end == piece) {", "if (fv_latest) {")]),
    ("memory: a constant between the call's blocks", [(MEMORY, "    if (!fv_making) return fv_cut(&fv_arena_now, class.size);", "    return fv_cut(&fv_arena_now, class.size);")]),
    ("memory: a constant inside a constant", [(MEMORY, "if (fv_making++ == 0) fv_swap();", "fv_making++, fv_swap();")]),
    ("memory: objects at 4 mod 8", [(MEMORY, "& ~(size_t)7) + 4);", "& ~(size_t)7));")]),
    ("entry: a place is used twice", [(ENTRY, "  fv_live = 0;\n", "")]),
    ("entry: a longer input", [(ENTRY, " || size > fv_asked", "")]),
    ("entry: another place", [(ENTRY, " || place != fv_live", "")]),
    ("entry: a call after a trap", [(ENTRY, "  fv_state = FV_INSIDE;\n  fv_live", "  fv_live")]),
    ("entry: a state that the compiler may drop", [(ENTRY, "static volatile enum", "static enum")]),
    ("entry: the start runs at every call", [(ENTRY, "bool first = fv_state == FV_NEW;", "bool first = true;")]),
    ("entry: the start's constants are the call's", [(ENTRY, "    fv_constant_begin();\n    fv_start_constants();\n    fv_constant_end();\n", "    fv_start_constants();\n")]),
    ("entry: no call gives its memory back", [(ENTRY, "  fv_forget();\n  fv_live", "  fv_live")]),
    ("entry: the input without its size", [(ENTRY, "  *block = sizeof(lean_sarray_object) + size;\n", "")]),
    ("entry: an answer in its box", [(ENTRY, "    if (refuses) result = lean_ctor_get(result, 0);\n", "")]),
    ("entry: a refusal without its mark", [(ENTRY, "refuses && lean_is_scalar(result)", "0")]),
    ("object: a block without its size", [(OBJECT, "  *block = n;\n", "")]),
    ("object: a last reference is kept", [(OBJECT, "  if (count > 1) {\n    lean_internal_set_rc(o, count - 1);", "  if (count >= 1) {\n    lean_internal_set_rc(o, count - 1 ? count - 1 : 1);")]),
    ("object: a constant inside a freed object", [(OBJECT, "  } else if (count == 1) {\n    memcpy(o, waiting", "  } else {\n    memcpy(o, waiting")]),
    ("object: a constant is freed", [(OBJECT, "  if (lean_internal_get_rc(o) != 1) return;\n", "")]),
    ("object: a thunk's value is lost", [(OBJECT, "    fv_drop(parts.more[1], &waiting);\n", "")]),
    ("object: a closure's empty places", [(OBJECT, "lean_closure_arg_cptr(o), lean_closure_num_fixed(o)", "lean_closure_arg_cptr(o), lean_closure_arity(o)")]),
    ("object: a count past its range", [(OBJECT, "n > (size_t)(INT_MAX - count) ? LEAN_RC_STUCK_ST : count + (int)n", "(int)((unsigned)count + (unsigned)n)")]),
    ("object: a constant's parts keep their counts", [(OBJECT, "    for (size_t i = 0; i < parts.n; i++) fv_push(&todo, parts.first[i]);\n", "")]),
    ("object: a constant is made at each use", [(OBJECT, "    *place = value;\n    cell->state = 1;\n", "    *place = value;\n")]),
    ("object: a constant keeps its count", [(OBJECT, "    fv_obj *value = make();\n    lean_mark_persistent(value);\n", "    fv_obj *value = make();\n")]),
    ("object: a constant thunk's value is the call's", [(OBJECT, "      lean_mark_persistent(value);\n      fv_constant_end();", "      fv_constant_end();")]),
    ("object: a number is made at each use", [(OBJECT, "      *place = make(); \\\n      cell->state = 1; \\\n", "      *place = make(); \\\n")]),
    ("object: one argument too few is enough", [(OBJECT, "    if (n < missing) {", "    if (n + 1 < missing) {")]),
    ("object: a shared closure's arguments uncounted", [(OBJECT, "      to[i] = from[i];\n      lean_inc(to[i]);\n    }\n    lean_dec_ref(f);", "      to[i] = from[i];\n    }\n    lean_dec_ref(f);")]),
    ("object: a shared closure stays counted", [(OBJECT, "    lean_dec_ref(f);\n  }\n}\nstatic fv_a fv_apply", "  }\n}\nstatic fv_a fv_apply")]),
    ("object: arguments past sixteen", [(OBJECT, "few : __builtin_alloca(arity * sizeof(fv_a))", "few : few + arity - arity")]),
    ("object: a proof keeps its arguments", [(OBJECT, "      for (unsigned i = 0; i < n; i++) lean_dec(args[i]);\n", "")]),
    ("object: the last two of sixteen", [(OBJECT, "        a[14], a[15]);", "        a[15], a[14]);")]),
    ("object: a task's value uncounted", [(OBJECT, "  return lean_task_pure(lean_apply_1(f, lean_task_get_own(t)));", "  return lean_task_pure(lean_apply_1(f, lean_task_get(t)));")]),
    ("object: names of two kinds", [(OBJECT, " || lean_ptr_tag(a) != lean_ptr_tag(b)) return 0;", ") return 0;")]),
    ("object: a panic's value uncounted", [(OBJECT, "  lean_dec(message);\n  lean_inc(value);\n", "  lean_dec(message);\n")]),
    ("array: a big number as a place", [(ARRAY, "lean_unbox(n) : SIZE_MAX;", "lean_unbox(n) : 0;")]),
    ("array: a list's heads uncounted", [(ARRAY, "    lean_inc(head);\n", "")]),
    ("array: one reference too many", [(ARRAY, "lean_inc_n(value, n - 1)", "lean_inc_n(value, n)")]),
    ("array: a shared array changed in place", [(ARRAY, "  else if (!lean_is_exclusive(a)) a = fv_copy_array(a, room);\n", "")]),
    ("array: shared bytes changed in place", [(ARRAY, "  return lean_is_exclusive(a) ? a : fv_copy_bytes(a, room);", "  return a;")]),
    ("array: bytes past the source", [(ARRAY, "  n = fv_min(n, have - first);\n", "")]),
    ("array: the rest of the target is cut", [(ARRAY, "size = end > old ? end : old;", "size = end;")]),
    ("array: a gap before the bytes", [(ARRAY, "place = fv_min(fv_word_own(at), old)", "place = fv_word_own(at)")]),
    ("array: a start past the source", [(ARRAY, "  if (first >= have) return target;\n", "")]),
    ("array: a longer row is less", [(ARRAY, "return n < m ? 0 : n == m ? 1 : 2;", "return n < m ? 2 : n == m ? 1 : 0;")]),
    ("array: slices of two lengths", [(ARRAY, "return x.n == y.n && ", "return ")]),
    ("array: a slice from the start", [(ARRAY, "{whole + first, end - first}", "{whole, end - first}")]),
    ("string: a half of a pair is a character", [(STRING, " && (value < 0xd800 || value > 0xdfff) ? 3 : 0", " ? 3 : 0")]),
    ("string: two bytes for one", [(STRING, "return value >= 0x80 ? 2 : 0;", "return 2;")]),
    ("string: a character past the last", [(STRING, " && value <= 0x10ffff ? 4 : 0", " ? 4 : 0")]),
    ("string: a length uncounted", [(STRING, "  lean_to_string(s)->m_length++;\n", "")]),
    ("string: a shared text changed in place", [(STRING, "  return lean_is_exclusive(s) ? s : fv_copy_string(s, room);", "  return s;")]),
    ("string: a place at the end", [(STRING, "fv_width(fv_chars(s)[i]) : 1;", "fv_width(fv_chars(s)[i]) : 0;")]),
    ("string: before the end", [(STRING, "if (i == 0 || i > fv_size(s))", "if (i == 0 || i >= fv_size(s))")]),
    ("string: an end inside a character", [(STRING, "  if (!fv_valid_place(s, end)) end = n;\n", "  if (end > n) end = n;\n")]),
    ("string: a start inside a character", [(STRING, " || !fv_starts(fv_chars(s)[first])) return", ") return")]),
    ("string: a character of a shared text", [(STRING, "after - i == width && lean_is_exclusive(s)", "after - i == width")]),
    ("string: the hash's last bytes", [(STRING, "hash = (hash ^ part) * m;\n  }", "hash = hash * m;\n  }")]),
    ("string: parts of one place", [(STRING, "fv_chars(t) + lean_unbox(j)", "fv_chars(t) + lean_unbox(i)")]),
    ("string: the zero byte of a text", [(STRING, "  fv_chars(s)[n + m] = 0;\n", "")]),
    ("number: 2^31 - 1 as an object", [(NUMBER, "  if (value > LEAN_MAX_SMALL_NAT) return fv_big_of(digits, false);", "  if (value >= LEAN_MAX_SMALL_NAT) return fv_big_of(digits, false);")]),
    ("number: a small integer as an object", [(NUMBER, "  if (lean_is_scalar(amount)) {\n    int64_t value", "  if (lean_is_scalar(amount) && !negative) {\n    int64_t value")]),
    ("number: a value of five bytes", [(NUMBER, "lean_sarray_size(digits) > 8 ? UINT64_MAX", "lean_sarray_size(digits) > 4 ? UINT64_MAX")]),
    ("number: digits that two hold are freed", [(NUMBER, "  lean_inc_ref(digits);\n", "")]),
    ("number: a part of a division is freed", [(NUMBER, "  lean_inc_ref(part);\n", "")]),
    ("number: a division stays", [(NUMBER, "  lean_dec_ref(both);\n", "")]),
    ("number: the quotient for the rest", [(NUMBER, "{ return fv_divided(a, b, 1); }", "{ return fv_divided(a, b, 0); }")]),
    ("number: one entry for another", [(NUMBER, "FV_NAT(lean_nat_big_land, fv_num_land)", "FV_NAT(lean_nat_big_land, fv_num_lor)")]),
    ("number: equal is not at most", [(NUMBER, "{ return fv_nat_order(a, b) <= 1; }", "{ return fv_nat_order(a, b) < 1; }")]),
    ("number: a shift past the memory", [(NUMBER, "  if (bits >> 34) lean_internal_panic_out_of_memory();", "  if (0) lean_internal_panic_out_of_memory();")]),
    ("number: a count in a small word", [(NUMBER, "  uint64_t count = f(digits);", "  uint8_t count = (uint8_t)f(digits);")]),
    ("number: a far power modulo a number", [(NUMBER, "  if (m == lean_box(0) && !lean_is_scalar(e)) {", "  if (!lean_is_scalar(e)) {")]),
    ("number: a power of 0 or 1", [(NUMBER, "    if (a == lean_box(0) || a == lean_box(1)) return a;", "    if (a == lean_box(0)) return a;")]),
    ("number: the operands of a divisor are used up", [(NUMBER, "  lean_inc(a);\n  lean_inc(b);\n  return fv_num_gcd", "  lean_inc(a);\n  return fv_num_gcd")]),
    ("number: the text of a number stays", [(NUMBER, "  fv_obj *result = fv_num_decimal(bytes);\n  lean_dec_ref(bytes);\n", "  fv_obj *result = fv_num_decimal(bytes);\n")]),
    ("number: a lost sign", [(NUMBER, "  fv_obj *result = fv_big_of(fv_digits(amount), true);", "  fv_obj *result = fv_big_of(fv_digits(amount), false);")]),
    ("number: the sign of a sum", [(NUMBER, "fv_num_iadd(fv_negative(a), x, fv_negative(b), y)", "fv_num_iadd(fv_negative(a), x, fv_negative(a), y)")]),
    ("number: the sign of a divisor", [(NUMBER, "fv_num_iediv(fv_negative(a), x, fv_negative(b), y)", "fv_num_iediv(fv_negative(a), x, false, y)")]),
    ("number: one rounding for the other", [(NUMBER, "fv_num_iemod(fv_negative(a), x, y)", "fv_num_itmod(fv_negative(a), x, y)")]),
    ("number: negative numbers in order", [(NUMBER, "fv_num_icompare(fv_negative(a), x, fv_negative(b), y)", "fv_num_icompare(false, x, false, y)")]),
    ("number: a negation without one", [(NUMBER, "fv_num_ineg(fv_negative(a), fv_amount(a))", "fv_num_ineg(!fv_negative(a), fv_amount(a))")]),
    ("number: low bits of a negative number", [(NUMBER, "fv_num_ilow(fv_negative(a), ", "fv_num_ilow(false, ")]),
    ("number: an object in the wrong block", [(NUMBER, "lean_alloc_small_object(sizeof(fv_big))", "lean_alloc_small_object(sizeof(fv_obj))")]),
    ("object: a number's digits stay", [(OBJECT, "{((fv_big *)o)->digits, 0}", "{0, 0}")]),
]

LANES = ("plain", "face", "checked", "lane", "functions")


def judge(mutant: tuple, base: lanes.Lanes, directory: pathlib.Path) -> str:
    """The lane that finds the fault, "" = it survives."""
    label, edits = mutant
    source = directory / "wasm"
    shutil.copytree(lanes.ROOT / "c/wasm", source)
    for path, old, new in edits:
        file = source / pathlib.Path(path).name
        text = file.read_text(encoding="utf-8")
        if text.count(old) != 1:
            sys.exit(f"mutants: {label}: its place in {path} is there {text.count(old)} times")
        file.write_text(text.replace(old, new), encoding="utf-8")
    faulty = lanes.Lanes(source, directory / "out", base.cases, base.out)
    for name in LANES:
        try:
            faulty.functions(False) if name == "functions" else getattr(faulty, name)()
        except lanes.Red:
            return name
    return ""


def main() -> int:
    chosen = [one for one in MUTANTS if not sys.argv[1:] or any(part in one[0] for part in sys.argv[1:])]
    lost = 0
    lanes.HANG[0] = 60  # a fault in the memory often ends in a loop
    with tempfile.TemporaryDirectory(prefix="wasm-mutants-") as scratch:
        base = lanes.Lanes(lanes.ROOT / "c/wasm", pathlib.Path(scratch) / "base", 1000)
        base.reference()
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            places = [pathlib.Path(scratch) / str(i) for i in range(len(chosen))]
            for place in places:
                place.mkdir()
            found = pool.map(judge, chosen, [base] * len(chosen), places)
            for (label, _), lane in zip(chosen, found, strict=True):
                lost += not lane
                print(f"{'killed by ' + lane if lane else 'SURVIVES'}: {label}", flush=True)
    print(f"mutants: {len(chosen)} faults, {lost} survive")
    return lost > 0


if __name__ == "__main__":
    sys.exit(main())
