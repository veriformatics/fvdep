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
    ("number: 2^31 - 1 in the big form", [(NUMBER, "value > LEAN_MAX_SMALL_NAT", "value >= LEAN_MAX_SMALL_NAT")]),
    ("number: -2^30 in the big form", [(NUMBER, "? 0 - (uint64_t)LEAN_MIN_SMALL_INT :", "? (uint64_t)LEAN_MAX_SMALL_INT :")]),
    ("number: a sum's last carry", [(NUMBER, "  sum->digits[a.n] = (fv_digit)carry;\n", "  sum->digits[a.n] = 0;\n")]),
    ("number: a borrow", [(NUMBER, "    borrow = digit >> 63;\n", "    borrow = 0;\n")]),
    ("number: a product's carry", [(NUMBER, "    row[a.n] = (fv_digit)carry;\n", "    row[a.n] += (fv_digit)carry & 1;\n")]),
    ("number: a sign of a product", [(NUMBER, "product->negative = a.negative != b.negative;", "product->negative = a.negative;")]),
    ("number: bits shifted out", [(NUMBER, "  result->digits[whole + a.n] = (fv_digit)carry;\n", "  result->digits[whole + a.n] = 0;\n")]),
    ("number: bits of the next digit", [(NUMBER, "(uint64_t)(i + 1 < a.n ? a.digits[i + 1] : 0) << 32", "(uint64_t)0")]),
    ("number: a guess that stays one too large", [(NUMBER, "    if (highest >> 63) {", "    if (0) {")]),
    ("number: a guess that is not looked at", [(NUMBER, "while (guess >> 32 || guess * y[n - 2] > (left << 32 | x[n - 2])) {", "while (guess >> 32) {")]),
    ("number: a guess looked at too often", [(NUMBER, "      if (left >> 32) break;\n", "")]),
    ("number: the rest of a one-digit division", [(NUMBER, "      rest %= b.digits[0];\n", "      rest %= b.digits[0], rest &= 0x7fffffff;\n")]),
    ("number: a quotient towards 0", [(NUMBER, "  if (euclid && x.negative && d.rest->n > 0) {", "  if (0) {")]),
    ("number: a rest below 0", [(NUMBER, "  if (euclid && x.negative && rest->n > 0) {", "  if (0) {")]),
    ("number: the sign of a rest", [(NUMBER, "  rest->negative = !euclid && x.negative;\n", "  rest->negative = 0;\n")]),
    ("number: a number by 0", [(NUMBER, "  return fv_as_nat(y.n == 0 ? fv_copy_of(x, false) :", "  return fv_as_nat(y.n == 0 ? fv_room(0) :")]),
    ("number: negative numbers in order", [(NUMBER, "a.negative ? fv_compare(b, a) : fv_compare(a, b)", "fv_compare(a, b)")]),
    ("number: zeros of the lowest digit alone", [(NUMBER, "lean_usize_to_nat(32 * i + ", "lean_usize_to_nat(")]),
    ("number: a power's highest bit", [(NUMBER, "for (size_t i = fv_bits(x); i > 0; i--) {", "for (size_t i = fv_bits(x); i > 1; i--) {")]),
    ("number: a power of 0 or 1", [(NUMBER, "if (a == lean_box(0) || a == lean_box(1)) return a;", "if (a == lean_box(0)) return a;")]),
    ("number: digits in parts of nine", [(NUMBER, "unit < 1000000000; p++, unit *= 10", "unit < 1000000000; p++, unit = 10")]),
    ("number: low bits of a negative number", [(NUMBER, "->negative ? 0 - low : low;", "->negative ? low : low;")]),
    ("number: a big number in the wrong block", [(NUMBER, "sizeof(fv_big) + n * sizeof(fv_digit)", "sizeof(fv_big) + (n - 1) * sizeof(fv_digit)")]),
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
