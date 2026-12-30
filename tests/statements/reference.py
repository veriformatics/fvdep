"""RFC 4648, SemVer 2.0.0 + ECMA-262 §22.2.5.1, on interface §8 values."""

import base64
import binascii
import itertools
import random
import re
from typing import Any

Version = dict[str, Any]


def encode(data: bytes, url: bool) -> str:
    return base64.b64encode(data, altchars=b"-_" if url else None).decode("ascii")


def decode(text: str, url: bool) -> str | None:
    try:
        raw = base64.b64decode(text, altchars=b"-_" if url else None, validate=True)
    except (binascii.Error, ValueError):
        return None
    # The decoder also reads nonzero pad bits + the other alphabet in URL mode.
    return raw.hex() if encode(raw, url) == text else None


def natural(digits: str) -> int | str:
    if len(digits) > 16 or int(digits) >= 2**53:
        return digits
    return int(digits)


NUM = r"(?:0|[1-9][0-9]*)"
PARTS = r"[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*"
VERSION = re.compile(rf"({NUM})\.({NUM})\.({NUM})(?:-({PARTS}))?(?:\+({PARTS}))?")


def parse(text: str) -> Version | None:
    result = VERSION.fullmatch(text)
    if not result:
        return None
    major, minor, patch, pre, build = result.groups()
    labels = []
    for part in pre.split(".") if pre else []:
        if not part.isdigit():
            labels.append({"alnum": part})
        elif len(part) > 1 and part[0] == "0":
            return None
        else:
            labels.append({"num": natural(part)})
    return {"major": natural(major), "minor": natural(minor), "patch": natural(patch),
            "pre": labels, "build": build.split(".") if build else []}


def precedence(v: Version) -> tuple:
    # Numeric text is canonical even past the wire's JSON integer limit.
    def n(value: int | str) -> tuple[int, str]:
        return len(str(value)), str(value)

    ids = [(0, n(i["num"])) if "num" in i else (1, i["alnum"]) for i in v["pre"]]
    return n(v["major"]), n(v["minor"]), n(v["patch"]), not ids, ids


def escape(text: str) -> str:
    def char(i: int, c: str) -> str:
        if not i and c.isascii() and c.isalnum():
            return f"\\x{ord(c):02x}"
        if c in "^$\\.*+?()[]{}|/":
            return "\\" + c
        if c in "\f\n\r\t\v":
            return "\\" + "fnrtv"["\f\n\r\t\v".index(c)]
        if c in ",-=<>#&!%:;@~'" + chr(96) + '\" \xa0':
            return f"\\x{ord(c):02x}"
        if c in "\u1680\u2028\u2029\u202f\u205f\u3000\ufeff" or "\u2000" <= c <= "\u200a":
            return f"\\u{ord(c):04x}"
        if "\ud800" <= c <= "\udfff":  # half of a pair, without its other half
            return f"\\u{ord(c):04x}"
        return c
    return "".join(char(i, c) for i, c in enumerate(text))


def units(text: str) -> list[int]:
    """The UTF-16 code units of a text, or of a string with a lone surrogate."""
    raw = text.encode("utf-16-le", "surrogatepass")
    return [raw[i] | raw[i + 1] << 8 for i in range(0, len(raw), 2)]


def string(code_units: list[int]) -> str:
    return b"".join(u.to_bytes(2, "little") for u in code_units).decode("utf-16-le", "surrogatepass")


def answer(op: str, args: list[Any]) -> str | Version | list[int] | None:
    if op.startswith("base64.encode"):
        return encode(bytes.fromhex(args[0]), op.endswith("_url"))
    if op.startswith("base64.decode"):
        return decode(args[0], op.endswith("_url"))
    if op == "semver.parse":
        return parse(args[0])
    if op == "semver.compare":
        a, b = map(precedence, args)
        return "lt" if a < b else "gt" if a > b else "eq"
    assert op == "regexp.escape", op
    # From 2.0.0 on, a string is its code units.
    return units(escape(string(args[0]))) if isinstance(args[0], list) else escape(args[0])


def example_args(example: dict) -> list[Any]:
    """The operation's arguments behind one example: its one input, read by the form that its member names (U15 S8)."""
    [(form, given)] = ((k, v) for k, v in example.items() if k != "note")
    if form == "bytes":
        return [bytes.fromhex(given).hex()]
    if form == "utf8":
        return [given.encode().hex()]
    if form == "text":
        return [given]
    if form == "utf16":
        return [units(given)]
    if form == "args":
        return given
    assert form == "versions" and len(given) == 2, f"no input: {example}"
    result = [parse(v) for v in given]
    assert None not in result, f"invalid version pair: {given}"
    return result


def generated(op: str, rng: random.Random) -> list[list[Any]]:
    if op.startswith("base64."):
        samples = [b"foobar"[:i] for i in range(7)] + [b"\xfb\xff", bytes(range(256))]
        samples += [rng.randbytes(n) for n in [*range(33), 63, 64, 65, 257, 1023]]
        if op.startswith("base64.encode"):
            return [[data.hex()] for data in samples]
        texts = ["=", "A", "AB==", "AA=", "AAB=", "AAA==", "A===", "AAAA=", "AA==AA==",
                 "AA==\n", " AA==", "AA\x00=", "雪", "🦋", "-_+/", "a===", "A=AA", "=AAA"]
        for data in samples:
            for url in (False, True):
                valid = encode(data, url)
                texts.extend((valid, valid.rstrip("="), valid[:-1], "!" + valid, valid + "!"))
        return [[t] for t in dict.fromkeys(texts)]
    if op == "regexp.escape":
        edges = "\x85\xa0\u1680\u2000\u200a\u2028\u2029\u202f\u205f\u3000\ufeff雪🦋\U0010ffff"
        chars = "".join(map(chr, range(128))) + edges
        return [[s] for s in ["", chars, *chars, *("".join(rng.choices(chars, k=k)) for k in range(64))]]

    if op == "regexp.escape units":
        halves = ["\ud800", "\udbff", "\udc00", "\udfff", "\ud83d", "\ude00"]
        pairs = [[ord(a), ord(b)] for a in halves for b in halves]
        near = [0x24, 0x30, 0x61, 0x5F, 0x0A, 0x20, 0xA0, 0x2028, 0xD7FF, 0xE000, 0xFEFF, 0xFFFF]
        rows = [[u] for u in [*near, *map(ord, halves)]] + pairs + [[n, *p, m] for p in pairs for n in near for m in near]
        rows += [[rng.choice([*near, *map(ord, halves), rng.randrange(65536)]) for _ in range(k)] for k in range(200)]
        return [[row] for row in rows] + [[units(text)] for [text] in generated("regexp.escape", rng)]

    versions = ["0.0.0", "1.0.0-alpha", "1.0.0-alpha.1", "1.0.0-alpha.beta", "1.0.0-beta",
                "1.0.0-beta.2", "1.0.0-beta.11", "1.0.0-rc.1", "1.0.0", "1.0.0+001", "1.0.0--",
                "1.0.0-9", "1.0.0-10", "1.0.0-0A", "1.0.1", "1.1.0", "2.0.0", "999.0.0-0+0"]
    numbers = [0, 1, 9, 10, 2**53 - 1, 2**53, 2**53 + 1, 10**90 + 9]
    for n in numbers:
        versions.extend([f"{n}.0.0", f"1.0.0-{n}"])
    for _ in range(30):
        triple = ".".join(str(rng.choice(numbers)) for _ in range(3))
        pre = ".".join(rng.choices(["x", "X", "0", "0a", "-", "12"], k=rng.randint(1, 5)))
        versions.append(f"{triple}-{pre}+00.a")
    if op == "semver.parse":
        invalid = ["", "1", "1.2", "1.2.3.4", "01.0.0", "0.01.0", "0.0.01", "1.0.0-00",
                   "1.0.0-alpha..1", "1.0.0-", "1.0.0+", "1.0.0+.a", "1.0.0+a.", "1.0.0+a+b",
                   "1.0.0+_", "1.0.0-雪", "１.2.3", "١.2.3", "1.2.3\n", "v1.2.3", " 1.2.3"]
        return [[s] for s in versions + invalid + [s + "\x00" for s in versions]]
    # compare is total, including Version values parse can never return.
    valid = [parse(text) for text in versions]
    assert None not in valid, "reference generated a malformed version"
    strange = [dict(major=1, minor=0, patch=0, pre=[{"alnum": s}], build=["", "#"])
               for s in ["", "1", "\x00", "雪", "🦋"]]
    pool = valid + strange
    pairs = list(itertools.product(valid[:18] + strange, repeat=2))
    pairs += [(v, rng.choice(pool)) for v in pool]
    return [[a, b] for a, b in pairs] + [[b, a] for a, b in pairs[-len(pool):]]
