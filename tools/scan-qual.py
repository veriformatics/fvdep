#!/usr/bin/env python3
"""U12 Q0 qualification: contract U12's Y (YAML subset), M (TOML subset), J, F1–F5 + L transliterated,
run over the pinned public lock files of tools/scan-qual.tsv (URL + SHA-256 each; no third-party bytes
in the repo) — every verdict against its pinned expectation, each accepted tree diffed against PyYAML,
tomllib + Python's json (--trees). The shipped readers are Lean (U12-M/Y/F); this script is the
contract's executable reading, rerun whenever the contract or a writer's format moves.

  uv run --no-project --with pyyaml==6.0.3 -- python3 -I tools/scan-qual.py --fetch <empty dir> [--trees]
  python3 -I tools/scan-qual.py --dir <dir> [--trees]      (a directory --fetch filled)
  python3 -I tools/scan-qual.py <format>=<file>... [--rows]   (format: pnpm npm cargo uv lake)
  uv run --no-project --with pyyaml==6.0.3 -- python3 -I tools/scan-qual.py --controls [--trees]
      (MAIN's synthetic controls: one positive + one negative per clause the corpus leaves unexercised)

Downloads are data: each file lands in its own directory and is read, never executed."""
import base64
import collections
import hashlib
import importlib
import json
import os
import re
import sys
import tomllib
import urllib.request
from collections.abc import Callable, Hashable
from typing import Any

DEPTH = 64
SCALAR = 65536
KEY_MAX = 1024


class Refuse(Exception):
    pass


def at(line: int, col: int) -> str:
    return f'line {line} column {col}'


def utf8(data: bytes) -> str:
    try:
        return data.decode('utf-8')
    except UnicodeDecodeError as e:
        pre = data[:e.start].decode('utf-8')
        raise Refuse(f'{at(pre.count(chr(10)) + 1, len(pre) - pre.rfind(chr(10)))}: the bytes are not UTF-8') from None


def want(cond: object, why: str) -> None:
    if not cond:
        raise Refuse(why)


def u16(s: str) -> int:
    return len(s.encode('utf-16-le')) // 2


# ---------------------------------------------------------------- Y (YAML subset)
Y_IND = set('-?:,[]{}#&*!|>\'"%@' + chr(96))
Y_IND_NAME = {'&': 'an anchor', '*': 'an alias', '!': 'a tag', '?': 'an explicit key', '#': 'a comment',
              '>': 'a folded scalar', '|': 'a block scalar header', '%': 'a directive'}
Y_BAD = re.compile('[^\t\n\r\x20-\x7e\x85\xa0-퟿-�\U00010000-\U0010ffff]')
YESC = {'0': '\0', 'a': '\a', 'b': '\b', 't': '\t', 'n': '\n', 'v': '\v', 'f': '\f', 'r': '\r', 'e': '\x1b',
        '"': '"', '/': '/', '\\': '\\', 'N': '\x85', '_': '\xa0', 'L': '\u2028', 'P': '\u2029'}
HEXD = set('0123456789abcdefABCDEF')


class YMap:
    __slots__ = ('col', 'depth', 'keys', 'items')

    def __init__(self, col: int, depth: int, where: str) -> None:
        if depth > DEPTH:
            raise Refuse(f'{where}: more than {DEPTH} nested collections')
        self.col, self.depth = col, depth
        self.keys: set[str] = set()
        self.items: list[tuple[str, YNode | None]] = []


class YSeq:
    __slots__ = ('col', 'depth', 'items')

    def __init__(self, col: int, depth: int, where: str) -> None:
        if depth > DEPTH:
            raise Refuse(f'{where}: more than {DEPTH} nested collections')
        self.col, self.depth = col, depth
        self.items: list[YNode] = []


class YScalar:
    __slots__ = ('style', 'text')

    def __init__(self, style: str, text: str) -> None:
        self.style, self.text = style, text


type YNode = YMap | YSeq | YScalar
type Pending = tuple[YMap, int, int, int, int]  # mapping, entry index, key column, child depth, line


def js_int(t: str) -> bool:
    """js-yaml 4's resolveYamlInteger."""
    n, i = len(t), 0
    if not n:
        return False
    if t[0] in '+-':
        i = 1
    if i < n and t[i] == '0':
        if i + 1 == n:
            return True
        for base, ok in (('b', '01'), ('x', '0123456789abcdefABCDEF'), ('o', '01234567')):
            if t[i + 1] == base:
                body = t[i + 2:]
                digits = [ch for ch in body if ch != '_']
                return bool(digits) and all(ch in ok for ch in digits) and not body.endswith('_')
        i += 1
    if i < n and t[i] == '_':
        return False
    body = t[i:]
    digits = [ch for ch in body if ch != '_']
    return bool(digits) and not body.endswith('_') and all(ch in '0123456789' for ch in digits)


JS_FLOAT = re.compile(r'^(?:[-+]?(?:[0-9][0-9_]*)(?:\.[0-9_]*)?(?:[eE][-+]?[0-9]+)?|\.[0-9_]+(?:[eE][-+]?[0-9]+)?|[-+]?\.(?:inf|Inf|INF)|\.(?:nan|NaN|NAN))$')
CORE_INT = re.compile(r'^(?:[-+]?[0-9]+|0o[0-7]+|0x[0-9a-fA-F]+)$')
CORE_FLOAT = re.compile(r'^(?:[-+]?(?:\.[0-9]+|[0-9]+(?:\.[0-9]*)?)(?:[eE][-+]?[0-9]+)?|[-+]?\.(?:inf|Inf|INF)|\.(?:nan|NaN|NAN))$')
YDATE = re.compile(r'^[0-9]{4}-[0-9]{2}-[0-9]{2}$')
YTS = re.compile(r'^[0-9]{4}-[0-9]{1,2}-[0-9]{1,2}(?:[Tt]|[ \t]+)[0-9]{1,2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]*)?(?:[ \t]*(?:Z|[-+][0-9]{1,2}(?::[0-9]{2})?))?$')


def y_nonstring(t: str) -> bool:
    """A plain scalar some pnpm reader types as no string: YAML 1.2 core ∪ js-yaml 4's default schema."""
    if t in ('', '~', 'null', 'Null', 'NULL', 'true', 'True', 'TRUE', 'false', 'False', 'FALSE', '<<'):
        return True
    if js_int(t) or (JS_FLOAT.match(t) and not t.endswith('_')) or CORE_INT.match(t) or CORE_FLOAT.match(t):
        return True
    return bool(YDATE.match(t) or YTS.match(t))


def y_len(s: str, ln: int, col: int) -> None:
    if len(s.encode('utf-8')) > SCALAR:
        raise Refuse(f'{at(ln, col + 1)}: a key or scalar over {SCALAR} bytes')


def y_plain(t: str, ln: int, col: int, flow: bool) -> None:
    if t == '':
        raise Refuse(f'{at(ln, col + 1)}: an empty scalar')
    if t[0] in Y_IND:
        raise Refuse(f'{at(ln, col + 1)}: {Y_IND_NAME.get(t[0], "an indicator " + repr(t[0]))} at the start of a plain scalar')
    for bad, why in ((': ', 'a ": " inside a plain scalar'), (' #', 'a comment'), ('\t', 'a tab in a plain scalar')):
        k = t.find(bad)
        if k >= 0:
            raise Refuse(f'{at(ln, col + k + 1)}: {why}')
    if t.endswith(':'):
        raise Refuse(f'{at(ln, col + len(t))}: a plain scalar ending with ":"')
    if t.endswith(' '):
        raise Refuse(f'{at(ln, col + len(t))}: trailing whitespace')
    if flow:
        for k, ch in enumerate(t):
            if ch in ',[]{}':
                raise Refuse(f'{at(ln, col + k + 1)}: a flow indicator inside a plain scalar')
    y_len(t, ln, col)


def y_single(text: str, k: int, ln: int, col: int) -> tuple[str, int]:
    out: list[str] = []
    k += 1
    while True:
        j = text.find("'", k)
        if j < 0:
            raise Refuse(f'{at(ln, col + len(text))}: an unterminated quoted scalar')
        out.append(text[k:j])
        if text[j + 1:j + 2] != "'":
            return ''.join(out), j + 1
        out.append("'")
        k = j + 2


def y_double(text: str, k: int, ln: int, col: int) -> tuple[str, int]:
    out: list[str] = []
    k += 1
    while True:
        if k >= len(text):
            raise Refuse(f'{at(ln, col + len(text))}: an unterminated quoted scalar')
        c = text[k]
        if c == '"':
            return ''.join(out), k + 1
        if c != '\\':
            out.append(c)
            k += 1
            continue
        e = text[k + 1:k + 2]
        if e in YESC:
            out.append(YESC[e])
            k += 2
            continue
        w = {'x': 2, 'u': 4, 'U': 8}.get(e)
        if w is None:
            raise Refuse(f'{at(ln, col + k + 1)}: an unsupported escape')
        h = text[k + 2:k + 2 + w]
        if len(h) != w or not all(ch in HEXD for ch in h):
            raise Refuse(f'{at(ln, col + k + 1)}: a malformed escape')
        cp = int(h, 16)
        if 0xD800 <= cp <= 0xDFFF or cp > 0x10FFFF:
            raise Refuse(f'{at(ln, col + k + 1)}: an escape outside the Unicode scalar values')
        out.append(chr(cp))
        k += 2 + w


def y_quoted(text: str, k: int, ln: int, col: int) -> tuple[str, int]:
    s, k2 = (y_single if text[k] == "'" else y_double)(text, k, ln, col)
    y_len(s, ln, col + k)
    return s, k2


def y_flow(text: str, k: int, depth: int, ln: int, col: int) -> tuple[YNode, int]:
    where = at(ln, col + k + 1)
    if text[k] == '[':
        seq = YSeq(-1, depth, where)
        k += 1
        if text[k:k + 1] == ']':
            return seq, k + 1
        after = 'a space after "["'
        while True:
            if text[k:k + 1] == ' ':
                raise Refuse(f'{at(ln, col + k + 1)}: {after}')
            el, k = y_flow_node(text, k, depth + 1, ln, col)
            seq.items.append(el)
            if text.startswith(', ', k):
                k += 2
                after = 'more than one space after ","'
            elif text[k:k + 1] == ']':
                return seq, k + 1
            else:
                raise Refuse(f'{at(ln, col + k + 1)}: expected ", " or "]"')
    mp = YMap(-1, depth, where)
    k += 1
    if text[k:k + 1] == '}':
        return mp, k + 1
    after = 'a space after "{"'
    while True:
        if text[k:k + 1] == ' ':
            raise Refuse(f'{at(ln, col + k + 1)}: {after}')
        k0 = k
        if text[k:k + 1] in ("'", '"'):
            key, k = y_quoted(text, k, ln, col)
        else:
            j = k
            while j < len(text) and not text.startswith(': ', j) and text[j] not in ',]}':
                j += 1
            key = text[k:j]
            y_plain(key, ln, col + k, flow=True)
            if y_nonstring(key):
                raise Refuse(f'{at(ln, col + k + 1)}: the plain key {key} is no string')
            k = j
        y_implicit(text[k0:k], ln, col + k0)
        if not text.startswith(': ', k):
            raise Refuse(f'{at(ln, col + k + 1)}: expected ": "')
        k += 2
        if key in mp.keys:
            raise Refuse(f'{at(ln, col + k + 1)}: the key {key} repeats in its mapping')
        mp.keys.add(key)
        if text[k:k + 1] == ' ':
            raise Refuse(f'{at(ln, col + k + 1)}: more than one space after ":"')
        val, k = y_flow_node(text, k, depth + 1, ln, col)
        mp.items.append((key, val))
        if text.startswith(', ', k):
            k += 2
            after = 'more than one space after ","'
        elif text[k:k + 1] == '}':
            return mp, k + 1
        else:
            raise Refuse(f'{at(ln, col + k + 1)}: expected ", " or "}}"')


def y_flow_node(text: str, k: int, depth: int, ln: int, col: int) -> tuple[YNode, int]:
    c = text[k:k + 1]
    if c in ('[', '{'):
        return y_flow(text, k, depth, ln, col)
    if c in ("'", '"'):
        s, k2 = y_quoted(text, k, ln, col)
        return YScalar('quoted', s), k2
    j = k
    while j < len(text) and text[j] not in ',]}':
        j += 1
    y_plain(text[k:j], ln, col + k, flow=True)
    return YScalar('plain', text[k:j]), j


Lines = list[tuple[int, str]]


def y_block(dl: Lines, i: int, ln: int, header: str, entry_col: int, last: tuple[int, bool]) -> tuple[YNode, int]:
    j, n, m = i + 1, len(dl), -1
    blank: list[str] = []
    while j < n:
        s2 = dl[j][1]
        st = s2.lstrip(' ')
        if st == '':
            blank.append(s2)
            j += 1
            continue
        if len(s2) - len(st) > entry_col:
            m = len(s2) - len(st)
        break
    if m < 0:
        raise Refuse(f'{at(ln, entry_col + 1)}: an empty block scalar')
    if any(len(b) > m for b in blank):
        raise Refuse(f'{at(ln + 1, m + 1)}: a leading blank line deeper than the block scalar content')
    body = ['' for _ in blank]
    while j < n:
        s2 = dl[j][1]
        st = s2.lstrip(' ')
        if st and len(s2) - len(st) < m:
            break
        body.append(s2[m:])
        j += 1
    k = len(body)
    while k > 0 and body[k - 1] == '':
        k -= 1
    trail = len(body) - k
    last_line, final_break = last
    breaks = not (dl[j - 1][0] == last_line and not final_break)
    text = '\n'.join(body[:k])
    if header == '|-':
        val = text
    elif header == '|':
        val = text + ('\n' if (trail or breaks) else '')
    else:
        val = text + '\n' * (trail + (1 if breaks else 0))
    y_len(val, ln, entry_col)
    return YScalar('block', val), j - 1


def y_value(dl: Lines, i: int, ln: int, text: str, tcol: int, entry_col: int, depth: int, last: tuple[int, bool]) -> tuple[YNode, int]:
    if text in ('|', '|-', '|+'):
        return y_block(dl, i, ln, text, entry_col, last)
    if text[0] in ('[', '{'):
        node, k = y_flow(text, 0, depth, ln, tcol)
        if k != len(text):
            raise Refuse(f'{at(ln, tcol + k + 1)}: content after a flow collection')
        return node, i
    if text[0] in ("'", '"'):
        s, k = y_quoted(text, 0, ln, tcol)
        if k != len(text):
            raise Refuse(f'{at(ln, tcol + k + 1)}: content after a quoted scalar')
        return YScalar('quoted', s), i
    y_plain(text, ln, tcol, flow=False)
    return YScalar('plain', text), i


def y_implicit(pres: str, ln: int, col: int) -> None:
    """An implicit key's presentation (quotes included) ≤ 1,024 UTF-16 code units: past it the writers use the explicit form."""
    if u16(pres) > KEY_MAX:
        raise Refuse(f'{at(ln, col + 1)}: an implicit key over {KEY_MAX} UTF-16 code units')


def y_key(text: str, ln: int, col: int) -> tuple[str, int]:
    if text[0] in ("'", '"'):
        s, k = y_quoted(text, 0, ln, col)
        if text[k:k + 1] != ':':
            raise Refuse(f'{at(ln, col + k + 1)}: a quoted scalar where a mapping entry belongs')
        y_implicit(text[:k], ln, col)
        return s, k + 1
    k = text.find(': ')
    if k < 0:
        if not text.endswith(':'):
            raise Refuse(f'{at(ln, col + 1)}: a scalar where a mapping entry belongs')
        k = len(text) - 1
    key = text[:k]
    y_plain(key, ln, col, flow=False)
    if y_nonstring(key):
        raise Refuse(f'{at(ln, col + 1)}: the plain key {key} is no string')
    y_implicit(key, ln, col)
    return key, k + 1


def y_explicit(m: YMap, ln: int, st: str, n: int) -> tuple[YMap, str, int, int]:
    """The writers' long-key form: '? <scalar key>' at the mapping's column, its value on the next line ': …'."""
    rest = st[2:]
    if rest[0] == ' ':
        raise Refuse(f'{at(ln, n + 3)}: more than one space after "?"')
    if rest[0] in ("'", '"'):
        key, k = y_quoted(rest, 0, ln, n + 2)
        if k != len(rest):
            raise Refuse(f'{at(ln, n + k + 3)}: content after an explicit key')
    else:
        y_plain(rest, ln, n + 2, flow=False)
        if y_nonstring(rest):
            raise Refuse(f'{at(ln, n + 3)}: the plain key {rest} is no string')
        key = rest
    if u16(rest) <= KEY_MAX:
        raise Refuse(f'{at(ln, n + 1)}: an explicit key of at most {KEY_MAX} UTF-16 code units')
    if key in m.keys:
        raise Refuse(f'{at(ln, n + 3)}: the key {key} repeats in its mapping')
    m.keys.add(key)
    return m, key, n, ln


def y_starts_entry(rest: str) -> bool:
    c = rest[0]
    if c in ("'", '"'):
        try:
            _, k = (y_single if c == "'" else y_double)(rest, 0, 0, 0)
        except Refuse:
            return False
        return rest[k:k + 1] == ':'
    return c not in '[{|' and (': ' in rest or rest.endswith(':'))


def y_entry(m: YMap, dl: Lines, i: int, ln: int, text: str, col: int, last: tuple[int, bool]) -> tuple[Pending | None, int]:
    key, j = y_key(text, ln, col)
    if key in m.keys:
        raise Refuse(f'{at(ln, col + 1)}: the key {key} repeats in its mapping')
    m.keys.add(key)
    if j == len(text):
        m.items.append((key, None))
        return (m, len(m.items) - 1, col, m.depth + 1, ln), i
    if text[j] != ' ':
        raise Refuse(f'{at(ln, col + j + 1)}: no space after ":"')
    if text[j + 1] == ' ':
        raise Refuse(f'{at(ln, col + j + 2)}: more than one space after ":"')
    node, i = y_value(dl, i, ln, text[j + 1:], col + j + 1, col, m.depth + 1, last)
    m.items.append((key, node))
    return None, i


def y_doc(dl: Lines, last: tuple[int, bool]) -> YMap:
    root: YMap | None = None
    stack: list[YMap | YSeq] = []
    pending: Pending | None = None
    xkey: tuple[YMap, str, int, int] | None = None
    i = 0
    while i < len(dl):
        ln, s = dl[i]
        st = s.lstrip(' ')
        if st == '':
            i += 1
            continue
        n = len(s) - len(st)
        if st[0] == '\t':
            raise Refuse(f'{at(ln, n + 1)}: a tab in indentation')
        if s[-1] in ' \t':
            raise Refuse(f'{at(ln, len(s))}: trailing whitespace')
        if st[0] == '#':
            raise Refuse(f'{at(ln, n + 1)}: a comment')
        if root is None:
            if n or not (y_starts_entry(st) or st.startswith('? ')):
                raise Refuse(f'{at(ln, n + 1)}: a document that is no block mapping')
            root = YMap(0, 1, at(ln, 1))
            stack = [root]
        if xkey is not None:
            xm, xk, xcol, xln = xkey
            xkey = None
            if n != xcol or not st.startswith(': '):
                raise Refuse(f'{at(xln, xcol + 1)}: an explicit key without its ": " line')
            rest = st[2:]
            if rest[0] == ' ':
                raise Refuse(f'{at(ln, n + 3)}: more than one space after ":"')
            if rest == '-' or rest.startswith('- '):
                raise Refuse(f'{at(ln, n + 3)}: a block sequence after an explicit key')
            assert stack[-1] is xm
            if y_starts_entry(rest):
                cm = YMap(n + 2, xm.depth + 1, at(ln, n + 3))
                xm.items.append((xk, cm))
                stack.append(cm)
                pending, i = y_entry(cm, dl, i, ln, rest, n + 2, last)
            else:
                node, i = y_value(dl, i, ln, rest, n + 2, n, xm.depth + 1, last)
                xm.items.append((xk, node))
            i += 1
            continue
        if pending is not None:
            pm, pi, pcol, pdepth, pln = pending
            pending = None
            if n <= pcol:
                raise Refuse(f'{at(pln, pcol + 1)}: an empty value')
            child = (YSeq if (st == '-' or st.startswith('- ')) else YMap)(n, pdepth, at(ln, n + 1))
            pm.items[pi] = (pm.items[pi][0], child)
            stack.append(child)
        while stack[-1].col > n:
            stack.pop()
        top = stack[-1]
        if top.col != n:
            raise Refuse(f'{at(ln, n + 1)}: an indentation that matches no open collection')
        if isinstance(top, YSeq):
            if st == '-':
                raise Refuse(f'{at(ln, n + 1)}: an empty sequence entry')
            if not st.startswith('- '):
                raise Refuse(f'{at(ln, n + 1)}: a mapping entry where a sequence entry belongs')
            rest = st[2:]
            if rest[0] == ' ':
                raise Refuse(f'{at(ln, n + 3)}: more than one space after "-"')
            if y_starts_entry(rest):
                cm = YMap(n + 2, top.depth + 1, at(ln, n + 3))
                top.items.append(cm)
                stack.append(cm)
                pending, i = y_entry(cm, dl, i, ln, rest, n + 2, last)
            else:
                node, i = y_value(dl, i, ln, rest, n + 2, n, top.depth + 1, last)
                top.items.append(node)
        elif st.startswith('? '):
            xkey = y_explicit(top, ln, st, n)
        else:
            pending, i = y_entry(top, dl, i, ln, st, n, last)
        i += 1
    if root is None:
        raise Refuse('end of file: an empty document')
    if pending is not None:
        raise Refuse(f'{at(pending[4], pending[2] + 1)}: an empty value')
    if xkey is not None:
        raise Refuse(f'{at(xkey[3], xkey[2] + 1)}: an explicit key without its ": " line')
    return root


def y_stream(data: bytes) -> list[YMap]:
    text = utf8(data)
    if text.startswith('\ufeff'):
        raise Refuse(f'{at(1, 1)}: a byte order mark')
    final_break = text.endswith('\n')
    raw = text.split('\n')
    if final_break:
        raw.pop()
    lines: Lines = []
    for i, ln in enumerate(raw, 1):
        if (i < len(raw) or final_break) and ln.endswith('\r'):
            ln = ln[:-1]
        j = ln.find('\r')
        if j >= 0:
            raise Refuse(f'{at(i, j + 1)}: a carriage return without a line feed')
        bad = Y_BAD.search(ln)
        if bad is not None:
            raise Refuse(f'{at(i, bad.start() + 1)}: the character U+{ord(bad.group()):04X}')
        lines.append((i, ln))
    docs: list[Lines] = [[]]
    lead = False
    for ln, s in lines:
        if s == '---':
            if lead:
                docs.append([])
                if len(docs) > 2:
                    raise Refuse(f'{at(ln, 1)}: a third document')
            lead = True
            continue
        if s.startswith('---') and s[3] in ' \t':
            raise Refuse(f'{at(ln, 4)}: content after a document marker')
        if s == '...' or (s.startswith('...') and s[3] in ' \t'):
            raise Refuse(f'{at(ln, 1)}: a document end marker')
        if s.strip(' '):
            lead = True
        docs[-1].append((ln, s))
    last = (lines[-1][0] if lines else 0, final_break)
    return [y_doc(d, last) for d in docs]


# ---------------------------------------------------------------- M (TOML subset)
M_BARE = re.compile(r'[A-Za-z0-9_-]+')
M_INT = re.compile(r'[+-]?(?:0|[1-9][0-9]*)')
M_BASIC_RUN = re.compile('[^"\\\\\x00-\x08\x0a-\x1f\x7f]*')
M_LIT_RUN = re.compile("[^'\x00-\x08\x0a-\x1f\x7f]*")
M_DELIM = set(' \t,]}#\r\n')
MESC = {'b': '\b', 't': '\t', 'n': '\n', 'f': '\f', 'r': '\r', '"': '"', '\\': '\\'}


class MTable:
    __slots__ = ('items', 'how')

    def __init__(self, how: str) -> None:
        self.items: dict[str, MValue] = {}
        self.how = how


class MArray:
    __slots__ = ('items', 'aot')

    def __init__(self, aot: bool, items: 'list[MValue] | None' = None) -> None:
        self.items: list[MValue] = items if items is not None else []
        self.aot = aot


type MValue = MTable | MArray | str | int | bool


class MParser:
    def __init__(self, text: str) -> None:
        self.t, self.p, self.n = text, 0, len(text)

    def err(self, reason: str, p: int | None = None) -> Refuse:
        p = self.p if p is None else p
        pre = self.t[:p]
        return Refuse(f'{at(pre.count(chr(10)) + 1, p - pre.rfind(chr(10)))}: {reason}')

    def track(self, d: int) -> None:
        if d > DEPTH:
            raise self.err(f'more than {DEPTH} nested collections')

    def ws(self) -> None:
        while self.p < self.n and self.t[self.p] in ' \t':
            self.p += 1

    def nl(self) -> None:
        if self.t[self.p] == '\n':
            self.p += 1
        elif self.t.startswith('\r\n', self.p):
            self.p += 2
        else:
            raise self.err('a carriage return without a line feed')

    def comment(self) -> None:
        p = self.p + 1
        while p < self.n and self.t[p] not in '\r\n':
            o = ord(self.t[p])
            if (o < 0x20 and o != 9) or o == 0x7f:
                raise self.err('a control character in a comment', p)
            p += 1
        self.p = p

    def eol(self) -> None:
        self.ws()
        if self.p < self.n and self.t[self.p] == '#':
            self.comment()
        if self.p == self.n:
            return
        if self.t[self.p] not in '\r\n':
            raise self.err('content after a value')
        self.nl()

    def cap(self, s: str, p: int) -> str:
        if len(s.encode('utf-8')) > SCALAR:
            raise self.err(f'a key or string over {SCALAR} bytes', p)
        return s

    def basic(self) -> str:
        start = self.p
        p = start + 1
        out: list[str] = []
        while True:
            run = M_BASIC_RUN.match(self.t, p)
            assert run is not None
            out.append(run.group())
            p = run.end()
            if p >= self.n:
                raise self.err('an unterminated string', p)
            c = self.t[p]
            if c == '"':
                self.p = p + 1
                return self.cap(''.join(out), start)
            if c != '\\':
                raise self.err('an unterminated string' if c in '\r\n' else 'a control character in a string', p)
            e = self.t[p + 1:p + 2]
            if e in MESC:
                out.append(MESC[e])
                p += 2
                continue
            w = {'u': 4, 'U': 8}.get(e)
            if w is None:
                raise self.err('an unsupported escape', p)
            h = self.t[p + 2:p + 2 + w]
            if len(h) != w or not all(ch in HEXD for ch in h):
                raise self.err('a malformed escape', p)
            cp = int(h, 16)
            if 0xD800 <= cp <= 0xDFFF or cp > 0x10FFFF:
                raise self.err('an escape outside the Unicode scalar values', p)
            out.append(chr(cp))
            p += 2 + w

    def literal(self) -> str:
        start = self.p
        run = M_LIT_RUN.match(self.t, start + 1)
        assert run is not None
        p = run.end()
        if self.t[p:p + 1] != "'":
            raise self.err('an unterminated string' if p >= self.n or self.t[p] in '\r\n' else 'a control character in a string', p)
        self.p = p + 1
        return self.cap(run.group(), start)

    def string(self) -> str:
        c = self.t[self.p]
        if self.t.startswith(c * 3, self.p):
            raise self.err('a multi-line string')
        return self.basic() if c == '"' else self.literal()

    def simple_key(self) -> str:
        if self.t[self.p:self.p + 1] in ('"', "'"):
            return self.string()
        bare = M_BARE.match(self.t, self.p)
        if bare is None:
            raise self.err('expected a key')
        self.p = bare.end()
        return self.cap(bare.group(), bare.start())

    def keypath(self) -> list[str]:
        ks = [self.simple_key()]
        while True:
            save = self.p
            self.ws()
            if self.t[self.p:self.p + 1] != '.':
                self.p = save
                return ks
            self.p += 1
            self.ws()
            ks.append(self.simple_key())

    def wcn(self) -> None:
        while True:
            self.ws()
            c = self.t[self.p:self.p + 1]
            if c == '#':
                self.comment()
            elif c and c in '\r\n':
                self.nl()
            else:
                return

    def value(self, depth: int, oneline: bool = False) -> MValue:
        t, p = self.t, self.p
        c = t[p:p + 1]
        if c in ('"', "'"):
            return self.string()
        if c == '[':
            return self.array(depth + 1, oneline)
        if c == '{':
            return self.inline(depth + 1)
        for word, val in (('true', True), ('false', False)):
            e = p + len(word)
            if t.startswith(word, p) and (e == self.n or t[e] in M_DELIM):
                self.p = e
                return val
        num = M_INT.match(t, p)
        if num is not None and (num.end() == self.n or t[num.end()] in M_DELIM):
            v = int(num.group())
            if abs(v) > 2 ** 63 - 1:
                raise self.err('an integer outside the supported range')
            self.p = num.end()
            return v
        raise self.err('an unsupported value (a float, date, time, multi-line string or non-decimal integer)')

    def gap(self, oneline: bool) -> None:
        """Between an array's tokens: blanks, comments + line breaks, or (inside an inline table) spaces + tabs alone."""
        if not oneline:
            self.wcn()
            return
        self.ws()
        if self.t[self.p:self.p + 1] in ('\r', '\n', '#'):
            raise self.err('a line break or comment inside an inline table')

    def array(self, depth: int, oneline: bool) -> MArray:
        self.track(depth)
        self.p += 1
        items: list[MValue] = []
        self.gap(oneline)
        while self.t[self.p:self.p + 1] != ']':
            items.append(self.value(depth, oneline))
            self.gap(oneline)
            c = self.t[self.p:self.p + 1]
            if c == ',':
                self.p += 1
                self.gap(oneline)
            elif c != ']':
                raise self.err('expected "," or "]"')
        self.p += 1
        return MArray(False, items)

    def one_key(self) -> tuple[str, int]:
        kp = self.p
        path = self.keypath()
        if len(path) > 1:
            raise self.err('a dotted key', kp)
        self.ws()
        if self.t[self.p:self.p + 1] != '=':
            raise self.err('expected "="')
        self.p += 1
        self.ws()
        return path[0], kp

    def inline(self, depth: int) -> MTable:
        self.track(depth)
        self.p += 1
        self.gap(True)
        tbl = MTable('inline')
        if self.t[self.p:self.p + 1] == '}':
            self.p += 1
            return tbl
        while True:
            k, kp = self.one_key()
            v = self.value(depth, True)
            if k in tbl.items:
                raise self.err(f'the key {k} is defined twice', kp)
            tbl.items[k] = v
            self.gap(True)
            c = self.t[self.p:self.p + 1]
            if c == '}':
                self.p += 1
                return tbl
            if c != ',':
                raise self.err('expected "," or "}"')
            self.p += 1
            self.gap(True)
            if self.t[self.p:self.p + 1] == '}':
                raise self.err('a trailing comma in an inline table')

    def walk(self, root: MTable, path: list[str], kp: int) -> MTable:
        node = root
        for k in path[:-1]:
            v = node.items.setdefault(k, MTable('implicit'))
            if isinstance(v, MArray) and v.aot:
                v = v.items[-1]
            if not isinstance(v, MTable) or v.how == 'inline':
                raise self.err(f'the header passes through the value {k}', kp)
            node = v
        return node

    def header(self, root: MTable, path: list[str], kp: int) -> MTable:
        node = self.walk(root, path, kp)
        v = node.items.setdefault(path[-1], MTable('implicit'))
        if not isinstance(v, MTable) or v.how != 'implicit':
            raise self.err(f'the table {".".join(path)} is defined twice', kp)
        v.how = 'header'
        return v

    def aot(self, root: MTable, path: list[str], kp: int) -> MTable:
        node = self.walk(root, path, kp)
        a = node.items.setdefault(path[-1], MArray(True))
        if not (isinstance(a, MArray) and a.aot):
            raise self.err(f'the array of tables {".".join(path)} names another value', kp)
        tb = MTable('header')
        a.items.append(tb)
        return tb

    def parse(self) -> MTable:
        if self.t.startswith('\ufeff'):
            raise self.err('a byte order mark')
        root = MTable('root')
        cur, curdepth = root, 1
        while True:
            self.ws()
            if self.p == self.n:
                return root
            c = self.t[self.p]
            if c == '#':
                self.comment()
                if self.p < self.n:
                    self.nl()
                continue
            if c in '\r\n':
                self.nl()
                continue
            kp = self.p
            if c == '[':
                many = self.t.startswith('[[', self.p)
                self.p += 2 if many else 1
                self.ws()
                path = self.keypath()
                self.ws()
                close = ']]' if many else ']'
                if not self.t.startswith(close, self.p):
                    raise self.err(f'expected "{close}"')
                self.p += len(close)
                cur = (self.aot if many else self.header)(root, path, kp)
                curdepth = 1 + len(path)
                self.track(curdepth)
                self.eol()
                continue
            k, kp = self.one_key()
            v = self.value(curdepth)
            if k in cur.items:
                raise self.err(f'the key {k} is defined twice', kp)
            cur.items[k] = v
            self.eol()


def m_parse(data: bytes) -> MTable:
    return MParser(utf8(data)).parse()


def m_py(v: MValue) -> object:
    if isinstance(v, MTable):
        return {k: m_py(x) for k, x in v.items.items()}
    if isinstance(v, MArray):
        return [m_py(x) for x in v.items]
    return v


# ---------------------------------------------------------------- J (contract U3's profile)
class JObj(list):
    """An object's members in text order (duplicates kept until J3's check)."""


def j_decode(data: bytes) -> Any:
    depth = deepest = 0
    instr = esc = False
    for b in data:
        if instr:
            if esc:
                esc = False
            elif b == 0x5c:
                esc = True
            elif b == 0x22:
                instr = False
        elif b == 0x22:
            instr = True
        elif b in (0x5b, 0x7b):
            depth += 1
            deepest = max(deepest, depth)
        elif b in (0x5d, 0x7d) and depth:
            depth -= 1
    if deepest > 32:
        raise Refuse('too large: more than 32 nested containers')

    def outside(_: str) -> Any:
        raise ValueError('outside J')

    def integer(s: str) -> int:
        if s == '-0' or abs(int(s)) > 2 ** 53 - 1:
            raise ValueError('outside J')
        return int(s)
    try:
        text = data.decode('utf-8')
        if text.startswith('\ufeff'):
            raise ValueError('a byte order mark')
        raw = json.loads(text, object_pairs_hook=JObj, parse_float=outside, parse_constant=outside, parse_int=integer)
    except ValueError:
        raise Refuse('malformed JSON') from None

    def strings(x: object) -> None:
        if isinstance(x, str):
            if any(0xD800 <= ord(ch) <= 0xDFFF for ch in x):
                raise Refuse('malformed JSON')
            if len(x.encode('utf-8')) > SCALAR:
                raise Refuse('too large: a string over 65536 bytes')
        elif isinstance(x, JObj):
            for k, v in x:
                strings(k)
                strings(v)
        elif isinstance(x, list):
            for v in x:
                strings(v)
    strings(raw)

    def plain(x: object) -> Any:
        if isinstance(x, JObj):
            keys = [k for k, _ in x]
            if len(keys) != len(set(keys)):
                raise Refuse('a duplicate key')
            return {k: plain(v) for k, v in x}
        if isinstance(x, list):
            return [plain(v) for v in x]
        return x
    return plain(raw)


# ---------------------------------------------------------------- L (lock graph)
type Key = Hashable
type Ident = tuple[str, str | None, str, object]   # package, version, class, facts


class Graph:
    def __init__(self, eco: str) -> None:
        self.eco = eco
        self.ids: dict[Key, Ident] = {}
        self.roots: set[Key] = set()
        self.edges: dict[Key, list[Key]] = collections.defaultdict(list)
        self.unresolved: list[tuple[str, str]] = []
        self.notes: collections.Counter[str] = collections.Counter()
        self.walked: tuple[set[Key], set[Key]] | None = None   # (reach, direct) when the format walks itself (uv)


type Row = tuple[str, str, str | None, str]   # ecosystem, package, resolved or range, class


def rows_of(g: Graph) -> dict[Row, bool]:
    """L5 + L7 + L8's merge: row → direct?"""
    if g.walked is None:
        direct: set[Key] = set()
        seen = set(g.roots)
        work = list(g.roots)
        for r in g.roots:
            direct.update(d for d in g.edges.get(r, ()) if d not in g.roots)
        while work:
            for d in g.edges.get(work.pop(), ()):
                if d not in seen:
                    seen.add(d)
                    work.append(d)
        reach = seen - g.roots
    else:
        reach, direct = g.walked
    rows: dict[Row, bool] = {}
    for k in reach:
        ident = g.ids.get(k)
        if ident is None or ident[2] == 'local':
            g.notes['local-outside-roots'] += ident is not None
            continue
        row = (g.eco, ident[0], ident[1], ident[2])
        rows[row] = rows.get(row, False) or k in direct
    g.notes['unreached'] += sum(1 for k in g.ids if k not in reach and k not in g.roots)
    for pkg, spec in g.unresolved:
        rows[(g.eco, pkg, spec, 'unresolved')] = True
    return rows


# ---------------------------------------------------------------- F1 pnpm-lock.yaml
SEMVER = re.compile(r'^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)(?:-((?:0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*)(?:\.(?:0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*))*))?(?:\+([0-9a-zA-Z-]+(?:\.[0-9a-zA-Z-]+)*))?$', re.ASCII)
SRI_ALG = {'sha1': 20, 'sha256': 32, 'sha384': 48, 'sha512': 64}


def sri_ok(s: str) -> bool:
    for tok in s.split(' '):
        alg, sep, b = tok.partition('-')
        if not sep or alg not in SRI_ALG:
            return False
        try:
            raw = base64.b64decode(b, validate=True)
        except ValueError:
            return False
        if len(raw) != SRI_ALG[alg] or base64.b64encode(raw).decode() != b:
            return False
    return True


def ystr(node: YNode | None, path: str) -> str:
    if isinstance(node, YScalar) and (node.style != 'plain' or not y_nonstring(node.text)):
        return node.text
    raise Refuse(f'{path} is no string')


def ybool(node: YNode | None, path: str) -> bool:
    if isinstance(node, YScalar) and node.style == 'plain' and node.text in ('true', 'false'):
        return node.text == 'true'
    raise Refuse(f'{path} is no boolean')


def yint(node: YNode | None, path: str) -> int:
    if isinstance(node, YScalar) and node.style == 'plain' and re.fullmatch(r'0|[1-9][0-9]*', node.text):
        return int(node.text)
    raise Refuse(f'{path} is no integer')


def ymap(node: YNode | None, path: str) -> list[tuple[str, YNode | None]]:
    if isinstance(node, YMap):
        return node.items
    raise Refuse(f'{path} is no mapping')


def members(items: list[tuple[str, YNode | None]], path: str, read: set[str], ign: set[str]) -> dict[str, YNode | None]:
    out: dict[str, YNode | None] = {}
    for k, v in items:
        if k in read:
            out[k] = v
        elif k not in ign:
            raise Refuse(f'unknown member {path}/{k}')
    return out


P_TOP_R = {'lockfileVersion', 'importers', 'packages', 'snapshots', 'settings'}
P_TOP_I = {'catalogs', 'overrides', 'packageExtensionsChecksum', 'pnpmfileChecksum',
           'untrackedPnpmfileReadPackageHook', 'ignoredOptionalDependencies', 'patchedDependencies', 'time'}
P_IMP_R = ('dependencies', 'devDependencies', 'optionalDependencies')
P_BOOT_R = ('configDependencies', 'packageManagerDependencies')
P_IMP_I = {'dependenciesMeta', 'publishDirectory'}
P_PKG_R = {'resolution', 'version', 'name'}
P_PKG_I = {'engines', 'cpu', 'os', 'libc', 'deprecated', 'hasBin', 'peerDependencies', 'peerDependenciesMeta',
           'bundledDependencies', 'prepare', 'specifiers'}
P_SNAP_R = ('dependencies', 'optionalDependencies')
P_SNAP_I = {'transitivePeerDependencies', 'optional', 'id', 'patched'}


NAMED_REG = re.compile(r'([A-Za-z0-9][A-Za-z0-9._-]*):(.+)')


def pnpm_link(importer: str, p: str) -> str | None:
    """N6: an importer's 'link:<p>' = normalize(<importer>/<p>), lock-relative; None = outside the lock's directory."""
    if p.startswith('/'):
        return None
    out: list[str] = []
    for c in ([] if importer == '.' else importer.split('/')) + p.split('/'):
        if c in ('', '.'):
            continue
        if c == '..':
            if not out:
                return None
            out.pop()
        else:
            out.append(c)
    return '/'.join(out) or '.'


def split_pkg_key(key: str) -> tuple[str, str] | None:
    at_ = key.find('@', 1)
    if at_ <= 0 or at_ == len(key) - 1:
        return None
    name = key[:at_]
    if name.startswith('@'):
        scope, sl, n = name[1:].partition('/')
        if not (sl and scope and n) or '/' in n:
            return None
    elif '/' in name:
        return None
    return name, key[at_ + 1:]


def strip_groups(key: str) -> tuple[str | None, list[str]]:
    groups: list[str] = []
    while key.endswith(')'):
        depth, cut = 0, -1
        for i in range(len(key) - 1, -1, -1):
            if key[i] == ')':
                depth += 1
            elif key[i] == '(':
                depth -= 1
                if depth == 0:
                    cut = i
                    break
        if cut < 0:
            return None, groups
        groups.append(key[cut + 1:-1])
        key = key[:cut]
    return key, groups[::-1]


def ref_key(alias: str, ref: str) -> str | None:
    if ref.startswith('link:'):
        return None
    if ref.startswith('@'):
        return ref
    a, c, b = ref.find('@'), ref.find(':'), ref.find('(')
    if a != -1 and (c == -1 or a < c) and (b == -1 or a < b):
        return ref
    return alias + '@' + ref


def pnpm_resolution(res: dict[str, YNode | None], rp: str, v: str, exact: bool, g: Graph) -> tuple[str, str | None]:
    if 'type' in res:
        ty = ystr(res['type'], rp + '/type')
        ms = set(res)
        if ty == 'directory':
            want(ms == {'type', 'directory'}, f'{rp}: members outside the form')
            ystr(res['directory'], rp + '/directory')
            return 'local', None
        if ty == 'git':
            want({'type', 'repo', 'commit'} <= ms <= {'type', 'repo', 'commit', 'path'}, f'{rp}: members outside the form')
            for k in ms - {'type'}:
                ystr(res[k], f'{rp}/{k}')
            return 'git', None
        if ty == 'variations':
            want(ms == {'type', 'variants'}, f'{rp}: members outside the form')
            return 'runtime', None
        raise Refuse(f'unsupported resolution type {ty}')
    want(set(res) - {'gitHosted', 'path', 'revision'} in ({'integrity'}, {'tarball'}, {'integrity', 'tarball'}),
         f'{rp}: an unsupported resolution form {sorted(res)}')
    g.notes['pnpm.resolution:' + '+'.join(sorted(res))] += 1
    facts = None
    if 'integrity' in res:
        facts = ystr(res['integrity'], rp + '/integrity')
        want(sri_ok(facts), f'{rp}/integrity is no SRI')
    for k in ('tarball', 'path'):
        if k in res:
            ystr(res[k], f'{rp}/{k}')
    if exact:
        cls = 'registry'
    elif v.startswith(('http://', 'https://')):
        cls = 'url'
    elif v.startswith('file:'):
        cls = 'file'
    else:
        raise Refuse(f'{rp}: an unsupported version form {v}')
    if 'gitHosted' in res and ybool(res['gitHosted'], rp + '/gitHosted'):
        cls = 'git'
    if 'revision' in res and yint(res['revision'], rp + '/revision') > 0:
        cls = 'patched'
    return cls, facts


def pnpm_doc(doc: YMap, boot: bool, g: Graph) -> None:
    lv = next((v for k, v in doc.items if k == 'lockfileVersion'), None)
    want(lv is not None, 'missing member /lockfileVersion')
    if not (isinstance(lv, YScalar) and lv.style != 'plain' and lv.text == '9.0'):
        raise Refuse(f'unsupported lockfileVersion {lv.text if isinstance(lv, YScalar) else "<collection>"}')
    top = members(doc.items, '', P_TOP_R, P_TOP_I)
    target = None
    if 'settings' in top:
        sets = dict(ymap(top['settings'], '/settings'))
        if 'integrityTarget' in sets:
            target = ystr(sets['integrityTarget'], '/settings/integrityTarget')
    imps = ymap(top['importers'], '/importers') if 'importers' in top else []
    pkgs = ymap(top['packages'], '/packages') if 'packages' in top else []
    snaps = ymap(top['snapshots'], '/snapshots') if 'snapshots' in top else []
    if boot:
        want([k for k, _ in imps] == ['.'] and all(k in P_BOOT_R for k, _ in ymap(imps[0][1], '/importers/.')),
             'the first of two documents is no boot document')
    pk: dict[str, Ident] = {}
    for key, ent in pkgs:
        path = f'/packages/{key}'
        sp = split_pkg_key(key)
        if sp is None:
            raise Refuse(f'{path}: the key is no <name>@<version>')
        name, v = sp
        e = members(ymap(ent, path), path, P_PKG_R, P_PKG_I)
        want('resolution' in e, f'{path}: missing member resolution')
        res = dict(ymap(e['resolution'], path + '/resolution'))
        nr = NAMED_REG.fullmatch(v)
        if 'type' not in res and nr is not None and nr.group(1) != 'file' and SEMVER.fullmatch(nr.group(2)):
            raise Refuse(f'{path}: a package from a named registry')
        ver = ystr(e['version'], path + '/version') if 'version' in e else None
        want(ver != '', f'{path}/version is empty')
        if 'name' in e:
            want(ystr(e['name'], path + '/name') == name, f'{path}/name differs from the key')
        exact = bool(SEMVER.fullmatch(v))
        want(exact or ver is not None, f'{path}: version required')
        cls, facts = pnpm_resolution(res, path + '/resolution', v, exact, g)
        if target is not None and facts is not None:
            g.notes['pnpm.integrity-target:' + target] += 1
            facts = None
        pk[key] = (name, v if exact else ver, cls, facts)
    snapkeys = {k for k, _ in snaps}
    has_snap: set[str] = set()
    edges: list[tuple[tuple[str, str], str, str, str]] = []
    for key, ent in snaps:
        path = f'/snapshots/{key}'
        base, groups = strip_groups(key)
        if base is None or base not in pk:
            raise Refuse(f'{path}: no packages entry {base}')
        has_snap.add(base)
        name, ver, cls, facts = pk[base]
        if cls != 'local' and any(gr.startswith('patch_hash=') for gr in groups):   # L2 + L3: a local tree stays a root
            cls = 'patched'
        g.ids[('s', key)] = (name, ver, cls, facts)
        if cls == 'local':
            g.roots.add(('s', key))
        e = members(ymap(ent, path), path, set(P_SNAP_R), P_SNAP_I)
        for grp in P_SNAP_R:
            for alias, ref in ymap(e[grp], f'{path}/{grp}') if grp in e else []:
                edges.append((('s', key), alias, ystr(ref, f'{path}/{grp}/{alias}'), f'{path}/{grp}/{alias}'))
    missing = [k for k in pk if k not in has_snap]
    want(not missing, f'/packages/{missing[0] if missing else ""}: no snapshot')
    groups = P_BOOT_R if boot else P_IMP_R
    for iid, imp in imps:
        path = f'/importers/{iid}'
        want(iid == '.' or (not iid.startswith('/') and all(c not in ('', '.') for c in iid.split('/'))), f'{path}: an importer id outside the form')
        g.roots.add(('i', iid))
        e = members(ymap(imp, path), path, set(groups), P_IMP_I)
        for grp in groups:
            for alias, spec in ymap(e[grp], f'{path}/{grp}') if grp in e else []:
                sp = f'{path}/{grp}/{alias}'
                d = members(ymap(spec, sp), sp, {'specifier', 'version'}, set())
                want(set(d) == {'specifier', 'version'}, f'{sp}: specifier + version required')
                ystr(d['specifier'], sp + '/specifier')
                edges.append((('i', iid), alias, ystr(d['version'], sp + '/version'), sp))
    imp_ids = {iid for iid, _ in imps}
    for src, alias, ref, path in edges:
        k = ref_key(alias, ref)
        if k is None:
            t = pnpm_link(src[1], ref[5:]) if src[0] == 'i' else None
            if t is not None and t in imp_ids:
                g.edges[src].append(('i', t))
                g.notes['pnpm.link:importer'] += 1
            else:
                g.notes['pnpm.link:terminal'] += 1
            continue
        want(k in snapkeys, f'dangling reference {ref} at {path}')
        g.edges[src].append(('s', k))


def f_pnpm(data: bytes) -> Graph:
    docs = y_stream(data)
    g = Graph('npm')
    if len(docs) == 2:
        pnpm_doc(docs[0], True, Graph('npm'))
        g.notes['pnpm.boot-document'] += 1
    pnpm_doc(docs[-1], False, g)
    return g


# ---------------------------------------------------------------- F2 package-lock.json
N_ENT_R = {'version', 'resolved', 'integrity', 'link', 'name', 'dependencies', 'optionalDependencies', 'peerDependencies',
           'peerDependenciesMeta', 'devDependencies', 'inBundle', 'dev', 'optional', 'devOptional', 'peer', 'extraneous'}
N_ENT_I = {'license', 'engines', 'bin', 'funding', 'cpu', 'os', 'libc', 'deprecated', 'hasInstallScript', 'hasShrinkwrap',
           'workspaces', 'bundleDependencies', 'bundledDependencies', 'acceptDependencies'}
N_BOOL = ('link', 'inBundle', 'dev', 'optional', 'devOptional', 'peer', 'extraneous')
N_STR = ('version', 'resolved', 'integrity', 'name')
N_MAPS = ('dependencies', 'optionalDependencies', 'peerDependencies', 'devDependencies')


def npm_comp_ok(c: str) -> bool:
    return c not in ('', '.', '..', 'node_modules')


def npm_name_ok(n: str) -> bool:
    """P5: a declared name = one package name, <n> or @<s>/<n>."""
    if n.startswith('@'):
        scope, sl, rest = n[1:].partition('/')
        return bool(sl) and npm_comp_ok(scope) and npm_comp_ok(rest) and '/' not in rest
    return '/' not in n and npm_comp_ok(n)


def npm_key(key: str) -> tuple[str, list[str]]:
    """'' | ('local', []) | ('install', names): P2."""
    if key == '':
        return 'root', []
    comps = key.split('/')
    bad = f'/packages/{key}: a key outside the form'
    if 'node_modules' not in comps:
        want(all(npm_comp_ok(c) for c in comps), bad)
        return 'local', []
    i = comps.index('node_modules')
    want(all(npm_comp_ok(c) for c in comps[:i]), bad)
    rest, names = comps[i:], []
    while rest:
        want(rest[0] == 'node_modules' and len(rest) >= 2, bad)
        if rest[1].startswith('@'):
            want(len(rest) >= 3 and len(rest[1]) > 1 and npm_comp_ok(rest[1]) and npm_comp_ok(rest[2]) and not rest[2].startswith('@'), bad)
            names.append(rest[1] + '/' + rest[2])
            rest = rest[3:]
        else:
            want(npm_comp_ok(rest[1]), bad)
            names.append(rest[1])
            rest = rest[2:]
    return 'install', names


def npm_registry_spec(spec: str) -> bool:
    if spec.startswith('npm:'):
        return True
    if re.match(r'^[a-zA-Z][a-zA-Z0-9+.-]*:', spec) or spec.startswith(('.', '/', '~/')):
        return False
    return not ('/' in spec and not spec.startswith('@'))


def npm_entry_types(path: str, ent: dict[str, Any]) -> None:
    for m, x in ent.items():
        if m not in N_ENT_R and m not in N_ENT_I:
            raise Refuse(f'unknown member {path}/{m}')
        if m in N_BOOL:
            want(type(x) is bool, f'{path}/{m} is no boolean')
        elif m in N_STR:
            want(isinstance(x, str), f'{path}/{m} is no string')
            want(m != 'version' or x != '', f'{path}/version is empty')
            want(m != 'integrity' or sri_ok(x), f'{path}/integrity is no SRI')
        elif m in N_MAPS:
            want(isinstance(x, dict) and all(isinstance(s, str) for s in x.values()), f'{path}/{m} is no map of strings')
            for n in x:
                want(npm_name_ok(n), f'{path}/{m}/{n}: no package name')
        elif m == 'peerDependenciesMeta':
            want(isinstance(x, dict) and all(isinstance(s, dict) and set(s) <= {'optional'} and all(type(b) is bool for b in s.values())
                                             for s in x.values()), f'{path}/{m} outside the form')


def f_npm(data: bytes) -> Graph:
    v = j_decode(data)
    want(isinstance(v, dict), 'the document is no object')
    want('lockfileVersion' in v, 'missing member /lockfileVersion')
    lv = v['lockfileVersion']
    if not (type(lv) is int and lv in (2, 3)):
        raise Refuse(f'unsupported lockfileVersion {json.dumps(lv)}')
    for k in v:
        if k not in ('lockfileVersion', 'packages', 'name', 'version', 'requires', 'dependencies') or (lv == 3 and k == 'dependencies'):
            raise Refuse(f'unknown member /{k}')
    want(isinstance(v.get('packages'), dict), 'missing member /packages')
    pk: dict[str, Any] = v['packages']
    g = Graph('npm')
    if not pk:
        return g
    want('' in pk, '/packages: no root entry ""')
    kinds = {key: npm_key(key) for key in pk}
    for key, ent in pk.items():
        want(isinstance(ent, dict), f'/packages/{key} is no object')
        npm_entry_types(f'/packages/{key}', ent)
    link_of: dict[str, str] = {}
    g.roots.add('')
    g.roots.update(k for k in pk if kinds[k][0] == 'local')
    for key, ent in pk.items():
        kind, names = kinds[key]
        path = f'/packages/{key}'
        if kind == 'local':
            g.ids[key] = (ent.get('name', key), ent.get('version'), 'local', None)
        if kind != 'install':
            continue
        r = ent.get('resolved')
        if ent.get('link'):
            want(isinstance(r, str) and r in pk and kinds[r][0] == 'local', f'{path}: a link whose target is no local entry')
            link_of[key] = r
            continue
        want('version' in ent, f'{path}: version required')
        if ent.get('inBundle'):
            cls = 'bundled'
        elif r is None or r.startswith('https://registry.npmjs.org/'):
            cls = 'registry'
        elif r.startswith(('http://', 'https://')):
            cls = 'url'
        elif r.startswith('file:'):
            cls = 'file'
        elif r.startswith(('git+', 'git:', 'github:')):
            cls = 'git'
        else:
            raise Refuse(f'{path}: an unsupported resolved {r}')
        integ = ent.get('integrity')
        g.ids[key] = (ent.get('name', names[-1]), ent['version'], cls, integ)

    def parent(loc: str) -> str:
        comps = loc.split('/')
        if 'node_modules' in comps:
            i = len(comps) - 1 - comps[::-1].index('node_modules')
            return '/'.join(comps[:i])
        for i in range(len(comps) - 1, 0, -1):
            if '/'.join(comps[:i]) in pk:
                return '/'.join(comps[:i])
        return ''

    def resolve(loc: str, n: str) -> str | None:
        while True:
            k = (loc + '/' if loc else '') + 'node_modules/' + n
            if k in pk:
                return link_of.get(k, k)
            if loc == '':
                return None
            loc = parent(loc)
    for key, ent in pk.items():
        isroot = key in g.roots
        rootmiss: dict[str, str] = {}
        optional = set(ent.get('optionalDependencies') or {})
        for grp in N_MAPS[:3] + (('devDependencies',) if isroot else ()):
            for n, spec in (ent.get(grp) or {}).items():
                if grp == 'dependencies' and n in optional:
                    g.notes['npm.optional-overrides-prod'] += 1
                    continue
                t = resolve(key, n)
                if t is not None:
                    g.edges[key].append(t)
                elif grp == 'optionalDependencies':
                    g.notes['npm.miss:optional' + (':root' if isroot else '')] += 1
                elif grp == 'peerDependencies':
                    opt = ((ent.get('peerDependenciesMeta') or {}).get(n) or {}).get('optional', False)
                    g.notes['npm.miss:peer-' + ('optional' if opt else 'required') + (':root' if isroot else '')] += 1
                elif not isroot:
                    raise Refuse(f'unresolved dependency {n} of {key}')
                else:
                    want(npm_registry_spec(spec), f'unresolved dependency {n} of {key or chr(34) * 2}: a non-registry spec {spec}')
                    want(rootmiss.get(n, spec) == spec, f'{n}: two root groups with different specs and no install')
                    rootmiss[n] = spec
        g.unresolved += rootmiss.items()
    return g


# ---------------------------------------------------------------- F3 Cargo.lock
def mtab(v: object, path: str) -> dict[str, MValue]:
    if isinstance(v, MTable):
        return v.items
    raise Refuse(f'{path} is no table')


def mstr(v: object, path: str) -> str:
    if isinstance(v, str):
        return v
    raise Refuse(f'{path} is no string')


def marr(v: object, path: str) -> list[MValue]:
    if isinstance(v, MArray):
        return v.items
    raise Refuse(f'{path} is no array')


HEX64 = re.compile(r'[0-9a-f]{64}')
C_PKG = {'name', 'version', 'source', 'checksum', 'dependencies'}


def cargo_pkg(p: MValue, path: str) -> tuple[str, str, str | None, str | None, list[str], str]:
    t = mtab(p, path)
    for k in t:
        if k not in C_PKG:
            raise Refuse(f'unknown member {path}/{k}')
    want('name' in t and 'version' in t, f'{path}: name + version required')
    src = mstr(t['source'], path + '/source') if 'source' in t else None
    ck = mstr(t['checksum'], path + '/checksum') if 'checksum' in t else None
    want(ck is None or HEX64.fullmatch(ck), f'{path}/checksum is no SHA-256')
    deps = [mstr(d, path + '/dependencies') for d in marr(t['dependencies'], path + '/dependencies')] if 'dependencies' in t else []
    if src is None:
        cls = 'local'
    elif src.startswith(('registry+', 'sparse+')):
        cls = 'registry'
    elif src.startswith('git+') and '#' in src:
        cls = 'git'
    else:
        raise Refuse(f'{path}: an unsupported source {src}')
    ver = mstr(t['version'], path + '/version')
    want(ver != '', f'{path}/version is empty')
    return mstr(t['name'], path + '/name'), ver, src, ck, deps, cls


def f_cargo(data: bytes) -> Graph:
    doc = m_parse(data).items
    if 'version' not in doc:
        raise Refuse('unsupported Cargo.lock version: v1/v2')
    if not (type(doc['version']) is int and doc['version'] in (3, 4)):
        raise Refuse(f'unsupported version {doc["version"]}')
    for k in doc:
        if k not in ('version', 'package', 'patch', 'metadata'):
            raise Refuse(f'unknown member /{k}')
    for k, x in mtab(doc['metadata'], '/metadata').items() if 'metadata' in doc else []:
        mstr(x, '/metadata/' + k)
    if 'patch' in doc:
        pt = mtab(doc['patch'], '/patch')
        want(set(pt) <= {'unused'}, 'unknown member under /patch')
        for i, u in enumerate(marr(pt['unused'], '/patch/unused') if 'unused' in pt else []):
            cargo_pkg(u, f'/patch/unused/{i}')
    pkgs = [cargo_pkg(p, f'/package/{i}') for i, p in enumerate(marr(doc['package'], '/package'))] if 'package' in doc else []
    g = Graph('crates')
    byname: dict[str, list[tuple[str, str, str | None]]] = collections.defaultdict(list)
    for name, ver, src, ck, _, cls in pkgs:
        want((name, ver, src) not in g.ids, f'a repeated package {name} {ver}')
        g.ids[(name, ver, src)] = (name, ver, cls, ck)
        byname[name].append((name, ver, src))
        if cls == 'local':
            g.roots.add((name, ver, src))

    def bare(s: str | None) -> str | None:
        return s.split('#', 1)[0] if s is not None and s.startswith('git+') else s
    for name, ver, src, _, deps, _ in pkgs:
        for e in deps:
            parts = e.split(' ', 2)
            want(all(parts) and (len(parts) < 3 or (parts[2].startswith('(') and parts[2].endswith(')'))), f'a malformed dependency {e} of {name}')
            c = byname.get(parts[0], [])
            if len(parts) == 1:
                # C5 (Cargo's lookup_id): no version given ⇒ the name's packages share one version
                want(c, f'dangling dependency {e} of {name}')
                want(len({k[1] for k in c}) == 1, f'ambiguous dependency {e} of {name}')
            else:
                c = [k for k in c if k[1] == parts[1]]
            if len(parts) == 3:
                c = [k for k in c if bare(k[2]) == bare(parts[2][1:-1])]
                want(len(c) == 1, f'{"ambiguous" if c else "dangling"} dependency {e} of {name}')
            else:
                want(c, f'dangling dependency {e} of {name}')
                if len(c) > 1:
                    c = [k for k in c if k[2] is None]
                    want(len(c) == 1, f'ambiguous dependency {e} of {name}')
                    g.notes['cargo.path-twin'] += 1
            g.edges[(name, ver, src)].append(c[0])
    return g


# ---------------------------------------------------------------- F4 uv.lock
U_TOP_R = {'version', 'revision', 'requires-python', 'manifest', 'package'}
U_TOP_I = {'resolution-markers', 'supported-markers', 'required-markers', 'conflicts', 'options'}
U_MAN_R = {'members', 'requirements', 'dependency-groups'}
U_MAN_I = {'constraints', 'overrides', 'excludes', 'build-constraints', 'dependency-metadata', 'default-groups', 'group-requires-python'}
U_PKG_R = {'name', 'version', 'source', 'dependencies', 'optional-dependencies', 'dev-dependencies', 'sdist', 'wheels'}
U_PKG_I = {'resolution-markers', 'metadata', 'default-groups', 'group-requires-python'}
U_SRC = {'registry': 'registry', 'url': 'url', 'path': 'file', 'git': 'git', 'directory': 'local', 'editable': 'local', 'virtual': 'local'}
U_HASH = {'md5': 32, 'sha256': 64, 'sha384': 96, 'sha512': 128}
PEP503 = re.compile(r'[a-z0-9]+(?:-[a-z0-9]+)*')
type UKey = tuple[str, str | None, tuple[tuple[str, MValue], ...]]
type UEdge = tuple[str, str | None, tuple[tuple[str, MValue], ...] | None, list[str]]


def uv_hash(h: str, path: str) -> tuple[str, str]:
    alg, sep, hx = h.partition(':')
    want(sep and alg in U_HASH and len(hx) == U_HASH[alg] and re.fullmatch('[0-9a-f]+', hx), f'{path} outside the hash form')
    return alg, hx


def uv_source(v: MValue, path: str) -> tuple[str, tuple[tuple[str, MValue], ...]]:
    t = mtab(v, path)
    kinds = [k for k in t if k in U_SRC]
    want(len(kinds) == 1, f'{path}: exactly one source kind')
    extra = set(t) - {kinds[0]}
    want(extra <= ({'subdirectory'} if kinds[0] in ('url', 'git') else set()), f'{path}: unknown member {sorted(extra)}')
    for m in t:
        mstr(t[m], f'{path}/{m}')
    return kinds[0], tuple(sorted(t.items()))


def uv_edge(e: MValue, path: str) -> UEdge:
    t = mtab(e, path)
    for k in t:
        if k not in ('name', 'version', 'source', 'marker', 'extra'):
            raise Refuse(f'unknown member {path}/{k}')
    want('name' in t, f'{path}: name required')
    if 'marker' in t:
        mstr(t['marker'], path + '/marker')
    return (mstr(t['name'], path + '/name'),
            mstr(t['version'], path + '/version') if 'version' in t else None,
            uv_source(t['source'], path + '/source')[1] if 'source' in t else None,
            [mstr(x, path + '/extra') for x in marr(t['extra'], path + '/extra')] if 'extra' in t else [])


def uv_archives(t: dict[str, MValue], path: str, g: Graph) -> tuple[object, ...]:
    hashes: list[object] = []
    tables = ([('sdist', t['sdist'], {'url', 'path', 'hash', 'size', 'upload-time'})] if 'sdist' in t else []) + \
        [(f'wheels/{j}', w, {'url', 'path', 'filename', 'hash', 'size', 'upload-time'}) for j, w in enumerate(marr(t['wheels'], path + '/wheels') if 'wheels' in t else [])]
    for sub, v, allowed in tables:
        a = mtab(v, f'{path}/{sub}')
        want(set(a) <= allowed, f'{path}/{sub}: unknown member')
        for m, x in a.items():
            if m == 'size':
                want(type(x) is int and x >= 0, f'{path}/{sub}/size is no size')
            else:
                mstr(x, f'{path}/{sub}/{m}')
        g.notes['uv.archive:' + '+'.join(sorted(a))] += 1
        hashes.append(uv_hash(mstr(a['hash'], f'{path}/{sub}/hash'), f'{path}/{sub}/hash') if 'hash' in a else None)
    return tuple(hashes)


def f_uv(data: bytes) -> Graph:
    doc = m_parse(data).items
    want(type(doc.get('version')) is int and doc.get('version') == 1, f'unsupported version {doc.get("version")}')
    rv = doc.get('revision')
    if not (type(rv) is int and rv in (3, 4, 5)):
        raise Refuse(f'unsupported revision {"(absent)" if rv is None else rv}')
    for k in doc:
        if k == 'requires-preview-features':
            raise Refuse('/requires-preview-features: uv preview features')
        if k not in U_TOP_R and k not in U_TOP_I:
            raise Refuse(f'unknown member /{k}')
    want('requires-python' in doc, 'missing member /requires-python')
    mstr(doc['requires-python'], '/requires-python')
    man = mtab(doc['manifest'], '/manifest') if 'manifest' in doc else {}
    for k in man:
        if k not in U_MAN_R and k not in U_MAN_I:
            raise Refuse(f'unknown member /manifest/{k}')
    mem = [mstr(x, '/manifest/members') for x in marr(man['members'], '/manifest/members')] if 'members' in man else []
    declared = bool(marr(man['requirements'], '/manifest/requirements')) if 'requirements' in man else False
    groups = [marr(x, '/manifest/dependency-groups') for x in mtab(man['dependency-groups'], '/manifest/dependency-groups').values()] if 'dependency-groups' in man else []
    declared |= any(groups)
    g = Graph('pypi')
    pkgs: list[tuple[UKey, str, dict[str, MValue], list[UEdge], dict[tuple[str, str], list[UEdge]]]] = []
    for i, p in enumerate(marr(doc['package'], '/package') if 'package' in doc else []):
        path = f'/package/{i}'
        t = mtab(p, path)
        for k in t:
            if k not in U_PKG_R and k not in U_PKG_I:
                raise Refuse(f'unknown member {path}/{k}')
        want('name' in t and 'source' in t, f'{path}: name + source required')
        name = mstr(t['name'], path + '/name')
        want(PEP503.fullmatch(name), f'{path}/name is no normalized name')
        kind, src = uv_source(t['source'], path + '/source')
        ver = mstr(t['version'], path + '/version') if 'version' in t else None
        want(ver != '', f'{path}/version is empty')
        want(ver is not None or U_SRC[kind] == 'local', f'{path}: version required')
        base = [uv_edge(e, f'{path}/dependencies/{j}') for j, e in enumerate(marr(t['dependencies'], path + '/dependencies'))] if 'dependencies' in t else []
        opt = {(grp, gn): [uv_edge(e, f'{path}/{grp}/{gn}/{j}') for j, e in enumerate(marr(es, f'{path}/{grp}/{gn}'))]
               for grp in ('optional-dependencies', 'dev-dependencies') if grp in t for gn, es in mtab(t[grp], f'{path}/{grp}').items()}
        key: UKey = (name, ver, src)
        want(key not in g.ids, f'a repeated package {name} {ver}')
        g.ids[key] = (name, ver, U_SRC[kind], uv_archives(t, path, g))
        pkgs.append((key, kind, mtab(t['source'], path), base, opt))
    byname: dict[str, list[UKey]] = collections.defaultdict(list)
    for key, *_ in pkgs:
        byname[key[0]].append(key)

    def resolve(e: UEdge, path: str) -> UKey:
        n, v, s, _ = e
        c = byname.get(n, [])
        if len(c) == 1:
            want((v is None or v == c[0][1]) and (s is None or s == c[0][2]), f'dangling dependency {n} of {path}')
            return c[0]
        want(c, f'dangling dependency {n} of {path}')
        want(s is not None, f'ambiguous dependency {n} of {path}')
        m = [k for k in c if k[1] == v and k[2] == s]
        want(len(m) == 1, f'dangling dependency {n} of {path}')
        if v is None:
            g.notes['uv.versionless-edge'] += 1
        return m[0]
    edges = {key: ([(resolve(e, key[0]), e[3]) for e in base], {gk: [(resolve(e, key[0]), e[3]) for e in es] for gk, es in opt.items()})
             for key, _, _, base, opt in pkgs}
    if mem:
        for n in mem:
            want(len([k for k, kind, *_ in pkgs if k[0] == n and U_SRC[kind] == 'local']) == 1, f'member {n}: no single local package')
    else:
        dot = [k for k, kind, src, *_ in pkgs if kind in ('editable', 'virtual') and src[kind] == '.']
        if not dot:
            raise Refuse('projectless uv.lock' if declared else 'no project root')
        want(len(dot) == 1, 'several project roots')
    roots = [k for k, kind, *_ in pkgs if U_SRC[kind] == 'local']
    g.roots.update(roots)
    state: dict[UKey, frozenset[str]] = {}
    work: list[UKey] = []
    direct: set[Key] = set()

    def push(k: UKey, extras: list[str]) -> None:
        new = state.get(k, frozenset()) | frozenset(extras)
        if k not in state or new != state[k]:
            state[k] = new
            work.append(k)
    for r in roots:
        b, o = edges[r]
        for es in [b, *o.values()]:
            for t, ex in es:
                if t not in g.roots:
                    direct.add(t)
                push(t, ex)
    while work:
        k = work.pop()
        b, o = edges[k]
        for es in [b] + [o.get(('optional-dependencies', x), []) for x in state[k]]:
            for t, ex in es:
                push(t, ex)
    reach: set[Key] = {k for k in state if k not in g.roots}
    g.walked = (reach, direct)
    names = collections.Counter(k[0] for k in state if k not in g.roots)
    g.notes['uv.alternatives'] += sum(1 for c in names.values() if c > 1)
    return g


# ---------------------------------------------------------------- F5 lake-manifest.json
LEAN_ID = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*")


def lean_name(s: object) -> list[str] | None:
    """V3's owned subset of Lean's name text: ASCII identifiers + «…» components (the shipped reader: the state machine nameGo)."""
    if not isinstance(s, str):
        return None
    comps: list[str] = []
    i = 0
    while True:
        if s.startswith('«', i):
            j = s.find('»', i + 1)
            if j <= i + 1 or any(ord(ch) < 0x20 or 0x7f <= ord(ch) <= 0x9f for ch in s[i + 1:j]):
                return None
            comps.append(s[i + 1:j])
            i = j + 1
        else:
            m = LEAN_ID.match(s, i)
            if m is None:
                return None
            comps.append(m.group())
            i = m.end()
        if i == len(s):
            return comps
        if s[i] != '.':
            return None
        i += 1


def f_lake(data: bytes) -> Graph:
    v = j_decode(data)
    want(isinstance(v, dict), 'the document is no object')
    ver = v.get('version')
    if ver not in ('1.1.0', '1.2.0', '1.3.0'):
        raise Refuse(f'unsupported version {json.dumps(ver)}')
    for k in v:
        if k not in ('version', 'packages', 'name', 'lakeDir', 'packagesDir', 'fixedToolchain'):
            raise Refuse(f'unknown member /{k}')
    for k in ('packages', 'name', 'lakeDir'):
        want(k in v, f'missing member /{k}')
    want(isinstance(v['lakeDir'], str), '/lakeDir is no string')
    want(v.get('packagesDir') is None or isinstance(v['packagesDir'], str), '/packagesDir outside the form')
    want('fixedToolchain' not in v or (ver != '1.1.0' and type(v['fixedToolchain']) is bool), '/fixedToolchain outside the form')
    want(lean_name(v['name']) is not None, '/name is no Lean name')
    want(isinstance(v['packages'], list), '/packages is no array')
    g = Graph('lake')
    direct: set[Key] = set()
    for i, e in enumerate(v['packages']):
        path = f'/packages/{i}'
        want(isinstance(e, dict), f'{path} is no object')
        if e.get('type') == 'git':
            req, opt = {'type', 'url', 'rev', 'name', 'inherited'}, {'inputRev', 'subDir', 'manifestFile', 'scope', 'configFile'}
        elif e.get('type') == 'path':
            req, opt = {'type', 'dir', 'name', 'inherited'}, {'scope', 'configFile', 'manifestFile'} | ({'copy'} if ver == '1.3.0' else set())
        else:
            raise Refuse(f'{path}: unsupported type {json.dumps(e.get("type"))}')
        want(req <= set(e) <= req | opt, f'{path}: members outside the form')
        comps = lean_name(e['name'])
        if comps is None:
            raise Refuse(f'{path}/name is no Lean name')
        pkg = '.'.join(comps)
        key = tuple(comps)
        want(key not in g.ids and key not in g.roots, f'{path}: a repeated name')
        want(type(e['inherited']) is bool, f'{path}/inherited is no boolean')
        for m in ('url', 'dir', 'configFile', 'scope'):
            want(m not in e or isinstance(e[m], str), f'{path}/{m} is no string')
        for m in ('inputRev', 'subDir', 'manifestFile'):
            want(m not in e or e[m] is None or isinstance(e[m], str), f'{path}/{m} outside the form')
        want('copy' not in e or type(e['copy']) is bool, f'{path}/copy is no boolean')
        if e['type'] == 'git':
            want(isinstance(e['rev'], str) and re.fullmatch('[0-9a-f]{40}', e['rev']), f'{path}/rev is no commit')
            g.ids[key] = (pkg, e['rev'], 'git', None)
            if not e['inherited']:
                direct.add(key)
        else:
            g.roots.add(key)
    g.walked = (set(g.ids), direct)
    return g


FORMATS: dict[str, Callable[[bytes], Graph]] = {'pnpm': f_pnpm, 'npm': f_npm, 'cargo': f_cargo, 'uv': f_uv, 'lake': f_lake}


# ---------------------------------------------------------------- the trees against the reference parsers
def y_diff(mine: YNode | None, theirs: object, path: str, yaml: Any) -> str | None:
    if isinstance(mine, YMap):
        if not isinstance(theirs, dict) or len(theirs) != len(mine.items):
            return f'{path}: mapping vs {type(theirs).__name__}'
        for (mk, mv), (tk, tv) in zip(mine.items, theirs.items(), strict=True):
            if not (mk == tk if isinstance(tk, str) else yaml.safe_load(mk) == tk):
                return f'{path}: key {mk!r} vs {tk!r}'
            d = y_diff(mv, tv, f'{path}/{mk}', yaml)
            if d:
                return d
        return None
    if isinstance(mine, YSeq):
        if not isinstance(theirs, list) or len(theirs) != len(mine.items):
            return f'{path}: sequence vs {type(theirs).__name__}'
        for i, (a, b) in enumerate(zip(mine.items, theirs, strict=True)):
            d = y_diff(a, b, f'{path}/{i}', yaml)
            if d:
                return d
        return None
    assert isinstance(mine, YScalar)
    same = mine.text == theirs if isinstance(theirs, str) else (mine.style == 'plain' and yaml.safe_load(mine.text) == theirs)
    return None if same else f'{path}: {mine.style} {mine.text!r} vs {theirs!r}'


def py_eq(a: object, b: object) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict) and isinstance(b, dict):
        return a.keys() == b.keys() and all(py_eq(a[k], b[k]) for k in a)
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(py_eq(x, y) for x, y in zip(a, b, strict=True))
    return a == b


def tree_check(fmt: str, data: bytes) -> str:
    text = data.decode('utf-8')
    if fmt == 'pnpm':
        yaml = importlib.import_module('yaml')
        theirs = list(yaml.load_all(text, Loader=getattr(yaml, 'CSafeLoader', yaml.SafeLoader)))
        mine = y_stream(data)
        if len(theirs) != len(mine):
            return f'DIFF documents {len(mine)} vs {len(theirs)}'
        diffs = [d for a, b in zip(mine, theirs, strict=True) if (d := y_diff(a, b, '', yaml))]
        return 'DIFF ' + diffs[0] if diffs else 'EQUAL PyYAML'
    if fmt in ('cargo', 'uv'):
        return 'EQUAL tomllib' if py_eq(m_py(m_parse(data)), tomllib.loads(text)) else 'DIFF tomllib'
    return 'EQUAL json' if py_eq(j_decode(data), json.loads(text)) else 'DIFF json'


# ---------------------------------------------------------------- driver
def verdict(fmt: str, data: bytes) -> tuple[str, Graph | None, dict[Row, bool]]:
    try:
        g = FORMATS[fmt](data)
    except Refuse as e:
        return f'refuse {e}', None, {}
    rows = rows_of(g)
    return f'accept {len(rows)} {sum(rows.values())}', g, rows


def body_of(name: str, data: bytes) -> bytes:
    """An insta snapshot (.snap) holds the lock after its metadata header; the rest are lock files."""
    if not name.endswith('.snap'):
        return data
    head, sep, rest = data.partition(b'\n---\n')
    return rest if sep and head.startswith(b'---\n') else data


def manifest() -> list[dict[str, str]]:
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'scan-qual.tsv')
    rows: list[dict[str, str]] = []
    with open(here, encoding='utf-8') as f:
        for line in f:
            if line.startswith('#') or not line.strip():
                continue
            ident, fmt, url, sha, expect = line.rstrip('\n').split('\t')
            rows.append({'id': ident, 'format': fmt, 'url': url, 'sha256': sha, 'expect': expect})
    return rows


def run_manifest(directory: str, fetch: bool, trees: bool) -> int:
    failed = 0
    for row in manifest():
        sub = os.path.join(directory, row['id'])
        path = os.path.join(sub, row['url'].rsplit('/', 1)[1])
        if fetch:
            os.makedirs(sub)
            with urllib.request.urlopen(row['url'], timeout=120) as r, open(path, 'wb') as out:
                out.write(r.read())
        with open(path, 'rb') as f:
            data = f.read()
        if hashlib.sha256(data).hexdigest() != row['sha256']:
            print(f'ERROR {row["id"]}: {row["url"]} does not have its pinned SHA-256')
            return 2
        data = body_of(path, data)
        got, g, _ = verdict(row['format'], data)
        ok = got == row['expect']
        failed += not ok
        extra = f'  trees {tree_check(row["format"], data)}' if trees and g is not None else ''
        notes = f'  {dict(sorted(g.notes.items()))}' if g is not None and g.notes else ''
        print(f'{"PASS" if ok else "FAIL"} {row["id"]}: {got}' + ('' if ok else f' (expected {row["expect"]})') + extra + notes)
        failed += 'DIFF' in extra
    print(f'scan-qual: {failed} failed')
    return 1 if failed else 0


def controls() -> list[tuple[str, str, bytes, str]]:
    """(name, format, bytes, expected verdict prefix): the contract's clauses the corpus leaves unexercised."""
    out: list[tuple[str, str, bytes, str]] = []

    def put(name: str, fmt: str, text: str, expect: str) -> None:
        out.append((name, fmt, text.encode('utf-8'), expect))
    sri = 'sha512-' + base64.b64encode(bytes(range(64))).decode()

    def pnpm(snaps: str, ref: str, top: str = '') -> str:
        return ("lockfileVersion: '9.0'\n\n" + top +
                'importers:\n\n  .:\n    dependencies:\n      a:\n        specifier: ^1.0.0\n        version: ' + ref + '\n\n'
                'packages:\n\n  a@1.0.0:\n    resolution: {integrity: ' + sri + '}\n\n'
                '  b@1.0.0:\n    resolution: {integrity: ' + sri + '}\n\nsnapshots:\n\n' + snaps + '\n  b@1.0.0: {}\n')

    def ytime(body: str) -> str:
        return "lockfileVersion: '9.0'\n\ntime:\n" + body + '\nimporters:\n\n  .: {}\n'
    long_peers = ''.join(f'(p{i:03d}@1.0.0)' for i in range(90))
    short_peers = ''.join(f'(p{i:03d}@1.0.0)' for i in range(5))
    lk = 'a@1.0.0' + long_peers
    # Y3/Y4: the writers' explicit long-key form, the implicit cap, their boundaries (UTF-16 code units)
    put('y.explicit.compact', 'pnpm', pnpm(f'  ? {lk}\n  : dependencies:\n      b: 1.0.0\n    transitivePeerDependencies:\n      - p000\n', '1.0.0' + long_peers), 'accept 2 1')
    put('y.explicit.inline', 'pnpm', pnpm(f'  ? {lk}\n  : {{}}\n', '1.0.0' + long_peers), 'accept 1 1')
    put('y.explicit.quoted', 'pnpm', pnpm(f"  ? '{lk}'\n  : optional: true\n", '1.0.0' + long_peers), 'accept 1 1')
    put('y.explicit.block', 'pnpm', ytime(f'  ? {"k" * 1100}\n  : |-\n    one\n    two\n'), 'accept 0 0')
    put('y.explicit.short', 'pnpm', pnpm(f'  ? a@1.0.0{short_peers}\n  : {{}}\n', '1.0.0' + short_peers), 'refuse line 21 column 3: an explicit key of at most 1024')
    put('y.explicit.1024', 'pnpm', ytime(f'  ? {"k" * 1024}\n  : x\n'), 'refuse line 4 column 3: an explicit key of at most 1024')
    put('y.explicit.1025', 'pnpm', ytime(f'  ? {"k" * 1025}\n  : x\n'), 'accept 0 0')
    put('y.implicit.1024', 'pnpm', ytime(f'  {"k" * 1024}: x\n'), 'accept 0 0')
    put('y.implicit.1025', 'pnpm', ytime(f'  {"k" * 1025}: x\n'), 'refuse line 4 column 3: an implicit key over 1024')
    put('y.implicit.quoted-1025', 'pnpm', ytime(f"  '{'k' * 1023}': x\n"), 'refuse line 4 column 3: an implicit key over 1024')
    put('y.implicit.astral', 'pnpm', ytime(f'  {chr(0x1F600) * 600}: x\n'), 'refuse line 4 column 3: an implicit key over 1024')
    put('y.explicit.astral', 'pnpm', ytime(f'  ? {chr(0x1F600) * 600}\n  : x\n'), 'accept 0 0')
    put('y.explicit.seq', 'pnpm', ytime(f'  ? {"k" * 1100}\n  : - x\n'), 'refuse line 5 column 5: a block sequence after an explicit key')
    put('y.explicit.novalue', 'pnpm', ytime(f'  ? {"k" * 1100}\n  b: x\n'), 'refuse line 4 column 3: an explicit key without its ": " line')
    put('y.explicit.colon-alone', 'pnpm', ytime(f'  ? {"k" * 1100}\n  :\n    c: x\n'), 'refuse line 4 column 3: an explicit key without its ": " line')
    put('y.explicit.eof', 'pnpm', "lockfileVersion: '9.0'\n\nimporters:\n\n  .: {}\n\ntime:\n  ? " + 'k' * 1100 + '\n', 'refuse line 8 column 3: an explicit key without its ": " line')
    put('y.explicit.flow', 'pnpm', ytime('  x: {? k: v}\n'), 'refuse line 4 column 7: an explicit key at the start of a plain scalar')
    put('y.explicit.in-seq', 'pnpm', ytime(f'  x:\n    - ? {"k" * 1100}\n      : v\n'), 'refuse line 5 column 7: an explicit key at the start of a plain scalar')
    put('y.blank-spaces', 'pnpm', ytime('  x: y\n    \n  z: w\n'), 'accept 0 0')
    put('y.trailing-space', 'pnpm', ytime('  x: y \n'), 'refuse line 4 column 7: trailing whitespace')
    put('y.crlf', 'pnpm', ytime('  x: y\n').replace('\n', '\r\n'), 'accept 0 0')
    # Y4: keep chomping at the end of a file without a final line break (YAML 1.2 §8.1.1.2: no break to keep)
    put('y.keep.eof', 'pnpm', "lockfileVersion: '9.0'\n\nimporters:\n\n  .: {}\n\ntime:\n  x: |+\n    one", 'accept 0 0')
    put('y.keep.trail', 'pnpm', ytime('  x: |+\n    one\n\n  y: z\n'), 'accept 0 0')
    # Y4: flow separators exactly ', ' + ': ', no space after an opening bracket
    put('y.flow.spaces-ok', 'pnpm', ytime('  x: [a, {b: c, d: [e, f]}, []]\n'), 'accept 0 0')
    put('y.flow.space-open-seq', 'pnpm', ytime('  x: [ a]\n'), 'refuse line 4 column 7: a space after "["')
    put('y.flow.space-comma', 'pnpm', ytime('  x: [b,  c]\n'), 'refuse line 4 column 10: more than one space after ","')
    put('y.flow.space-open-map', 'pnpm', ytime('  x: { b: c}\n'), 'refuse line 4 column 7: a space after "{"')
    put('y.flow.space-colon', 'pnpm', ytime('  x: {b:  c}\n'), 'refuse line 4 column 10: more than one space after ":"')
    put('y.flow.space-quoted', 'pnpm', ytime("  x: [a,  'b']\n"), 'refuse line 4 column 10: more than one space after ","')
    # F1 N2 + N4 + N6
    named = pnpm('  a@1.0.0: {}\n', '1.0.0').replace('packages:\n\n', 'packages:\n\n  c@work:1.2.3:\n    resolution: {integrity: ' + sri + '}\n\n').replace('snapshots:\n\n', 'snapshots:\n\n  c@work:1.2.3: {}\n\n')
    put('pnpm.named-registry', 'pnpm', named, 'refuse /packages/c@work:1.2.3: a package from a named registry')
    filekey = ("lockfileVersion: '9.0'\n\nimporters:\n\n  .:\n    dependencies:\n      a:\n        specifier: file:1.2.3\n        version: file:1.2.3\n\n"
               'packages:\n\n  a@file:1.2.3:\n    resolution: {tarball: file:1.2.3}\n    version: 1.2.3\n\nsnapshots:\n\n  a@file:1.2.3: {}\n')
    put('pnpm.file-key', 'pnpm', filekey, 'accept 1 1')
    put('pnpm.links', 'pnpm', "lockfileVersion: '9.0'\n\nimporters:\n\n  .:\n    dependencies:\n      c:\n        specifier: link:vendor/c\n        version: link:vendor/c\n\n"
        '  packages/a:\n    dependencies:\n      b:\n        specifier: workspace:*\n        version: link:../b\n      z:\n        specifier: link:../../../z\n        version: link:../../../z\n\n'
        '  packages/b:\n    dependencies:\n      d:\n        specifier: ^1.0.0\n        version: 1.0.0\n\n'
        'packages:\n\n  d@1.0.0:\n    resolution: {integrity: ' + sri + '}\n\nsnapshots:\n\n  d@1.0.0: {}\n', 'accept 1 1')
    put('pnpm.integrity-target', 'pnpm', pnpm('  a@1.0.0: {}\n', '1.0.0', 'settings:\n  autoInstallPeers: true\n  integrityTarget: tar\n\n'), 'accept 1 1')
    put('pnpm.integrity-target-int', 'pnpm', pnpm('  a@1.0.0: {}\n', '1.0.0', 'settings:\n  integrityTarget: 5\n\n'), 'refuse /settings/integrityTarget is no string')
    put('pnpm.settings-scalar', 'pnpm', pnpm('  a@1.0.0: {}\n', '1.0.0', 'settings: x\n\n'), 'refuse /settings is no mapping')
    # F1 N4: an exact SemVer = the whole key text over ASCII digits; N5: a patch group over a local tree keeps it a root (L2 + L3)
    def extra_pkg(key: str, body: str = '') -> str:
        return pnpm('  a@1.0.0: {}\n', '1.0.0').replace('packages:\n\n', 'packages:\n\n  ' + key + ':\n    resolution: {integrity: ' + sri + '}\n' + body + '\n').replace('snapshots:\n\n', 'snapshots:\n\n  ' + key + ': {}\n\n')
    put('pnpm.semver-prerelease', 'pnpm', extra_pkg('c@1.2.3-0a.b+01'), 'accept 1 1')
    put('pnpm.semver-final-lf', 'pnpm', extra_pkg('"c@1.2.3\\n"'), 'refuse /packages/c@1.2.3')
    put('pnpm.semver-unicode-digit', 'pnpm', extra_pkg('c@1\u0661.2.3'), 'refuse /packages/c@1')
    put('pnpm.semver-leading-zero', 'pnpm', extra_pkg('c@1.2.3-01'), 'refuse /packages/c@1.2.3-01: version required')
    def patched(pkg: str, res: str, ver: str = '') -> str:
        return ("lockfileVersion: '9.0'\n\nimporters:\n\n  .:\n    dependencies:\n      p:\n        specifier: x\n        version: " + pkg.split('@', 1)[1] + '(patch_hash=abc)\n\n'
                'packages:\n\n  d@1.0.0:\n    resolution: {integrity: ' + sri + '}\n\n  ' + pkg + ':\n    resolution: ' + res + '\n' + ver + '\n'
                'snapshots:\n\n  d@1.0.0: {}\n\n  ' + pkg + '(patch_hash=abc):\n    dependencies:\n      d: 1.0.0\n')
    put('pnpm.patch-local', 'pnpm', patched('p@file:../p', '{type: directory, directory: ../p}', '    version: 0.0.0\n'), 'accept 1 1')
    put('pnpm.patch-registry', 'pnpm', patched('p@1.0.0', '{integrity: ' + sri + '}'), 'accept 2 1')
    # M3: inline tables on one line, the integer floor; CRLF; a git crate
    head = 'version = 4\n\n[[package]]\nname = "a"\nversion = "1.0.0"\n'
    crate = '\n[[package]]\nname = "b"\nversion = "1.0.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\n'
    put('m.inline-multiline-array', 'cargo', head + 'x = { y = [\n  1] }\n', 'refuse line 6 column 12: a line break or comment inside an inline table')
    put('m.inline-comment', 'cargo', head + 'x = { y = [1, # c\n2] }\n', 'refuse line 6 column 15: a line break or comment inside an inline table')
    put('m.inline-oneline', 'cargo', head + 'x = { y = [1, [2, 3]] }\n', 'refuse unknown member /package/0/x')
    put('m.array-multiline', 'cargo', head + 'dependencies = [\n  # c\n  "b",\n]\n' + crate, 'accept 1 1')
    put('m.int-min', 'cargo', 'version = -9223372036854775808\n', 'refuse line 1 column 11: an integer outside the supported range')
    put('m.crlf', 'cargo', (head + 'dependencies = ["b"]\n' + crate).replace('\n', '\r\n'), 'accept 1 1')
    put('cargo.git-crate', 'cargo', head + 'dependencies = ["g 0.1.0 (git+https://example.org/g?rev=abc)"]\n\n[[package]]\nname = "g"\nversion = "0.1.0"\n'
        'source = "git+https://example.org/g?rev=abc#0123456789abcdef0123456789abcdef01234567"\n', 'accept 1 1')
    put('cargo.empty-version', 'cargo', 'version = 4\n\n[[package]]\nname = "a"\nversion = ""\n', 'refuse /package/0/version is empty')
    # C5: a versionless edge = the name's one version, then the no-source rule (Cargo's lookup_id); a git edge's own
    # #<commit> ignored like the package's (SourceId equality ignores precise)
    reg = 'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
    twins = '\n[[package]]\nname = "t"\nversion = "1.0.0"\n\n[[package]]\nname = "t"\nversion = "1.0.0"\n' + reg
    put('cargo.bare-name-twin', 'cargo', head + 'dependencies = ["t"]\n' + twins, 'accept 0 0')
    put('cargo.bare-name-versions', 'cargo', head + 'dependencies = ["t"]\n' + twins.replace('version = "1.0.0"\n' + reg, 'version = "1.1.0"\n' + reg),
        'refuse ambiguous dependency t of a')
    put('cargo.git-edge-fragment', 'cargo', head + 'dependencies = ["g 0.1.0 (git+https://example.org/g?rev=abc#' + 'f' * 40 + ')"]\n\n[[package]]\nname = "g"\n'
        'version = "0.1.0"\nsource = "git+https://example.org/g?rev=abc#0123456789abcdef0123456789abcdef01234567"\n', 'accept 1 1')

    def npm(pk: dict[str, object]) -> str:
        return json.dumps({'name': 'r', 'lockfileVersion': 3, 'requires': True, 'packages': pk}, indent=2) + '\n'
    root = {'name': 'r', 'dependencies': {'a': '^1.0.0'}}
    put('npm.missing-ancestor', 'npm', npm({'': {'name': 'r', 'dependencies': {'c': '^1.0.0'}},
                                            'node_modules/a/node_modules/b': {'version': '1.0.0', 'dependencies': {'c': '^1.0.0'}},
                                            'node_modules/c': {'version': '1.0.0'}}), 'accept 1 1')
    put('npm.optional-overrides-prod', 'npm', npm({'': root, 'node_modules/a': {'version': '1.0.0', 'dependencies': {'x': '^1.0.0'},
                                                                                 'optionalDependencies': {'x': '^1.0.0'}}}), 'accept 1 1')
    put('npm.root-optional-overrides-prod', 'npm', npm({'': {'name': 'r', 'dependencies': {'x': '^1'}, 'optionalDependencies': {'x': '^1'}}}), 'accept 0 0')
    put('npm.prod-miss', 'npm', npm({'': root, 'node_modules/a': {'version': '1.0.0', 'dependencies': {'x': '^1.0.0'}}}), 'refuse unresolved dependency x of node_modules/a')
    put('npm.accept-dependencies', 'npm', npm({'': root, 'node_modules/a': {'version': '1.0.0', 'acceptDependencies': {'x': '*'}}}), 'accept 1 1')
    put('npm.bad-name', 'npm', npm({'': {'name': 'r', 'dependencies': {'a/b': '^1.0.0'}}}), 'refuse /packages//dependencies/a/b: no package name')
    put('npm.unresolved-root', 'npm', npm({'': {'name': 'r', 'dependencies': {'x': '^2.0.0'}, 'devDependencies': {'y': 'latest'}}}), 'accept 2 2')
    put('npm.unresolved-git', 'npm', npm({'': {'name': 'r', 'dependencies': {'x': 'user/repo'}}}), 'refuse unresolved dependency x of "": a non-registry spec user/repo')
    put('npm.empty-version', 'npm', npm({'': root, 'node_modules/a': {'version': ''}}), 'refuse /packages/node_modules/a/version is empty')
    ws = {'': {'name': 'r', 'dependencies': {'w': '*'}}, 'w': {'name': 'w', 'version': '1.0.0'}}
    put('npm.sri-root', 'npm', npm({'': {'name': 'r', 'integrity': sri[:-2]}}), 'refuse /packages//integrity is no SRI')
    put('npm.sri-root-ok', 'npm', npm({'': {'name': 'r', 'integrity': sri}}), 'accept 0 0')
    put('npm.sri-link', 'npm', npm({**ws, 'node_modules/w': {'resolved': 'w', 'link': True, 'integrity': sri[:-2]}}),
        'refuse /packages/node_modules/w/integrity is no SRI')
    put('npm.sri-link-ok', 'npm', npm({**ws, 'node_modules/w': {'resolved': 'w', 'link': True, 'integrity': sri}}), 'accept 0 0')
    reg = 'source = { registry = "https://pypi.org/simple" }'
    dup = ('version = 1\nrevision = 3\nrequires-python = ">=3.12"\n\n[[package]]\nname = "bar"\nversion = "2.0"\n' + reg +
           '\ndependencies = [\n    { name = "foo", version = "1.0", source = { registry = "https://pypi.org/simple" } },\n]\n\n'
           '[[package]]\nname = "foo"\nsource = { editable = "foo" }\n\n[[package]]\nname = "foo"\nversion = "1.0"\n' + reg +
           '\nsdist = { url = "https://x/foo-1.0.tar.gz", hash = "sha256:' + '0' * 64 + '", size = 3 }\n\n'
           '[[package]]\nname = "proj"\nversion = "0.1.0"\nsource = { editable = "." }\ndependencies = [\n    { name = "bar" },\n'
           '    { name = "foo", source = { editable = "foo" } },\n]\n')
    put('uv.dup-versionless', 'uv', dup, 'accept 2 1')
    put('uv.dup-no-source', 'uv', dup.replace('    { name = "foo", source = { editable = "foo" } },\n', '    { name = "foo" },\n'), 'refuse ambiguous dependency foo of proj')
    # Revision 4 records an empty extra or group (uv 0.12.0 `lock.rs`): no edge, no change of the walk.
    r4 = dup.replace('revision = 3', 'revision = 4')
    put('uv.revision-4-empty-groups', 'uv', r4 + '\n[package.optional-dependencies]\nnone = []\n\n[package.dev-dependencies]\ndev = []\n', 'accept 2 1')
    put('uv.revision-4-group-type', 'uv', r4 + '\n[package.dev-dependencies]\ndev = {}\n', 'refuse /package/3/dev-dependencies/dev is no array')
    put('uv.revision-2', 'uv', dup.replace('revision = 3', 'revision = 2'), 'refuse unsupported revision 2')
    put('uv.revision-6', 'uv', dup.replace('revision = 3', 'revision = 6'), 'refuse unsupported revision 6')
    put('uv.preview', 'uv', 'version = 1\nrevision = 3\nrequires-preview-features = ["x"]\nrequires-python = ">=3.12"\n', 'refuse /requires-preview-features: uv preview features')
    put('uv.size-negative', 'uv', dup.replace('size = 3', 'size = -3'), 'refuse /package/2/sdist/size is no size')
    put('uv.size-string', 'uv', dup.replace('size = 3', 'size = "3"'), 'refuse /package/2/sdist/size is no size')
    put('uv.url-int', 'uv', dup.replace('url = "https://x/foo-1.0.tar.gz"', 'url = 5'), 'refuse /package/2/sdist/url is no string')
    put('uv.empty-version', 'uv', dup.replace('version = "2.0"', 'version = ""'), 'refuse /package/0/version is empty')
    groups = 'requires-python = ">=3.12"\n\n[manifest.dependency-groups]\na = ["x"]\nb = '
    put('uv.groups-later-ok', 'uv', dup.replace('requires-python = ">=3.12"\n', groups + '[]\n'), 'accept 2 1')
    put('uv.groups-later-bad', 'uv', dup.replace('requires-python = ">=3.12"\n', groups + '2\n'), 'refuse /manifest/dependency-groups is no array')
    put('npm.meta-any', 'npm', json.dumps({"lockfileVersion":3,"packages":{"":{"peerDependencies":{"x":"*"},"peerDependenciesMeta":{"x":{},"y/z":{"optional":True}}}}}) + '\n', 'accept 0 0')
    put('pnpm.importer-version-empty', 'pnpm', "lockfileVersion: '9.0'\n\nimporters:\n\n  .:\n    dependencies:\n      'p@file:a': {specifier: '*', version: ''}\n\npackages:\n\n  'p@file:a@':\n    resolution: {tarball: 'file:a@'}\n    version: '1'\n\nsnapshots:\n\n  'p@file:a@': {}\n", 'accept 1 1')

    def lake(pkgs: list[dict[str, object]], ver: str = '1.1.0') -> str:
        return json.dumps({'version': ver, 'packagesDir': '.lake/packages', 'packages': pkgs, 'name': 'proj', 'lakeDir': '.lake'}, indent=1) + '\n'

    def git(name: str, rev: str = '0' * 40, **kw: object) -> dict[str, object]:
        d: dict[str, object] = {'url': 'https://example.org/x', 'type': 'git', 'subDir': None, 'scope': '', 'rev': rev, 'name': name,
                                'manifestFile': 'lake-manifest.json', 'inputRev': 'main', 'inherited': False, 'configFile': 'lakefile.lean'}
        d.update(kw)
        return d
    path: dict[str, object] = {'type': 'path', 'scope': '', 'name': 'B', 'manifestFile': None, 'inherited': False, 'dir': './b', 'configFile': 'lakefile.lean'}
    put('lake.dotted-vs-quoted', 'lake', lake([git('A.B'), git('«A.B»', '1' * 40)]), 'accept 2 2')
    put('lake.quote-same', 'lake', lake([git('A'), git('«A»', '1' * 40)]), 'refuse /packages/1: a repeated name')
    for tag, bad in (('empty-quote', '«»'), ('numeric', 'A.1'), ('anonymous', '[anonymous]'), ('control', '«a\x01b»'), ('unicode', 'αβ')):
        put(f'lake.name-{tag}', 'lake', lake([git(bad)]), 'refuse /packages/0/name is no Lean name')
    put('lake.url-int', 'lake', lake([git('A', url=17)]), 'refuse /packages/0/url is no string')
    put('lake.inputrev-null', 'lake', lake([git('A', inputRev=None)]), 'accept 1 1')
    put('lake.subdir-int', 'lake', lake([git('A', subDir=5)]), 'refuse /packages/0/subDir outside the form')
    put('lake.path-copy', 'lake', lake([path | {'copy': True}], '1.3.0'), 'accept 0 0')
    put('lake.path-copy-text', 'lake', lake([path | {'copy': 'yes'}], '1.3.0'), 'refuse /packages/0/copy is no boolean')
    return out


def run_controls(trees: bool) -> int:
    failed = 0
    for name, fmt, data, expect in controls():
        got, g, _ = verdict(fmt, data)
        extra = f'  trees {tree_check(fmt, data)}' if trees and g is not None else ''
        ok = got.startswith(expect) and 'DIFF' not in extra
        failed += not ok
        print(f'{"PASS" if ok else "FAIL"} {name}: {got}' + ('' if ok else f' (expected {expect}…)') + extra)
    print(f'scan-qual controls: {failed} failed')
    return 1 if failed else 0


def main(argv: list[str]) -> int:
    flags = {a for a in argv if a.startswith('--')}
    args = [a for a in argv if not a.startswith('--')]
    if '--controls' in flags and not args and not flags - {'--controls', '--trees'}:
        return run_controls('--trees' in flags)
    if flags & {'--fetch', '--dir'} and len(args) == 1 and not flags - {'--fetch', '--dir', '--trees'}:
        return run_manifest(args[0], '--fetch' in flags, '--trees' in flags)
    if not args or flags - {'--rows', '--trees'} or not all('=' in a and a.split('=', 1)[0] in FORMATS for a in args):
        print(__doc__, file=sys.stderr)
        return 2
    for a in args:
        fmt, path = a.split('=', 1)
        with open(path, 'rb') as f:
            data = body_of(path, f.read())
        got, g, rows = verdict(fmt, data)
        print(f'{path}: {got}' + (f'  trees {tree_check(fmt, data)}' if '--trees' in flags and g is not None else '')
              + (f'  {dict(sorted(g.notes.items()))}' if g is not None and g.notes else ''))
        if '--rows' in flags:
            for (eco, pkg, res, cls), d in sorted(rows.items(), key=lambda kv: (not kv[1], str(kv[0]))):
                print(f'  {"direct" if d else "indirect"} {eco}:{pkg} {res} {cls}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
