/* Control for the acceptance tests only. No Lean or JS imports. One place per call. */
typedef unsigned int word;
typedef unsigned char byte;
extern byte __heap_base;
static word result[3], live, limit, poison;
#define PLACE ((word)&__heap_base)
#define EXPORT(name) __attribute__((export_name(#name)))

static word room(word end) {
    word pages = __builtin_wasm_memory_size(0);
    word need = (end + 65535u) / 65536u;
    if (end > 0x80000000u) return 0;
    return need <= pages || __builtin_wasm_memory_grow(0, need - pages) != (word)-1;
}

EXPORT(fvdep_alloc) word fvdep_alloc(word n) {
    if (poison) __builtin_trap();
    live = 0;
#ifdef FAIL_EMPTY
    if (!n) return 0;
#endif
#ifdef LEAK_CALL
    __builtin_wasm_memory_grow(0, 1);
#endif
    if (n > 0x80000000u - PLACE || !room(PLACE + n)) return 0;
    limit = n;
    live = PLACE;
    return PLACE;
}

static byte *start(word place, word n, word space) {
    if (poison || !place || live != place || n > limit) __builtin_trap();
#ifndef ALLOW_REUSE
    live = 0;
#endif
#ifndef FORGET_TRAP
    poison = 1;
#endif
    if (space > 0x80000000u - place - n || !room(place + n + space)) {
#ifdef REFUSE_ON_OOM
        return 0;
#else
        __builtin_trap();
#endif
    }
    return (byte *)(place + n);
}

static word finish(byte *out, word len) {
    result[0] = !out;
#ifdef REVERSE
    result[1] = len ? (word)out : 0;
#else
    result[1] = (word)out;
#endif
    result[2] = len;
#ifdef FAKE_REFUSAL
    if (!out) result[1] = PLACE;
#endif
    poison = 0;
    return (word)result;
}

#if ENCODE || ENCODE_URL || DECODE || DECODE_URL
static const char *digits(int url) {
    return url ? "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_" :
                 "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
}
#endif

#if ENCODE || ENCODE_URL
static word encode(word p, word n, int url) {
#ifdef SWAP
    url = !url;
#endif
    const char *abc = digits(url);
    byte *in = (byte *)p, *out = start(p, n, ((n + 2) / 3) * 4);
    if (!out) return finish(0, 0);
    word j = 0;
    for (word i = 0; i < n; i += 3) {
        word x = in[i] << 16;
        if (i + 1 < n) x += in[i+1] << 8;
        if (i + 2 < n) x += in[i+2];
        out[j++] = abc[x >> 18];
        out[j++] = abc[(x >> 12) & 63];
        out[j++] = i + 1 < n ? abc[(x >> 6) & 63] : '=';
        out[j++] = i + 2 < n ? abc[x & 63] : '=';
    }
#ifdef BAD_ANSWER
    if (n) out[0] ^= 1;
#endif
    return finish(out, j);
}
#endif
#if ENCODE
EXPORT(fvdep_call_base64_encode) word enc(word p, word n) { return encode(p, n, 0); }
#endif
#if ENCODE_URL
EXPORT(fvdep_call_base64_encode_url) word enc_url(word p, word n) { return encode(p, n, 1); }
#endif

#if DECODE || DECODE_URL
static word decode(word p, word n, int url) {
    byte *in = (byte *)p, *out = start(p, n, n);
    if (!out || n % 4) return finish(0, 0);
    const char *abc = digits(url);
    word j = 0, bits = 0, carry = 0, end = n;
    if (end && in[end-1] == '=') end--;
    if (end && in[end-1] == '=') end--;
    for (word i = 0; i < end; ++i) {
        word k = 0;
        while (k < 64 && abc[k] != in[i]) k++;
        if (k == 64) return finish(0, 0);
        carry = carry * 64 + k;
        bits += 6;
        if (bits >= 8) {
            bits -= 8;
            out[j++] = carry >> bits;
            carry &= (1u << bits) - 1;
        }
    }
    return carry ? finish(0, 0) : finish(out, j);
}
#endif
#if DECODE
EXPORT(fvdep_call_base64_decode) word dec(word p, word n) { return decode(p, n, 0); }
#endif
#if DECODE_URL
EXPORT(fvdep_call_base64_decode_url) word dec_url(word p, word n) { return decode(p, n, 1); }
#endif

#if ESCAPE
static int in_set(word c, const char *set) {
    for (; *set; set++) if (c == (byte)*set) return 1;
    return 0;
}
static word read16(byte *s) { return s[0] + 256u * s[1]; }
static byte *put(byte *s, word c) { s[0] = c; s[1] = c >> 8; return s + 2; }
static byte *hex(byte *s, word c) {
    s = put(put(s, '\\'), c > 255 ? 'u' : 'x');
    for (int i = c > 255 ? 12 : 4; i >= 0; i -= 4)
        s = put(s, "0123456789abcdef"[(c >> i) & 15]);
    return s;
}
EXPORT(fvdep_call_regexp_escape) word escape(word p, word n) {
    byte *in = (byte *)p, *out = start(p, n, n > 0x7fffffffu / 6 ? 0x80000000u : n * 6), *s = out;
    if (!out || n % 2) return finish(0, 0);
    for (word i = 0; i < n; i += 2) {
        word c = read16(in + i);
        if (c >= 0xd800 && c < 0xdc00 && i + 2 < n && (read16(in + i + 2) >> 10) == 55) {
            i += 2;
            s = put(put(s, c), read16(in + i));
        } else if (in_set(c, "^$\\.*+?()[]{}|/")) s = put(put(s, '\\'), c);
        else if (c >= 9 && c <= 13) s = put(put(s, '\\'), "tnvfr"[c-9]);
        else if ((!i && ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9'))) ||
                 in_set(c, " ,-=<>#&!%:;@~'`\"") || c == 0xa0 || c == 0x1680 ||
                 (c >= 0x2000 && c <= 0x200a) || c == 0x2028 || c == 0x2029 || c == 0x202f ||
                 c == 0x205f || c == 0x3000 || c == 0xfeff || (c >= 0xd800 && c < 0xe000)) s = hex(s, c);
        else s = put(s, c);
    }
    return finish(out, (word)(s-out));
}
#endif
