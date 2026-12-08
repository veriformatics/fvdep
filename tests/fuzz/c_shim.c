/* Fuzz target c-shim (contract docs/contracts/U9-clib.md G4; residue `c-shim`): arbitrary bytes
   through the launch decode module's C ABI (fvdep_call_base64_decode: the stub, the shared helper's
   dispatcher + the phase-1 C) vs an RFC 4648 section 4 decoder written here (canonical: whole
   4-character groups, padding in the last group alone, the final group's unused bits zero; any other
   byte = a rejection); an accepted input re-encoded by the encode module = the input; the input
   encoded + decoded back = the input. A difference or an unexpected status aborts. Built by the
   sanitizer lane (tests/clib-sanitize/run.sh: its corpus replay) + tools/fuzz.sh (campaigns). */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

int fvdep_call_base64_encode(const uint8_t *in, size_t in_len, uint8_t **out, size_t *out_len);
void fvdep_free_base64_encode(uint8_t *p);
int fvdep_call_base64_decode(const uint8_t *in, size_t in_len, uint8_t **out, size_t *out_len);
void fvdep_free_base64_decode(uint8_t *p);

#define FVDEP_OK 0
#define FVDEP_REJECTED 1

static int value(uint8_t c) {
  if (c >= 'A' && c <= 'Z') return c - 'A';
  if (c >= 'a' && c <= 'z') return c - 'a' + 26;
  if (c >= '0' && c <= '9') return c - '0' + 52;
  if (c == '+') return 62;
  if (c == '/') return 63;
  return -1;
}

/* 1 + the decoded bytes (out, *n) for a canonical encoding; 0 for a rejection. */
static int reference(const uint8_t *s, size_t len, uint8_t *out, size_t *n) {
  *n = 0;
  if (len % 4 != 0) return 0;
  for (size_t i = 0; i < len; i += 4) {
    int pad = 0;
    if (i + 4 == len && s[i + 3] == '=') pad = s[i + 2] == '=' ? 2 : 1;
    uint32_t w = 0;
    for (int k = 0; k < 4; k++) {
      int v = k < 4 - pad ? value(s[i + k]) : 0;
      if (v < 0) return 0;
      w = w << 6 | (uint32_t)v;
    }
    if ((pad == 2 && (w & 0xffff) != 0) || (pad == 1 && (w & 0xff) != 0)) return 0;
    out[(*n)++] = (uint8_t)(w >> 16);
    if (pad < 2) out[(*n)++] = (uint8_t)(w >> 8);
    if (pad < 1) out[(*n)++] = (uint8_t)w;
  }
  return 1;
}

static void check(int ok) {
  if (!ok) abort();
}

int LLVMFuzzerInitialize(int *argc, char ***argv) {
  /* No fvdep call here: the first call's process owns the helper (S4), and AFL's fork server forks
     after this. */
  (void)argc;
  (void)argv;
  return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  uint8_t *want = malloc(size / 4 * 3 + 1);
  size_t want_n = 0;
  check(want != NULL);
  int ok = reference(data, size, want, &want_n);
  uint8_t *got = NULL, *again = NULL;
  size_t got_n = 0, again_n = 0;
  int s = fvdep_call_base64_decode(data, size, &got, &got_n);
  if (!ok) {
    check(s == FVDEP_REJECTED && got == NULL && got_n == 0);
  } else {
    check(s == FVDEP_OK && got != NULL && got_n == want_n && memcmp(got, want, want_n) == 0);
    /* Canonical: the accepted text = the encoding of its bytes. */
    check(fvdep_call_base64_encode(got, got_n, &again, &again_n) == FVDEP_OK);
    check(again_n == size && memcmp(again, data, size) == 0);
    fvdep_free_base64_encode(again);
    fvdep_free_base64_decode(got);
  }
  free(want);
  /* The input as bytes: encoded, then decoded back. */
  uint8_t *text = NULL, *back = NULL;
  size_t text_n = 0, back_n = 0;
  check(fvdep_call_base64_encode(data, size, &text, &text_n) == FVDEP_OK);
  check(text_n == (size + 2) / 3 * 4);
  check(fvdep_call_base64_decode(text, text_n, &back, &back_n) == FVDEP_OK);
  check(back_n == size && (size == 0 || memcmp(back, data, size) == 0));
  fvdep_free_base64_encode(text);
  fvdep_free_base64_decode(back);
  return 0;
}
