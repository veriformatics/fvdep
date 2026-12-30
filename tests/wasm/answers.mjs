// The answers file: one list per build, [id, input, answer]: bytes as { b: hex }, a text as { u: code units }, a refusal null.
const value = v => v === null ? null
  : 'b' in v ? Uint8Array.from({ length: v.b.length / 2 }, (_, i) => parseInt(v.b.slice(2 * i, 2 * i + 2), 16))
    : v.u.map(c => String.fromCharCode(c)).join('');
export const rows = (known, build) => known[build].map(([id, input, answer]) => [id, value(input), value(answer)]);
