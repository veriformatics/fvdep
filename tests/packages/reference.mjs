// ECMA-262 RegExp.escape + EncodeForRegExpEscape. Read code units explicitly; a pair passes whole.
const slash = '^$\\.*+?()[]{}|/';
const hex = ",- =<>#&!%:;@~'\"" + String.fromCharCode(96);
const whitespace = new Set([0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000, 0xfeff]);
const high = u => u >= 0xd800 && u < 0xdc00;
const low = u => u >= 0xdc00 && u < 0xe000;
export function escape(text) {
  let result = '';
  for (let i = 0; i < text.length; i++) {
    const u = text.charCodeAt(i);
    if (high(u) && low(text.charCodeAt(i+1))) {
      result += text.slice(i, i+2);
      i++;
    } else if (slash.includes(text[i])) result += '\\' + text[i];
    else if (u >= 9 && u <= 13) result += '\\' + 'tnvfr'[u-9];
    else if ((i === 0 && /[a-zA-Z0-9]/.test(text[i])) || hex.includes(text[i]) ||
        high(u) || low(u) || whitespace.has(u) || (u >= 0x2000 && u <= 0x200a)) {
      result += (u <= 255 ? '\\x' : '\\u') + u.toString(16).padStart(u <= 255 ? 2 : 4, '0');
    } else result += text[i];
  }
  return result;
}

// RFC 4648 §§3–5. Six bits at a time, indexed in the whole byte string, padding outside the data.
const digits = url => 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789' + (url ? '-_' : '+/');
export function encode(bytes, url) {
  const abc = digits(url), n = bytes.length, size = Math.ceil(4 * n / 3);
  const ascii = new Uint8Array(Math.ceil(n / 3) * 4);
  for (let i = 0; i < size; i++) {
    const offset = 6 * i, j = Math.floor(offset / 8);
    const window = 256 * bytes[j] + (bytes[j+1] ?? 0);
    ascii[i] = abc.charCodeAt((window >> (10 - offset % 8)) & 63);
  }
  ascii.fill(61, size);
  return new TextDecoder().decode(ascii);
}

export function decode(text, url) {
  if (text.length % 4) return null;
  const abc = digits(url), pad = text.endsWith('==') ? 2 : Number(text.endsWith('='));
  const out = new Uint8Array(3 * (text.length / 4) - pad);
  let n = 0;
  for (let i = 0; i < text.length; i += 4) {
    let block = 0;
    for (let j = 0; j < 4; j++) {
      const digit = i + j >= text.length - pad ? 0 : abc.indexOf(text[i+j]);
      if (digit < 0) return null;
      block = 64 * block + digit;
    }
    if (i + 4 === text.length && block % 256 ** pad) return null;
    for (const shift of [16, 8, 0]) if (n < out.length) out[n++] = block >>> shift;
  }
  return out;
}
