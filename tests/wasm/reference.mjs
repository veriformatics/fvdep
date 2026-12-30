// Independent references: RFC 4648 ``3–5 and ECMA-262 RegExp.escape over UTF-16 code units.
export const enc = 'base64.encode', dec = 'base64.decode', url = 'base64.encode_url',
  fromUrl = 'base64.decode_url', esc = 'regexp.escape';
export const all = [dec, fromUrl, enc, url];
const table = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789';
const alphabet = web => table + (web ? '-_' : '+/');

// Read a sliding bit window, not the three-byte groups of the control.
export function encode(bytes, web = false) {
  const abc = alphabet(web), text = new Uint8Array(Math.ceil(bytes.length / 3) * 4);
  let word = 0, width = 0, end = 0;
  for (const b of bytes) {
    word = (word << 8) | b;
    width += 8;
    while (width >= 6) {
      width -= 6;
      text[end++] = abc.charCodeAt((word >>> width) & 63);
    }
  }
  if (width) text[end++] = abc.charCodeAt((word << (6 - width)) & 63);
  text.fill(61, end);
  return new TextDecoder().decode(text);
}

export function decode(text, web = false) {
  if (text.length % 4) return null;
  const abc = alphabet(web), bytes = [];
  for (let i = 0; i < text.length; i += 4) {
    const [a, b, c, d] = [0, 1, 2, 3].map(j => abc.indexOf(text[i+j]));
    if (a < 0 || b < 0) return null;
    bytes.push(4 * a + (b >> 4));
    if (c >= 0) bytes.push(16 * (b % 16) + (c >> 2));
    if (d >= 0) bytes.push(64 * (c % 4) + d);
  }
  const result = Uint8Array.from(bytes);
  // A canonical spelling is unique. Covers excess, missing and interior '=' and all unused bits.
  return encode(result, web) === text ? result : null;
}

const controls = new Map([['\f','f'], ['\n','n'], ['\r','r'], ['\t','t'], ['\v','v']]);
export function escape(text) {
  let answer = '';
  for (const unit of text) {
    const cp = unit.codePointAt(0);
    if ('^$\\.*+?()[]{}|/'.includes(unit)) answer += '\\' + unit;
    else if (controls.has(unit)) answer += '\\' + controls.get(unit);
    else if ((!answer && /[A-Za-z0-9]/u.test(unit)) || ",- =<>#&!%:;@~'`\"".includes(unit) ||
        /[\p{Zs}\u2028\u2029\uFEFF\uD800-\uDFFF]/u.test(unit)) {
      answer += (cp < 256 ? '\\x' : '\\u') + cp.toString(16).padStart(cp < 256 ? 2 : 4, '0');
    } else answer += unit;
  }
  return answer;
}

export function units(text) {
  const data = new Uint8Array(2 * text.length);
  for (let i = 0; i < text.length; ++i) {
    const c = text.charCodeAt(i);
    data[2*i] = c & 255;
    data[2*i+1] = c >>> 8;
  }
  return data;
}

export function random(seed) {
  let state = seed >>> 0;
  return n => {
    const data = new Uint8Array(n);
    for (let i = 0; i < n; ++i) {
      state = (Math.imul(1664525, state) + 1013904223) >>> 0;
      data[i] = state >>> 24;
    }
    return data;
  };
}

export function* texts(draw) {
  yield* ['', '\uFEFFx', '\0', 'foo-bar', 'a$^\\/(', '\uD800\uDC00', '\uDC00\uD800',
    '\uDC00\uDBFF\uDFFF\uD800', '💡 a,2\u2028', '\uD800a\uDC00', 'A'.repeat(80_000) + '\uD834\uDD1E'];
  for (let n = 0; n < 120; ++n) {
    const data = draw(2 * n);
    let s = '';
    for (let j = 0; j < data.length; j += 2) s += String.fromCharCode(data[j] + 256 * data[j+1]);
    yield s;
  }
}

export const invalid = ['', 'A', 'AA', 'AAA', '====', 'TQ==', 'TQ===', 'T=Q=', 'QQ==AAAA', 'QQ==\n',
  'T Q=', 'AA\0=', 'AB==', 'AAB=', '////', '____', '+w==', '-w==', '\uFEFFQQ==', 'é==', '🌙', '全角',
  '\uD800', '\uDFFF', 'ab\uD800c', '\uDC00\uD800'];
