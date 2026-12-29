/* Lean text → HTML lines, with light coloring and optional marked ranges. */
(function () {
  const KEYWORDS = new Set(('def theorem let if then else do match with fun by show from termination_by decreasing_by ' +
    'structure inductive where instance in at have using only simp simpa omega decide').split(' '));
  const TOKEN = new RegExp([
    /(?<comment>\/-[\s\S]*?-\/|--[^\n]*)/,
    /(?<text>"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)')/,
    /(?<word>[A-Za-z_α-ω][A-Za-z0-9_'!?₀-₉]*)/,
    /(?<number>\d+)/,
    /(?<sign>→|←|↔|∀|∃|∧|∨|∣|≠|:=|=>|\|\|\||&&|<\|)/,
  ].map((r) => r.source).join('|'), 'gu');

  const escape = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);

  function classes(code) {
    const out = new Array(code.length).fill('');
    for (const m of code.matchAll(TOKEN)) {
      const g = m.groups;
      let c = '';
      if (g.comment) c = 'c';
      else if (g.text) c = 's';
      else if (g.number) c = 'n';
      else if (g.sign) c = 'o';
      else if (g.word) c = KEYWORDS.has(g.word) ? 'k' : g.word === 'true' || g.word === 'false' ? 'n' : /^[A-Z]/.test(g.word) ? 't' : '';
      if (c) out.fill(c, m.index, m.index + m[0].length);
    }
    return out;
  }

  /* The range of a clause in the full text, whatever the line breaks. */
  function find(code, part) {
    const pattern = part.trim().split(/\s+/).map((w) => w.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('\\s+');
    const m = new RegExp(pattern, 'u').exec(code);
    return m && [m.index, m.index + m[0].length];
  }

  /* marks: strings to find; the i-th one becomes <mark data-clause="i">. */
  function lines(code, marks) {
    const cls = classes(code);
    const owner = new Array(code.length).fill(-1);
    (marks || []).forEach((part, i) => {
      const range = find(code, part);
      if (range) owner.fill(i, range[0], range[1]);
    });
    const out = [];
    let html = '', i = 0;
    while (i < code.length) {
      if (code[i] === '\n') { out.push(html); html = ''; i++; continue; }
      let j = i;
      if (!html && code[i] === ' ') while (code[j] === ' ') j++; /* the indent stays unmarked */
      else while (j < code.length && code[j] !== '\n' && cls[j] === cls[i] && owner[j] === owner[i]) j++;
      let piece = escape(code.slice(i, j));
      if (cls[i]) piece = '<span class="l-' + cls[i] + '">' + piece + '</span>';
      const indent = owner[i] >= 0 && !html && /^\s*$/.test(code.slice(i, j));
      if (owner[i] >= 0 && !indent) piece = '<mark data-clause="' + owner[i] + '">' + piece + '</mark>';
      html += piece;
      i = j;
    }
    out.push(html);
    return out;
  }

  /* For each line: does it hold code, not only a comment or nothing? */
  function counted(code) {
    const bare = code.replace(/\/-[\s\S]*?-\/|--[^\n]*/g, (c) => c.replace(/[^\n]/g, ' '));
    return bare.split('\n').map((l) => l.trim() !== '');
  }

  window.Lean = { counted, lines, escape, block: (code, marks) => lines(code, marks).map((l) => '<span class="line">' + (l || ' ') + '</span>').join('') };
})();
