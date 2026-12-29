// Lean source → HTML, one string per line. The hues mark the reader's data, never the syntax.
(function () {
  const KEYWORDS = new Set(('def theorem let if then else do match with fun by termination_by decreasing_by ' +
    'show from using simp simpa only omega decide where in').split(' '));
  const TOKEN = /\/--|--|"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)'|\d+|[A-Za-zα-ω_][\w'!?₀-₉]*|\s+|./gu;
  const esc = s => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

  // hue(line): a list of [regex, hue] for that line; each match takes the hue as one piece.
  function plain(line, hue) {
    let out = '', rest = line, rules = hue ? hue(line) : [];
    const spans = [];
    for (const [re, h] of rules) for (const m of line.matchAll(re)) spans.push([m.index, m.index + m[0].length, h]);
    spans.sort((x, y) => x[0] - y[0]);
    let at = 0;
    for (const [i, j, h] of spans) {
      if (i < at) continue;
      out += tokens(line.slice(at, i)) + '<span class="h-' + h + '">' + esc(line.slice(i, j)) + '</span>';
      at = j;
    }
    return out + tokens(line.slice(at));
  }
  function tokens(text) {
    let out = '';
    for (const [t] of text.matchAll(TOKEN)) {
      const cls = KEYWORDS.has(t) ? 'k' : /^["'\d]/.test(t) ? 'l' : '';
      out += cls ? '<span class="' + cls + '">' + esc(t) + '</span>' : esc(t);
    }
    return out;
  }

  // Lines as {html, comment}: comment = the whole line is a comment or blank (it does not count as code).
  function lines(source, hue) {
    let open = false;
    return source.split('\n').map(line => {
      if (!open && line.trim().startsWith('/-')) open = true;
      if (open) {
        const end = line.indexOf('-/');
        if (end >= 0) open = false;
        return { html: '<span class="c">' + esc(line) + '</span>', comment: true };
      }
      if (line.trim().startsWith('--')) return { html: '<span class="c">' + esc(line) + '</span>', comment: true };
      return { html: plain(line, hue), comment: !line.trim() };
    });
  }
  window.Lean = { lines, esc, block: (s, hue) => lines(s, hue).map(l => l.html).join('\n') };
})();
