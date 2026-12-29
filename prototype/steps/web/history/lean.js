// Lean text -> one record per line: {text, html, code}; code = false for a blank or comment-only line
// (the same count as the data's `lines`).
window.Lean = (() => {
  const KEYWORDS = new Set(('def theorem structure inductive instance let if then else match with fun by in where ' +
    'termination_by decreasing_by simp simpa omega decide show using only exact have from').split(' '));
  const CONSTANTS = new Set(['some', 'none', 'true', 'false', 'True', 'False']);
  const TOKEN = /(\/-[\s\S]*?-\/|--[^\n]*)|("(?:[^"\\]|\\.)*"|'(?:[^'\\\n]|\\.)'|\d+)|([A-Za-z_α-κμ-ω][\w'?!₀-₉]*)|(\s+)|([\s\S])/g;
  const ESCAPES = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' };
  const esc = s => String(s).replace(/[&<>"]/g, c => ESCAPES[c]);

  function lines(text, names = new Set()) {
    const out = [{ text: '', html: '', code: false }];
    const put = (piece, wrap) => piece.split('\n').forEach((part, i) => {
      if (i) out.push({ text: '', html: '', code: false });
      const line = out[out.length - 1];
      line.text += part;
      line.html += part && wrap ? wrap(esc(part)) : esc(part);
    });
    const as = c => s => `<span class="${c}">${s}</span>`;
    let before = '';
    for (const [piece, comment, literal, word, space] of text.matchAll(TOKEN)) {
      if (comment) put(piece, as('c'));
      else if (space) put(piece);
      else {
        out[out.length - 1].code = true;
        const member = before === '.';
        if (literal || (!member && CONSTANTS.has(word))) put(piece, as('v'));
        else if (word && !member && KEYWORDS.has(word)) put(piece, as('k'));
        else if (word && !member && names.has(word)) {
          put(piece, s => `<button type="button" class="ref" data-ref="${s}" aria-label="${s}, show its definition">${s}</button>`);
        } else if (word && /^[A-Z]/.test(word)) put(piece, as('t'));
        else put(piece);
      }
      before = piece;
    }
    return out;
  }
  return { lines, esc };
})();
