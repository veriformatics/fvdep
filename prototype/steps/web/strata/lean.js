/* Light syntax coloring for Lean: keywords, comments, literals. One HTML string per line. */
(function () {
  const KEYWORDS = new Set(['def', 'theorem', 'let', 'if', 'then', 'else', 'match', 'with', 'fun', 'do', 'by', 'have',
    'show', 'from', 'using', 'only', 'at', 'in', 'where', 'return', 'termination_by', 'decreasing_by', 'simp', 'simpa',
    'omega', 'decide', 'exact', 'structure', 'inductive', 'instance', 'abbrev', 'Prop', 'Type']);
  const TOKEN = /(\/-[\s\S]*?-\/)|(--[^\n]*)|("(?:\\.|[^"\\])*")|('(?:\\.|[^'\\\n])')|([\p{L}_][\p{L}\p{N}_'!?]*(?:\.[\p{L}_][\p{L}\p{N}_'!?]*)*)|(\d+)|([∀∃∧∨↔¬←])/gu;

  const escape = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

  /* A token can span lines (comments), so the tag is closed and opened again at each line end. */
  const wrap = (cls, text) => text.split('\n').map((t) => (t ? '<span class="' + cls + '">' + escape(t) + '</span>' : '')).join('\n');

  function highlight(code, links) {
    let html = '';
    let last = 0;
    for (const m of code.matchAll(TOKEN)) {
      html += escape(code.slice(last, m.index));
      last = m.index + m[0].length;
      const text = m[0];
      if (m[1] || m[2]) html += wrap('c', text);
      else if (m[3] || m[4] || m[6]) html += wrap('s', text);
      else if (m[7]) html += wrap('k', text);
      else if (KEYWORDS.has(text) && code[m.index - 1] !== '.') html += wrap('k', text);
      else if (links && links.has(text)) html += '<button type="button" class="name" data-helper="' + escape(text) + '">' + escape(text) + '</button>';
      else html += escape(text);
    }
    return (html + escape(code.slice(last))).split('\n');
  }

  /* 'code', 'comment' or 'blank' for each line: a program's size counts its code lines alone. */
  function lineKinds(code) {
    let open = false;
    return code.split('\n').map((line) => {
      const text = line.trim();
      if (!text) return 'blank';
      if (open) { if (text.includes('-/')) open = false; return 'comment'; }
      if (text.startsWith('/-')) { open = !text.includes('-/'); return 'comment'; }
      return text.startsWith('--') ? 'comment' : 'code';
    });
  }

  window.Lean = { highlight, lineKinds, escape };
})();
