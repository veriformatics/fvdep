// A thread = one line of a program, followed from the step that writes it to the step that removes it.
window.Threads = (() => {
  function follow(operation) {
    const helpers = operation.statement.helpers.map(h => h.name);
    const threads = [];
    let before = [];                                   // the lines of the step before: {id, line}
    const steps = operation.steps.map(step => {
      const names = new Set(helpers.filter(n => !step.definitions.includes(n)));
      const now = Lean.lines(step.code, names);
      const start = line => {
        const thread = { id: threads.length, text: line.text, code: line.code, born: step.number, died: null, at: {} };
        threads.push(thread);
        return thread.id;
      };
      const same = (step.change || []).filter(c => c.kind !== 'removed');
      const old = (step.change || []).filter(c => c.kind !== 'added');
      const usable = step.change && same.length === now.length && old.length === before.length &&
        same.every((c, i) => c.text === now[i].text) && old.every((c, i) => c.text === before[i].line.text);
      // Without a usable difference the step counts as written anew.
      const change = usable ? step.change
        : [...before.map(() => ({ kind: 'removed' })), ...now.map(() => ({ kind: 'added' }))];
      let i = 0, j = 0;
      const rows = change.map(({ kind }) => {
        if (kind === 'removed') {
          const { id, line } = before[i++];
          threads[id].died = step.number;
          return { kind, id, line };
        }
        const line = now[j++];
        return { kind, id: kind === 'same' ? before[i++].id : start(line), line };
      });
      const program = rows.filter(r => r.kind !== 'removed');
      program.filter(r => threads[r.id].code).forEach((r, k) => { threads[r.id].at[step.number] = k; });
      before = program;
      const count = kind => rows.filter(r => r.kind === kind && r.line.code).length;
      return { step, rows, added: count('added'), removed: count('removed') };
    });
    return { threads, steps };
  }
  return { follow };
})();
