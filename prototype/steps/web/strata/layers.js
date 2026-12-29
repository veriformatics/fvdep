/* Which step wrote each line. Computed from the line changes of every step, from the first to the last. */
(function () {
  const count = (rows, age) => rows.filter((r) => r.kind === 'code' && (age === undefined || r.age === age)).length;

  function read(op) {
    let before = [];
    const programs = op.steps.map((step) => {
      const kinds = Lean.lineKinds(step.code);
      const html = Lean.highlight(step.code);
      const texts = step.code.split('\n');
      const rows = [];
      const change = [];
      let old = 0;
      const add = (age, state) => {
        const at = rows.length;
        const row = { age, kind: kinds[at], html: html[at], text: texts[at] };
        rows.push(row);
        change.push({ ...row, state });
      };
      if (step.change) {
        for (const line of step.change) {
          if (line.kind === 'removed') change.push({ ...before[old++], state: 'removed' });
          else add(line.kind === 'same' ? before[old++].age : step.number, line.kind);
        }
      } else texts.forEach(() => add(step.number, 'same'));
      if (rows.map((r) => r.text).join('\n') !== step.code || count(rows) !== step.lines) {
        console.warn('The line changes of ' + op.id + ' step ' + step.number + ' do not rebuild its program.');
      }
      before = rows;
      const changed = (state) => change.filter((r) => r.state === state && r.kind === 'code').length;
      return { step, rows, change, added: changed('added'), removed: changed('removed') };
    });
    const ages = op.steps.map((step, i) => ({
      number: step.number,
      title: step.title,
      /* Code lines of this age in each program. */
      left: programs.map((p) => count(p.rows, step.number)),
      wrote: count(programs[i].rows, step.number),
    }));
    return { op, programs, ages, lines: programs.map((p) => count(p.rows)) };
  }

  /* "Step 5 wrote 14 lines. Lines left: 8 in step 6, 7 in step 7." */
  function story(model, age) {
    const a = model.ages.find((x) => x.number === age);
    const at = model.ages.indexOf(a);
    const lines = (n) => n + (n === 1 ? ' line' : ' lines');
    let text = 'Step ' + age + ' wrote ' + lines(a.wrote) + '.';
    const later = a.left.slice(at + 1).map((n, i) => ({ n, step: model.programs[at + 1 + i].step.number }));
    if (!later.length) return text + ' It is the last step.';
    const end = later.findIndex((x) => x.n === 0);
    const alive = end < 0 ? later : later.slice(0, end);
    if (alive.length) {
      const parts = alive.map((x) => x.n + ' in step ' + x.step);
      text += ' Lines left: ' + parts.join(', ') + '.';
    }
    if (end >= 0) text += ' Step ' + later[end].step + ' removed ' + (alive.length ? 'the rest.' : 'all of them.');
    return text;
  }

  window.Layers = { read, story };
})();
