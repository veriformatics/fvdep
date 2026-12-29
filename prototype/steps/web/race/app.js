'use strict';
/* The page: the statement first, then the race, then the programs. */

const proofMark = (status) => h('span', { class: 'proof ' + (status === 'proven' ? 'proven' : 'open') },
  h('svg', { viewBox: '0 0 16 16', width: 16, height: 16, 'aria-hidden': 'true' },
    status === 'proven'
      ? [h('circle', { cx: 8, cy: 8, r: 8 }), h('path', { d: 'M4.2 8.3l2.6 2.6 5-5.6' })]
      : [h('circle', { class: 'ring', cx: 8, cy: 8, r: 7 }), h('path', { class: 'ring', d: 'M8 4v5M8 11v1.4' })]),
  status === 'proven' ? 'Proven' : status[0].toUpperCase() + status.slice(1));

const proofNote = (status) => (status === 'proven' ? 'A machine checked the proof.' : 'A machine has not accepted a proof for this yet.');

const operations = STEPS.operations;
const refsOf = (operation) => new Map(operation.statement.helpers.map((x) => [x.name, x.lean]));

/* ---- address ---- */

const read = () => {
  const [id, place] = decodeURIComponent(location.hash.slice(1)).split('/');
  const operation = operations.find((o) => o.id === id);
  if (!operation) return { operation: operations[0], step: 0, note: id && id !== 'main' ? 'There is no operation "' + id + '". This is ' + operations[0].id + '.' : null };
  if (place === 'growth' || place === 'race') return { operation, step: 0, section: place };
  const number = place === undefined || place === '' ? 0 : Number(place);
  const step = operation.steps.find((s) => s.number === number);
  if (number !== 0 && !step) {
    return { operation, step: 0, note: 'There is no step ' + place + '. ' + operation.id + ' has ' + operation.steps.length + (operation.steps.length === 1 ? ' step.' : ' steps.') };
  }
  return { operation, step: number };
};

/* ---- the statement ---- */

const bitsExample = (operation) => {
  const { example } = operation;
  const alphabet = (operation.statement.helpers.find((x) => x.name === 'alphabet') || { lean: '' }).lean.match(/"([^"]{64})"/);
  if (!alphabet || !example.bytes || example.bytes.length !== 3) return null;
  const row = example.bytes.map((b) => b.toString(2).padStart(8, '0')).join('');
  const groups = row.match(/.{6}/g);
  const symbols = groups.map((g) => alphabet[1][parseInt(g, 2)]);
  const letters = example.bytes.map((b) => String.fromCharCode(b));
  const forward = example.result === symbols.join('');
  if (!forward && example.input !== symbols.join('')) return null;
  const bytes = h('div', { class: 'cells bytes' }, letters.map((c, i) => h('span', {}, h('b', {}, c), ' byte ' + example.bytes[i])));
  const text = h('div', { class: 'cells symbols' }, symbols.map((c, i) => h('span', {}, h('b', {}, c), ' ' + parseInt(groups[i], 2))));
  const bits = h('div', { class: 'cells bits' }, groups.map((g) => h('span', {}, [...g].map((b) => h('i', {}, b)))));
  return h('figure', { class: 'example' }, h('figcaption', {}, 'Example: ' + example.input + ' gives ' + example.result),
    forward ? [bytes, bits, text] : [text, bits, bytes]);
};

const statementPart = (operation) => {
  const s = operation.statement;
  const refs = refsOf(operation);
  const more = (label, ...children) => h('details', {}, h('summary', {}, label), ...children);
  return h('section', { class: 'land statement', 'aria-labelledby': 'statement-title' }, h('div', { class: 'inner' },
    h('div', { class: 'say-it' },
      h('p', { class: 'task' }, operation.title + '. ' + operation.standard + '.'),
      h('h1', { id: 'statement-title', tabindex: -1 }, s.short),
      h('p', { class: 'says' }, s.says),
      bitsExample(operation) || h('p', { class: 'plain-example' }, 'Example: ' + operation.example.input + ' give ', h('code', { class: 'lean' }, operation.example.result), '.')),
    h('div', { class: 'prove-it' },
      h('div', { class: 'pair-head', 'aria-hidden': 'true' }, h('span', {}, 'In words'), h('span', {}, 'The same in Lean, which a machine can check')),
      h('ul', { class: 'pairs' }, s.clauses.map((c) => h('li', {}, h('p', {}, c.plain), h('pre', { tabindex: 0, 'aria-label': 'The same in Lean' }, Lean.block(c.lean, refs))))),
      h('div', { class: 'more' },
        more('Full statement in Lean', h('pre', { tabindex: 0, 'aria-label': 'The full statement' }, Lean.block(s.lean, refs)),
          h('pre', { tabindex: 0, 'aria-label': 'What correct means' }, Lean.block(s.correctLean, refs))),
        more('Definitions (' + s.helpers.length + ')', s.helpers.map((x) => h('pre', { tabindex: 0, 'aria-label': x.name }, Lean.block(x.lean, new Map([...refs].filter(([n]) => n !== x.name)))))),
        more(['Only one correct result ', proofMark(s.only.status)], h('p', {}, s.only.plain),
          h('pre', { tabindex: 0, 'aria-label': 'The theorem' }, Lean.block(s.only.statement))),
        s.library && more(['Same as the published version ', proofMark(s.library.status)], h('p', {}, s.library.plain + ' Its name is ' + s.library.id + '.'),
          h('pre', { tabindex: 0, 'aria-label': 'The theorem' }, Lean.block(s.library.statement)))))));
};

/* ---- one program ---- */

let showRemoved = false;

const codePart = (operation, step, previous) => {
  const { steps } = operation;
  const refs = refsOf(operation);
  const now = Lean.lines(step.code.replace(/\n$/, ''), refs);
  const before = previous ? Lean.lines(previous.code.replace(/\n$/, '')) : [];
  let a = 0, b = 0;
  const rows = step.change
    ? step.change.map(({ kind }) => {
      if (kind === 'same') b++;
      return h('span', { class: 'line ' + kind }, kind === 'removed' ? before[b++] : now[a++], '\n');
    })
    : now.map((nodes) => h('span', { class: 'line same' }, nodes, '\n'));
  const removed = step.change ? step.change.filter((c) => c.kind === 'removed').length : 0;
  const added = step.change ? step.change.filter((c) => c.kind === 'added').length : 0;
  const code = h('code', { class: 'lean marked' + (showRemoved ? ' with-removed' : '') }, rows);
  const copy = h('button', { type: 'button', class: 'quiet', id: 'copy', onclick: async () => {
    try { await navigator.clipboard.writeText(step.code); copy.textContent = 'Copied'; } catch { copy.textContent = 'Select the text to copy it'; }
    setTimeout(() => { copy.textContent = 'Copy program'; }, 1800);
  } }, 'Copy program');
  return h('div', { class: 'program' },
    h('div', { class: 'program-head' },
      previous
        ? [h('span', { class: 'legend' }, h('span', { class: 'plus', 'aria-hidden': 'true' }, '+'), Format.lines(added) + ' new in this step'),
          removed > 0 && h('label', { class: 'check' }, h('input', { type: 'checkbox', id: 'show-removed', checked: showRemoved, onchange: (e) => {
            showRemoved = e.currentTarget.checked; code.classList.toggle('with-removed', showRemoved);
          } }), 'Show the ' + Format.lines(removed) + ' it removes')]
        : h('span', { class: 'legend' }, steps.length > 1 ? 'The first program. Each later step starts from the one before.' : 'The first program, and the only one so far.'),
      copy),
    h('pre', { tabindex: 0, 'aria-label': 'Program of step ' + step.number }, code));
};

const stepPart = (operation, step) => {
  const steps = operation.steps;
  const i = steps.indexOf(step);
  const previous = steps[i - 1], next = steps[i + 1];
  const pager = (where) => h('nav', { class: 'pager', 'aria-label': 'Steps, ' + where },
    h('a', { id: 'previous-' + where, href: '#' + operation.id + (previous ? '/' + previous.number : ''), rel: 'prev' },
      h('span', {}, previous ? 'Previous step' : 'Back to'), h('b', {}, previous ? previous.title : 'The statement')),
    h('a', { id: 'next-' + where, href: '#' + operation.id + (next ? '/' + next.number : '/growth'), rel: 'next' },
      h('span', {}, next ? 'Next step' : 'After the last step'), h('b', {}, next ? next.title : 'Size and speed')));

  const figure = h('div', { class: 'boat-figure' });
  const facts = h('dl', { class: 'step-facts' });
  const fact = (name, value, ...notes) => h('div', {}, h('dt', {}, name), h('dd', {}, h('b', {}, value), notes.filter(Boolean).map((n) => h('span', {}, n))));
  const compare = (other, size) => {
    const a = step.speed[size], b = other && other.speed[size];
    if (!a || !b) return null;
    const r = a.megabytesPerSecond / b.megabytesPerSecond;
    if (Math.abs(r - 1) < 0.05) return 'About as fast as step ' + other.number;
    return Format.ratio(r > 1 ? r : 1 / r) + ' times ' + (r > 1 ? 'faster' : 'slower') + ' than step ' + other.number;
  };
  const fill = () => {
    const size = Race.size, m = size && step.speed[size];
    const more = previous ? step.lines - previous.lines : 0;
    facts.replaceChildren(...[
      fact('Length', Format.lines(step.lines), previous && (more === 0 ? 'The same as step ' + previous.number : Math.abs(more) + (more > 0 ? ' more' : ' fewer') + ' than step ' + previous.number)),
      m ? fact('Time for ' + Format.bytes(size), Format.time(milliseconds(step, size)), compare(previous, size), i > 1 && compare(steps[0], size))
        : fact(size ? 'Time for ' + Format.bytes(size) : 'Time', 'Not measured'),
      m && fact('Speed', Format.three(m.megabytesPerSecond) + ' megabytes each second'),
      m && fact('Memory of the whole process', m.memoryMiB + ' MiB'),
      fact('Data it works on', step.data[0].toUpperCase() + step.data.slice(1)),
    ].filter(Boolean));
  };
  fill();
  Race.onSize = fill;
  requestAnimationFrame(() => {
    const unit = Math.min(8, (figure.clientWidth - 24) / (Math.max(...steps.map((s) => s.lines)) + 6));
    figure.append(boat(step, unit, 24, true));
  });

  return h('section', { class: 'land step', 'aria-labelledby': 'step-title' }, h('div', { class: 'inner' },
    h('div', { class: 'step-head' }, card(step.number, 'big'),
      h('div', {}, h('h1', { id: 'step-title', tabindex: -1 }, step.title), h('p', {}, 'Step ' + step.number + ' of ' + steps.length + ' for ' + operation.id)),
      pager('top')),
    h('div', { class: 'about' },
      h('p', { class: 'idea' }, step.idea),
      h('p', {}, step.why),
      h('p', { class: 'learn' }, h('b', {}, 'New to understand: '), step.learn + '.'),
      figure,
      facts,
      h('div', { class: 'proof-part' }, h('p', {}, proofMark(step.proof.status), ' ' + proofNote(step.proof.status) +
        (step.proof.status === 'proven' ? ' This program always gives the one correct result.' : '')),
        h('details', {}, h('summary', {}, 'The theorem'), h('p', {}, step.proof.theorem + ', ' + step.proof.lines + ' lines of proof'),
          h('pre', { tabindex: 0, 'aria-label': 'The theorem' }, Lean.block(step.proof.statement))))),
    codePart(operation, step, previous),
    pager('end')));
};

const rulePart = (operation) => h('div', { class: 'rule' }, h('div', { class: 'inner' },
  h('p', {}, h('b', {}, 'The statement: '), operation.statement.short),
  h('a', { href: '#' + operation.id }, 'Read the statement')));

/* ---- the page ---- */

const main = document.getElementById('main');
const header = document.getElementById('top');
const scrolls = {};
let current = null;

const show = (first) => {
  const place = read();
  const { operation, step } = place;
  const kept = document.activeElement && document.activeElement !== document.body ? document.activeElement.id : null;
  const from = current;
  const y = scrollY;
  if (from && !from.step) scrolls[from.operation.id] = y;
  if (document.getElementById('definition').matches(':popover-open')) document.getElementById('definition').hidePopover();

  /* The statement, the race and the growth are one page: only the place on it changes. */
  const samePage = from && !from.step && !step && from.operation === operation;
  if (!samePage) {
    header.replaceChildren(h('div', { class: 'inner' }, h('a', { class: 'brand', href: '#' + operations[0].id }, 'fvdep steps'),
      h('nav', { 'aria-label': 'Operations' }, operations.map((o) => h('a', { id: 'op-' + o.id, href: '#' + o.id, title: o.title,
        'aria-current': o === operation ? (step ? 'true' : 'page') : null }, o.id)))));
    const course = Race.open(operation, step ? 'small' : 'full', step);
    main.replaceChildren(...(step
      ? [rulePart(operation), course, stepPart(operation, operation.steps.find((s) => s.number === step))]
      : [statementPart(operation), course, ...Growth.build(operation)]));
  }
  document.querySelector('.note')?.remove();
  if (place.note) main.prepend(h('p', { class: 'note', role: 'alert' }, place.note));
  document.title = (step ? 'Step ' + step + ', ' + operation.steps.find((s) => s.number === step).title : operation.title) + ' – fvdep steps';
  current = place;

  requestAnimationFrame(() => {
    const section = place.section && document.getElementById(place.section);
    const program = main.querySelector('.step');
    if (section) section.scrollIntoView();
    else if (step && from && from.step && from.operation === operation) scrollTo(0, Math.min(y, program.offsetTop));
    else if (!step && from && from.step && from.operation === operation) scrollTo(0, scrolls[operation.id] || 0);
    else scrollTo(0, 0);
    if (first) return;
    const same = kept && document.getElementById(kept);
    const heading = section ? section.querySelector('h2[tabindex]') : main.querySelector('h1');
    (same && !samePage ? same : heading || main).focus({ preventScroll: true });
  });
};

history.scrollRestoration = 'manual';
addEventListener('hashchange', () => show(false));
addEventListener('keydown', (event) => {
  if (event.altKey || event.ctrlKey || event.metaKey || event.shiftKey || !['ArrowLeft', 'ArrowRight'].includes(event.key)) return;
  if (event.target.closest('input, pre, [popover], .table-holder')) return;
  const { operation, step } = read();
  const number = step + (event.key === 'ArrowRight' ? 1 : -1);
  if (number < 0 || number > operation.steps.length) return;
  event.preventDefault();
  location.hash = operation.id + (number ? '/' + number : '');
});
show(true);
