/* The material of each layer: a color, a light tint for the code behind it, and a rock pattern as on a geological map.
   The pattern and the step number carry the identity too, so that color is never alone. */
(function () {
  const ROCKS = [
    { color: '#471b6b', tint: '#eadff7', ink: '#b99bd6', draw: '<path d="M0 .5H20M0 10.5H20M5 0V10M15 10V20"/>' },
    { color: '#2e78cb', tint: '#d8e7fa', ink: '#d5e7ff', fill: true, draw: '<circle cx="4" cy="5" r="1.3"/><circle cx="14" cy="3" r="1"/><circle cx="10" cy="11" r="1.3"/><circle cx="18" cy="13" r="1"/><circle cx="3" cy="16" r="1"/><circle cx="13" cy="18" r="1.2"/>' },
    { color: '#089478', tint: '#d0eee4', ink: '#d2fbef', draw: '<path d="M1 3H9M12 8H20M4 13H12M14 18H19M0 18H5"/>' },
    { color: '#ac7509', tint: '#f7e6c6', ink: '#fff0cf', draw: '<path d="M2 3l3 5 3-5M12 13l3 5 3-5"/>' },
    { color: '#641706', tint: '#f8dcd3', ink: '#e09a85', draw: '<path d="M0 .5H20M0 10.5H20M8 0L4 10M18 10L14 20"/>' },
    { color: '#525a09', tint: '#e8ecc2', ink: '#c3cd6a', draw: '<circle cx="5" cy="5" r="3"/><circle cx="15" cy="15" r="3"/><circle cx="15" cy="4.5" r="1.6"/><circle cx="4.5" cy="15" r="1.6"/>' },
    { color: '#893f67', tint: '#f8dbe9', ink: '#f2bcd7', draw: '<path d="M0 5q5-5 10 0t10 0M0 15q5-5 10 0t10 0"/>' },
  ];
  const rock = (age) => ROCKS[(age - 1) % ROCKS.length];
  const marks = (r) => '<g fill="' + (r.fill ? r.ink : 'none') + '" stroke="' + (r.fill ? 'none' : r.ink) + '" stroke-width="1" opacity=".75">' + r.draw + '</g>';

  function patterns(ages) {
    return ages.map((n) => {
      const r = rock(n);
      return '<pattern id="rock-' + n + '" width="20" height="20" patternUnits="userSpaceOnUse"><rect width="20" height="20" fill="' + r.color + '"/>' + marks(r) + '</pattern>';
    }).join('');
  }

  /* Granite, the bedrock: specks from a fixed sequence, so that it looks the same at each visit. */
  function granite() {
    let seed = 7;
    const next = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
    let specks = '';
    for (let i = 0; i < 210; i++) {
      const x = next() * 180, y = next() * 180, s = 0.8 + next() * 2.2;
      const color = ['#5d6474', '#2f3440', '#7b6a75', '#333945'][Math.floor(next() * 4)];
      const p = [0, 1, 2, 3].map((k) => (x + Math.cos(k * 1.6 + next()) * s).toFixed(1) + ' ' + (y + Math.sin(k * 1.6 + next()) * s).toFixed(1));
      specks += '<path fill="' + color + '" d="M' + p.join('L') + 'Z"/>';
    }
    return '<svg xmlns="http://www.w3.org/2000/svg" width="180" height="180"><g opacity=".8">' + specks + '</g></svg>';
  }

  const url = (svg) => 'url("data:image/svg+xml,' + encodeURIComponent(svg) + '")';

  function styles(ages) {
    return ':root{--granite-specks:' + url(granite()) + '}' + ages.map((n) => {
      const r = rock(n);
      return '[data-age="' + n + '"]{--rock:' + r.color + ';--tint:' + r.tint + ';--rock-pattern:' +
        url('<svg xmlns="http://www.w3.org/2000/svg" width="20" height="20">' + marks(r) + '</svg>') + '}';
    }).join('');
  }

  window.Rock = { rock, patterns, styles };
})();
