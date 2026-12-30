'use strict';

// Finite regression checks for OrdinalHulls, FiniteDepthBound and ClubSampling.
// Each of 0,...,7 enters a growing set at one of four stages.
// The common maximum 8 is present at every stage.
const assert = require('node:assert/strict');
const counts = { chains: 0, comparisons: 0, depthChecks: 0, subseries: 0 };
const points = Array.from({ length: 9 }, (_, i) => i);
const stages = [0, 1, 2, 3];

function record(rows, x) {
  const pos = rows.map(row => row.findIndex(y => y >= x));
  const values = pos.map((p, i) => rows[i][p]);
  const times = stages.filter(i => i > 0 && values[i] < values[i - 1]);
  const code = [pos[0]];
  for (const i of times) code.push(i, pos[i]);
  // The end marker is larger than every real pair.
  while (code.length < 7) code.push(4, 9);
  return { values, times, code };
}

for (let key = 0; key < 4 ** 8; key++) {
  const entry = points.map(x => (key >>> (2 * x)) & 3);
  const rows = stages.map(i => points.filter(x => entry[x] <= i));
  const traces = points.map(x => record(rows, x));
  for (const x of points) {
    const { values, times, code } = traces[x];
    if (x > 0) {
      const left = traces[x - 1].code;
      const first = left.findIndex((v, i) => v !== code[i]);
      assert.ok(first >= 0 && left[first] < code[first], 'lex ' + key + '/' + x);
      counts.comparisons++;
    }
    for (const [n, y] of [...new Set(values)].entries()) {
      assert.equal(traces[y].times.length, n, 'depth ' + key + '/' + x);
      counts.depthChecks++;
    }
    for (const cuts of [[0, 3], [0, 1, 3], [0, 2, 3], stages]) {
      let drops = 0;
      let occupied = 0;
      for (let k = 1; k < cuts.length; k++) {
        const a = cuts[k - 1], b = cuts[k];
        if (values[a] > values[b]) drops++;
        if (times.some(t => a < t && t <= b)) occupied++;
      }
      assert.equal(drops, occupied, 'subseries ' + key + '/' + x);
      counts.subseries++;
    }
  }
  counts.chains++;
}
console.log(counts);
