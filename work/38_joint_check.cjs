'use strict';

// Round 37. Exhaustive implications on finite rows, not models of ZF(j).
const assert = require('node:assert/strict');
const stats = {
  normalized: 0, wrongIfNormalizedEarly: 0, wrongIfLabelOmitted: 0,
  localFailures: 0, failureColors: 0, blockAloneInsufficient: 0,
  comparisonTransfers: 0, intermediatePointMustChange: 0,
  intervals: 0, diagonal: 0
};
const indices = n => Array.from({length:n}, (_, i) => i);
const bit = (m, i) => (m >>> i) & 1;
const pop = m => m ? 1 + pop(m & (m - 1)) : 0;
const selectedMeet = (rows, selection, top) =>
  rows.reduce((m, row, i) => bit(selection, i) ? (m & row) : m, top);

// At height h call a finite restriction acceptable if it contains h-1.
// The required input is that each selected row passes at the LOWER cutoff.
// A row failing there is ignored, precisely as in N_tau.
function normalize(mask, h) {
  const top = (1 << h) - 1;
  return bit(mask, h - 1) ? (mask & top) : top;
}
for (let code = 0; code < 32 ** 3; code++) {
  const rows = indices(3).map(i => (code >>> (5 * i)) & 31);
  const table = [...new Set(rows)];
  const p = rows.map(row => table.indexOf(row));
  for (let s = 0; s < 8; s++) {
    const goal = selectedMeet(rows, s, 7);
    if (!bit(goal, 2)) continue;
    const t = Math.max(0, ...p.map((r, i) => bit(s, i) ? r + 1 : 0));
    const fold = (limit, early) => table.slice(0, limit).reduce((b, row) =>
      b & normalize(early ? normalize(row, 5) : row, 3), 7);
    const safe = fold(t, false);
    assert.equal(safe & goal, safe);
    assert.ok(bit(safe, 2));
    stats.normalized++;
    if (fold(t, true) & ~goal) stats.wrongIfNormalizedEarly++;
    if (t && (fold(t - 1, false) & ~goal)) stats.wrongIfLabelOmitted++;
  }
}

// Four rows, four points, nested blocks. A local successful witness
// consists of two surviving trace points. Outside points may disagree.
// Compress a failure by selecting one excluding row per missing trace point.
// Reuse only the witness found at the FIRST occurrence of each color.
const colors = new Map();
const blockOnly = new Map();
const blocks = [1, 3, 15];
for (let code = 0; code < 16 ** 4; code++) {
  const rows = indices(4).map(i => (code >>> (4 * i)) & 15);
  const meets = indices(16).map(j => selectedMeet(rows, j, 15));
  for (const trace of [7, 11, 13, 14]) {
    const fails = j => pop(trace & meets[j]) < 2;
    if (!fails(15)) continue;
    const n = blocks.findIndex(fails);
    assert.ok(n >= 0);
    const block = blocks[n];
    let witness = 0;
    for (let z = 0; z < 4; z++) {
      if (!bit(trace, z) || bit(meets[block], z)) continue;
      const i = rows.findIndex((row, k) => bit(block, k) && !bit(row, z));
      assert.ok(i >= 0);
      witness |= 1 << i;
    }
    assert.equal(trace & meets[block], trace & meets[witness]);
    assert.ok(pop(witness) <= pop(trace));
    assert.ok(fails(witness));
    let W = 0;
    for (let j = 0; j <= block; j++) {
      if (!(j & ~block) && fails(j)) W |= 1 << j;
    }
    const color = n + '/' + W;
    if (!colors.has(color)) colors.set(color, witness);
    const first = colors.get(color);
    assert.ok(fails(first));
    assert.ok(fails(first | 8));
    if (!blockOnly.has(n)) blockOnly.set(n, witness);
    if (!fails(blockOnly.get(n))) stats.blockAloneInsufficient++;
    stats.localFailures++;
  }
}
stats.failureColors = colors.size;

// Equal comparison patterns preserve cofinal sublists. In the finite case
// cofinality simply means reaching the maximum. It need not preserve
// actual interior points of the intersection.
const selectors = new Map();
for (let code = 0; code < 6 ** 4; code++) {
  const v = indices(4).map(i => Math.floor(code / 6 ** i) % 6);
  const key = v.flatMap(x => v.map(y => Number(x <= y))).join('');
  if (!selectors.has(key)) selectors.set(key, v.indexOf(Math.max(...v)));
  assert.equal(v[selectors.get(key)], Math.max(...v));
  stats.comparisonTransfers++;
}
for (let a = 0; a < 16; a++) {
  for (let b = 0; b < 16; b++) {
    if ((a & b) && (a & ~b)) stats.intermediatePointMustChange++;
  }
}

// For every pair of small functions, check that a common closure point u
// forces the inequality for the whole interval when j(a) > u.
for (let code = 0; code < 4 ** 8; code++) {
  const vals = indices(4).map(x => Math.max((code >>> (2*x)) & 3, (code >>> (2*x+8)) & 3));
  for (let u = 1; u <= 4; u++) {
    if (Math.max(...vals.slice(0,u)) >= u) continue;
    for (let a = 0; a < u; a++) {
      const jump = x => x + u + 1 - a;
      for (let x = a; x < u; x++) assert.ok(vals[x] < jump(x));
      stats.intervals++;
    }
  }
}

// C_i = {y : y <= i or j(i) < y}. For strictly increasing maps to a
// larger finite chain the full meet equals the diagonal meet of tails.
function checkDiagonal(values, bound) {
  if (values.length < 5) {
    for (let t = bound; t < 10; t++) checkDiagonal([...values,t],t+1);
    return;
  }
  for (let y = 0; y <= 5; y++) {
    const full = values.every((v,i) => y <= i || v < y);
    const diag = values.slice(0,y).every(v => v < y);
    assert.equal(full,diag);
    const misses = indices(5).filter(i => i < y && values[i] >= y);
    if (!full) assert.equal(Math.max(...misses) + 1, y);
    stats.diagonal++;
  }
}
checkDiagonal([],0);
for (const [name, count] of Object.entries(stats)) assert.ok(count > 0, name);
console.log(JSON.stringify(stats));
