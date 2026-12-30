'use strict';

// Finite order checks for Round 35. No simulation of elementary embeddings.
const assert = require('node:assert/strict');
const base = 6, steps = 5, width = 4;
const stats = { chains: 0, ceilings: 0, traces: 0, words: 0, increasingMaps: 0, transports: 0 };

function ceiling(row) {
  const values = new Int32Array(row.length);
  let right = -1;
  for (let i = row.length - 1; i >= 0; i--) {
    if (row[i]) right = i;
    values[i] = right;
  }
  return values;
}

function changes(readings) {
  let out = 0;
  for (let i = 1; i < readings.length; i++) {
    assert.ok(readings[i] <= readings[i - 1]);
    if (readings[i] < readings[i - 1]) out |= 1 << (i - 1);
  }
  return out;
}

// Enumerate the rows themselves, then test the predicted formula by
// independent comparison with the first available number to the right.
for (let key = 0; key < steps ** (base - 2); key++) {
  let n = key;
  const arrival = [0];
  for (let d = 1; d < base - 1; d++) {
    arrival.push(n % steps);
    n = Math.floor(n / steps);
  }
  arrival.push(0);
  const digits = [], blocks = [], long = [];
  for (let i = 0; i < steps; i++) {
    const row = arrival.map(k => k <= i);
    digits.push(ceiling(row));
    const valid = Array.from({ length: base ** width }, (_, x) => {
      for (let j = 0; j < width; j++) {
        if (!row[x % base]) return false;
        x = Math.floor(x / base);
      }
      return true;
    });
    blocks.push(ceiling(valid.slice(0, base ** (width - 1))));
    long.push(ceiling(valid));
  }
  for (let y = 0; y < base ** width; y++) {
    const x = Math.floor(y / base), q = y % base;
    const sx = blocks.map(r => r[x]), sq = digits.map(r => r[q]);
    const sy = long.map(r => r[y]);
    for (let i = 0; i < steps; i++) {
      const predicted = base * sx[i] + (sx[i] === x ? sq[i] : 0);
      assert.equal(sy[i], predicted);
      stats.ceilings++;
    }
    const first = sx.indexOf(x);
    const later = ~((1 << first) - 1);
    assert.equal(changes(sy), changes(sx) | (changes(sq) & later));
    stats.traces++;
  }
  for (let mask = 1; mask < 1 << (steps - 1); mask++) {
    let word = 0, feasible = true;
    for (let stage = 1; stage < steps; stage++) {
      if (!(mask & (1 << (stage - 1)))) continue;
      const d = arrival.findIndex((_, q) => changes(digits.map(r => r[q])) === (1 << (stage - 1)));
      if (d < 0) { feasible = false; break; }
      word = word * base + d;
    }
    if (feasible) {
      assert.equal(changes(long.map(r => r[word])), mask);
      stats.words++;
    }
  }
  stats.chains++;
}

// Every strictly increasing map on six inputs with increments 1, 2 or 3.
// In this finite two-order model the output row contains k(a), g(a)
// exactly for available inputs a. Its downward inverse lands in the input row.
const size = 6;
for (let key = 0; key < 3 ** size; key++) {
  let n = key, prev = -1;
  const g = [], k = [];
  for (let i = 0; i < size; i++) {
    k.push(prev + 1);
    prev += 1 + n % 3;
    g.push(prev);
    n = Math.floor(n / 3);
  }
  for (let mask = 0; mask < 1 << (size - 1); mask++) {
    const input = g.map((_, x) => x === size - 1 || !!(mask & (1 << x)));
    const output = new Array(prev + 1).fill(false);
    for (let x = 0; x < size; x++) if (input[x]) {
      output[k[x]] = true;
      output[g[x]] = true;
    }
    const s = ceiling(input), t = ceiling(output);
    for (let x = 0; x < size; x++) {
      assert.equal(t[g[x]], s[x] === x ? g[x] : k[s[x]]);
      stats.transports++;
    }
  }
  stats.increasingMaps++;
}

// Restrict to a suborder containing all readings of x. Require the top
// in each suborder so its first available point always exists.
// If an intermediate reading is omitted, record a counterexample to
// transferring the entire trace from just the first and last readings.
stats.compressed = 0;
stats.missingIntermediate = 0;
const points = 7, heights = 4;
for (let key = 0; key < heights ** (points - 1); key++) {
  const at = Array.from({ length: points }, (_, i) =>
    i === points - 1 ? 0 : Math.floor(key / heights ** i) % heights);
  const rows = Array.from({ length: heights }, (_, i) => at.map(t => t <= i));
  const full = rows.map(ceiling);
  for (let mask = 0; mask < 1 << (points - 1); mask++) {
    const suborder = at.map((_, x) => x).filter(x => x === points - 1 || (mask & (1 << x)));
    const reduced = rows.map(row => ceiling(suborder.map(x => row[x])));
    for (let q = 0; q < suborder.length; q++) {
      const x = suborder[q], original = full.map(r => r[x]);
      if (!suborder.includes(original[0])) continue;
      const low = reduced.map(r => r[q]);
      if (!original.every(y => suborder.includes(y))) {
        if (changes(original) !== changes(low)) stats.missingIntermediate++;
        continue;
      }
      for (let i = 0; i < heights; i++) assert.equal(suborder[low[i]], original[i]);
      assert.equal(changes(original), changes(low));
      stats.compressed++;
    }
  }
}
assert.ok(stats.compressed > 0 && stats.missingIntermediate > 0);
console.log(stats);
