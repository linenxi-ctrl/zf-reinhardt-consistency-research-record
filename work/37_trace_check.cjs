'use strict';

// Finite regression for Round 36. This only checks the combinatorial
// implications. No finite filter is used as an analogue of measurability.
const assert = require('node:assert/strict');
const stats = {
  coherent: 0, incompatibleWithoutMeeting: 0,
  pulled: 0, projectionTests: 0, separateOnly: 0
};

// Three available rows, two parameters, three positions per parameter.
// The chosen large sets meet pairwise, but their triple intersection is empty.
const live = [[0, 1], [1, 2], [0, 2]];
assert.equal(live[0].some(v => live[1].includes(v) && live[2].includes(v)), false);
const cut = (v, level) => v & ((1 << (2 * level)) - 1);
for (let x = 0; x < 64; x++) {
  for (let y = 0; y < 64; y++) {
    for (let z = 0; z < 64; z++) {
      const rows = [x, y, z];
      const slices = live.map(([a], i) => cut(rows[a], i + 1));
      const large = live.every(([, b], i) => cut(rows[b], i + 1) === slices[i]);
      if (large) {
        const joined = slices.reduce((a, b) => a | b, 0);
        for (let i = 0; i < 3; i++) assert.equal(cut(joined, i + 1), slices[i]);
        stats.coherent++;
      }
      // Singleton witnesses at each level need not give a coherent table.
      if (cut(x, 1) !== cut(y, 1) || cut(y, 2) !== cut(z, 2)) {
        stats.incompatibleWithoutMeeting++;
      }
    }
  }
}

// All increasing injections of a three-point order into a five-point
// order, all pairs of subsets, all possible designated target points.
function inverseImage(mask, map) {
  let result = 0;
  for (let i = 0; i < map.length; i++) if (mask & (1 << map[i])) result |= 1 << i;
  return result;
}
for (let a = 0; a < 5; a++) for (let b = a + 1; b < 5; b++) {
  for (let c = b + 1; c < 5; c++) {
    const map = [a, b, c];
    for (let s = 0; s < 32; s++) for (let t = 0; t < 32; t++) {
      const both = inverseImage(s, map) & inverseImage(t, map);
      assert.equal(both, inverseImage(s & t, map));
      for (let test = 0; test < 32; test++) {
        if (!(test & s & t)) assert.equal(inverseImage(test, map) & both, 0);
        stats.pulled++;
      }
    }
  }
}

// Four indices, three possible maps. Each has at least one bad index.
// A map handling the whole low group forces some bad index outside it.
// Checking indices separately cannot replace the simultaneous assumption.
const bits = 15;
for (let a = 0; a < bits; a++) for (let b = 0; b < bits; b++) {
  for (let c = 0; c < bits; c++) {
    const rows = [a, b, c], bad = ((~a) | (~b) | (~c)) & bits;
    for (let low = 0; low <= bits; low++) {
      if (rows.some(r => (r & low) === low)) {
        assert.notEqual(bad & ~low, 0);
        for (let projects = 0; projects <= bits; projects++) {
          if ((projects & bad) !== bad) continue;
          assert.notEqual(projects & ~low, 0);
          stats.projectionTests++;
        }
      } else if (((a | b | c) & low) === low && (bad & ~low) === 0) {
        stats.separateOnly++;
      }
    }
  }
}
for (const n of Object.values(stats)) assert.ok(n > 0);
console.log(stats);
