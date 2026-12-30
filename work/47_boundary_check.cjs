'use strict';
// Round 47 finite regression checks.
// These tests model only the abstract boundary steps. They do not model
// class embeddings, full ultrafilters, ZF choice, or consistency.
const assert = require('node:assert/strict');
const seq = n => Array.from({length:n}, (_, i) => i);

let imageCases = 0;
let minimumCases = 0;
let selectorCases = 0;
let representativeCases = 0;
let missingInputs = 0;

// A non-injective image of a large row set is still large after pushforward.
// The inclusion I subset a^{-1}[a''I] is the only fact used here.
for (let m = 1; m <= 9; m++) {
  for (let mask = 1; mask < (1 << m); mask++) {
    const I = seq(m).filter(i => (mask >> i) & 1);
    const a = i => (3 * i + 1) % Math.max(1, Math.ceil(m / 2));
    const A = new Set(I.map(a));
    assert(I.every(i => A.has(a(i))));
    imageCases++;
  }
}

// In a finite ordinal, the least member of every nonempty fiber is unique.
// This is the finite shadow of reading the least row in the well-ordered mu.
for (let m = 1; m <= 8; m++) {
  for (let modulus = 1; modulus <= m; modulus++) {
    const rows = seq(m);
    const fibers = new Map();
    rows.forEach(i => {
      const alpha = i % modulus;
      if (!fibers.has(alpha)) fibers.set(alpha, []);
      fibers.get(alpha).push(i);
    });
    for (const [alpha, fiber] of fibers) {
      const least = Math.min(...fiber);
      assert.equal(fiber[0], least);
      assert(fiber.every(i => least <= i));
      assert.equal(rows.filter(i => i % modulus === alpha).length, fiber.length);
      minimumCases++;
    }
  }
}

// If an actual selector is supplied, equal selected sequences have equal
// endpoints. The script records the selector as an input, never constructs it.
for (let theta = 1; theta <= 6; theta++) {
  for (let x = 0; x < 12; x++) {
    const selected = seq(theta).map(i => x + i);
    for (let y = 0; y < 12; y++) {
      const other = seq(theta).map(i => y + i);
      if (selected.every((v, i) => v === other[i])) assert.equal(x, y);
      selectorCases++;
    }
  }
}

// If actual representatives are supplied, a common strict upper bound defeats
// cofinality. The script never selects representatives from quotient fibers.
for (let theta = 1; theta <= 8; theta++) {
  const reps = seq(theta).map(i => 2 * i + 1);
  const upper = 2 * theta + 1;
  assert(reps.every(v => v < upper));
  assert(!reps.some(v => upper < v));
  representativeCases++;
}

// Explicitly record the two missing set-level inputs.
const hasCofinalSelector = false;
const hasQuotientSection = false;
assert.equal(hasCofinalSelector, false);
assert.equal(hasQuotientSection, false);
missingInputs = 2;

const result = {imageCases, minimumCases, selectorCases, representativeCases, missingInputs};
console.log('47: PASS', result);
