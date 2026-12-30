'use strict';

// Round 39. Finite regression for candidate-rule concentration and canonical
// first sides. This models principal ultrafilters, so it checks the set
// manipulations only and does not model a nonprincipal measure.
const assert = require('node:assert/strict');
const bits = n => Array.from({length:n}, (_, i) => i);
const has = (m, i) => ((m >>> i) & 1) !== 0;
const count = {covers: 0, concentrated: 0, canonical: 0, glued: 0, blocked: 0};
const X = 3, O = 4, S = 15;

// Principal filters at x=0 and a=0. A D-large set contains 0, and an
// N-large set contains 0. Every finite candidate cover therefore concentrates
// at the candidate which succeeds at endpoint 0.
for (let k = 1; k <= 4; k++) {
  for (let rules = 0; rules < (1 << (k * O)); rules++) {
    const good = i => a => has(rules, i * O + a);
    if (!bits(O).every(a => bits(k).some(i => good(i)(a)))) continue;
    count.covers++;
    const i0 = bits(k).find(i => good(i)(0));
    assert.notEqual(i0, undefined);
    assert.ok(good(i0)(0));
    count.concentrated++;
  }
}

// A relation R and a local second side H determine the canonical first side
// A(H) = {x : every z in H is related to x}. Any supplied first side is below
// this canonical one.
for (let relation = 0; relation < (1 << (X * O)); relation++) {
  for (let H = 1; H < (1 << O); H++) {
    const canonical = bits(X).filter(x => bits(O).every(z => !has(H, z) || has(relation, x * O + z)));
    for (let A = 0; A < (1 << X); A++) {
      const rectangle = bits(X).every(x => !has(A, x) || bits(O).every(z => !has(H, z) || has(relation, x * O + z)));
      if (rectangle) {
        assert.ok(canonical.includes(0) || !has(A, 0));
        for (const x of bits(X)) if (has(A, x)) assert.ok(canonical.includes(x));
        count.canonical++;
      }
    }
  }
}

// If a candidate rule is good at the N-support point 0, its canonical first
// side and its second side already give a global finite rectangle.
for (let relation = 0; relation < (1 << (X * O)); relation++) {
  for (let H = 1; H < (1 << O); H++) {
    const A = bits(X).filter(x => bits(O).every(z => !has(H, z) || has(relation, x * O + z)));
    if (!A.includes(0)) { count.blocked++; continue; }
    assert.ok(bits(X).every(x => !A.includes(x) || bits(O).every(z => !has(H, z) || has(relation, x * O + z))));
    count.glued++;
  }
}

for (const [name, value] of Object.entries(count)) assert.ok(value > 0, name);
console.log(JSON.stringify(count));
