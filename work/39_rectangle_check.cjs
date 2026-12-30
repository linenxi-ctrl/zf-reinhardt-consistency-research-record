'use strict';

// Round 38. Finite tests of the set manipulations, not of nonprincipal
// measures, unboundedness on infinite ordinals, or elementary embeddings.
const assert = require('node:assert/strict');
const seq = n => Array.from({length: n}, (_, i) => i);
const pick = (mask, i) => (mask >>> i) & 1;
const bits = (n, ok) => seq(n).reduce((m, i) => m | (ok(i) ? 1 << i : 0), 0);
const contains = (s, a) => (s & a) === a;
const count = {
  boxes: 0, fixedSwap: 0, movingFailure: 0, glued: 0, emptyLimit: 0,
  uniformLabels: 0, firstDifference: 0, missesWithoutBound: 0, pullback: 0,
  firstCovers: 0, strictOvercount: 0
};

// A finite proper filter consists of all supersets of a nonempty support.
// Enumerate ALL rectangles independently of the maximal intersection.
const masks = seq(16);
const indices = seq(4);
const covers = masks.map(s => masks.filter(m => contains(m, s)));
const top = 15;
for (let code = 0; code < 65536; ++code) {
  const r = indices.map(x => (code >>> (4 * x)) & top);
  // At each prefix list representatives by first appearance. The
  // smallest prefix of this list covering d need not minimize the size
  // among arbitrary sublists. Its length cannot fall at the next level.
  const levels = seq(5).map(b => {
    const sub = r.map(row => row & ((1 << b) - 1));
    const ordered = [...new Set(sub)];
    return {sub, ordered, q: sub.map(value => ordered.indexOf(value))};
  });
  const columns = masks.map(h => bits(4, x => contains(r[x], h)));
  const commons = masks.map(a => r.reduce((s, t, x) => pick(a, x) ? s & t : s, top));
  for (let d = 1; d <= top; ++d) {
    let prev = 0;
    for (const {sub, ordered, q} of levels) {
      const cut = seq(ordered.length + 1).find(t =>
        indices.every(x => !pick(d, x) || ordered.slice(0, t).includes(sub[x])));
      const support = indices.filter(x => pick(d, x));
      const width = new Set(support.map(x => sub[x])).size;
      assert.equal(cut, 1 + Math.max(...support.map(x => q[x])));
      assert.ok(prev <= cut && width <= cut);
      if (cut > width) count.strictOvercount++;
      prev = cut;
      count.firstCovers++;
    }
    const good = bits(4, y => contains(columns[1 << y], d));
    const max = Math.max(...covers[d].map(a => commons[a]));
    assert.equal(good, max);
    for (const h of masks) {
      // Existence of a first side in the filter with this second side.
      const box = covers[d].some(a => contains(commons[a], h));
      assert.equal(box, contains(columns[h], d));
      assert.equal(box, contains(good, h));
      count.boxes++;
    }
    // Each label is the position of a distinct row in the sorted list.
    // Minimization and its uniform-projection consequence.
    const values = [...new Set(r)].sort((x, y) => x - y);
    const labels = r.map(row => values.indexOf(row));
    const images = covers[d].map(a =>
      labels.reduce((s, i, x) => pick(a, x) ? s | (1 << i) : s, 0));
    const size = m => m.toString(2).replaceAll('0', '').length;
    const min = Math.min(...images.map(size));
    for (const image of images) if (size(image) === min) {
      for (const other of images) {
        assert.equal(size(image & other), min);
        count.uniformLabels++;
      }
    }
  }
}

// Each source is a 3 by 3 subrelation of an arbitrary target 4 by 4
// relation. The extra row x=3 is a seed, not in the source domain.
// Test commuting against principal evaluations at y on the right, after
// independently pulling back the three columns along the point map.
// The substituted section is computed from the target, not from its
// restriction to the source. This checks the section identity alone.
for (let code = 0; code < 65536; ++code) {
  const target = indices.map(x => (code >>> (4 * x)) & top);
  const atSeed = target[3];
  for (const map of [[0,1,2], [0,2,3], [1,2,3], [0,1,3]]) {
    const cols = map.map(z => bits(4, x => pick(target[x], z)));
    const afterSeed = bits(3, y => pick(cols[y], 3));
    for (let y = 0; y < 3; ++y) {
      const lhs = pick(atSeed, y);
      const rhs = pick(afterSeed, y);
      if (map[y] === y) {
        assert.equal(lhs, rhs);
        count.fixedSwap++;
      } else if (lhs !== rhs) count.movingFailure++;
    }
  }
}

// Pool by the intersection of two selected local rectangles. Both first
// sides must contain the support. Their common hits survive, but mere
// nonemptiness of the second sides does not survive this pooling rule.
for (let a = 1; a <= top; ++a) for (let b = 1; b <= top; ++b) {
  for (let d = 1; d <= top; ++d) if (contains(a, d) && contains(b, d)) {
    for (let h = 1; h <= top; ++h) for (let k = 1; k <= top; ++k) {
      const relation = indices.map(x => (pick(a, x) ? h : 0) | (pick(b, x) ? k : 0));
      const first = a & b, second = h & k;
      assert.ok(contains(first, d));
      for (const x of indices) if (pick(first, x)) assert.ok(contains(relation[x], second));
      if (second === 0) count.emptyLimit++;
      count.glued++;
    }
  }
}

// Local-to-full implication. At the least common cutoff every failed
// candidate is distinguished, even though a shorter prefix can match.
for (let r = 0; r < 64; ++r) for (let s = 0; s < 64; ++s) {
  for (let t = 0; t < 64; ++t) {
    if (r === s || r === t) continue;
    const first = v => 32 - Math.clz32(v & -v);
    const p = Math.max(first(r ^ s), first(r ^ t));
    const fits = b => [s, t].some(x => ((x ^ r) & ((1 << b) - 1)) === 0);
    assert.ok(!fits(p));
    assert.ok(fits(p - 1));
    if (fits(3)) count.missesWithoutBound++;
    count.firstDifference++;
  }
}

// Pull back by an increasing injection, fill excluded rows by the full
// set. A hit in the pulled-back table transports only on the good rows.
for (let code = 0; code < 4096; ++code) {
  const rows = seq(3).map(x => (code >>> (4 * x)) & top);
  for (const h of masks) {
    const map = indices.filter(z => pick(h, z));
    if (map.length !== 2) continue;
    for (let j = 1; j < 8; ++j) {
      const pulled = rows.map((row, a) => pick(j, a) ? bits(2, z => pick(row, map[z])) : 3);
      for (let e = 1; e < 4; ++e) {
        const hit = bits(3, a => contains(pulled[a], e));
        const img = map.reduce((s, z, i) => pick(e, i) ? s | (1 << z) : s, 0);
        assert.equal(j & hit, j & bits(3, a => contains(rows[a], img)));
        count.pullback++;
      }
    }
  }
}
for (const k of Object.keys(count)) assert.ok(count[k] > 0, k);
console.log('Round 38 finite checks passed', count);
