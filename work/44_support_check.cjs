'use strict';
// Finite predicate calculations only. No finite model of an elementary
// embedding, infinite cardinal arithmetic, or a nonprincipal measure.
const assert = require('node:assert/strict');
const seq = n => Array.from({length:n}, (_,i) => i);
const sub = (x,y) => (x & y) === x;
const bit = (d,i) => (d >> i) & 1;
const digits = (v,b,n) => seq(n).map(i => Math.floor(v / (b ** i)) % b);
const fail = Object.create(null);
let merged = 0, functions = 0, restrictions = 0;

// The inverse exists on the specified set iff every binary function
// on the rows restricted to it factors through the labels.
for (let code=0; code<3**4; ++code) {
  const a = digits(code,3,4);
  const d = a.map((y,i) => a.slice(0,i).filter(t => t===y).length);
  for (let S=1; S<16; ++S) {
    const rows = seq(4).filter(i => bit(S,i));
    const inj = new Set(rows.map(i => a[i])).size === rows.length;
    const g = seq(3).map(y => rows.find(i => a[i]===y) ?? 0);
    assert.equal(rows.every(i => g[a[i]]===i), inj);
    const left = seq(4**3).some(n => {
      const h = digits(n,4,3);
      return rows.every(i => h[a[i]]===i);
    });
    assert.equal(left,inj);
    const split = seq(16).every(f => seq(8).some(h =>
      rows.every(i => bit(f,i)===bit(h,a[i]))));
    assert.equal(split, inj);
    if (rows.every(i => d[i]===d[rows[0]])) assert(inj);
    if (inj && rows.every(i => d[i]>=a[i])) fail.positionConverse = true;
    functions++;
  }
}

// p(A) = union of the rows indexed by A. Tables are arbitrary subfamilies
// of singleton supports. Several different supports can witness one query.
for (let code=0; code<8**3; ++code) {
  const row = digits(code,8,3);
  const p = A => row.reduce((v,z,i) => v | (bit(A,i) ? z : 0),0);
  for (let B=1; B<8; ++B) for (let T=1; T<8; ++T) {
    if (!seq(3).every(b => !bit(B,b) || seq(3).some(i => bit(T,i) && bit(row[i],b))))
      continue;
    assert(sub(B,p(T)));
    if (!row.some(r => sub(B,r))) fail.singletonTooSmall = true;
    merged++;
  }
}

// Seven allowed middle inputs (subsets of three elements of size <= 2).
// P is the range of p. q on those inputs takes values in P({0,1}).
// A cofinal image must cover the largest output, 3. The least possible
// img agreeing on P is zero off P, which tests use of *only* range data.
const mid = seq(7);
const families = seq(128).map(code => {
  const P = mid.filter(b => bit(code,b));
  return {P,cof:mid.every(b => P.some(c => sub(b,c))),
          points:P.reduce((x,y) => x|y,0)===7};
});
for (let code=0; code<4**7; ++code) {
  const q = digits(code,4,7);
  const mono = mid.every(b => mid.every(c => !sub(b,c) || sub(q[b],q[c])));
  const covers = q.includes(3);
  for (const {P,cof,points} of families) {
    const img = mid.map(b => P.includes(b) ? q[b] : 0);
    const ok = img.includes(3);
    if (cof && mono && covers) {
      assert(ok);
      for (const b of mid) for (const z of [1,2]) {
        if (sub(z,q[b])) assert(P.some(c => sub(b,c) && sub(z,img[c])));
      }
      restrictions++;
    }
    if (!ok && covers && cof && !mono) fail.needMonotonicity = true;
    if (!ok && covers && mono && !cof && points) fail.needJointCoverage = true;
    if (!ok && !covers && mono && cof) fail.needSecondCoverage = true;
    if (cof && mono && covers && P.length<mid.length && img.some((v,b) => v!==q[b]))
      fail.agreementOnlyOnRange = true;
  }
}
// Dropping evaluation: constant full q and constant empty img.
const P = [3,5,6], q = mid.map(() => 3), img = mid.map(() => 0);
assert(mid.every(b => P.some(c => sub(b,c))));
assert(q.includes(3) && !img.includes(3) && P.every(b => q[b]!==img[b]));
fail.needEvaluation = true;
assert.equal(functions,1215);
assert(merged>0 && restrictions>0);
for (const key of ['positionConverse','singletonTooSmall','needMonotonicity',
        'needJointCoverage','needSecondCoverage','agreementOnlyOnRange','needEvaluation'])
  assert.equal(fail[key],true, key);
console.log('44: recovery restrictions='+functions+', merged tables='+merged+
  ', cofinal transfers='+restrictions+', diagnostic cases='+Object.keys(fail).length);
console.log('44: PASS ('+Object.keys(fail).join(', ')+')');
