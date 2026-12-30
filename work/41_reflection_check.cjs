'use strict';
// Finite checks of implications only. No stationary sets or elementary maps.
const assert = require('node:assert/strict');
const range = n => Array.from({length:n}, (_,i)=>i);
const has = (mask,i) => ((mask >> i) & 1) !== 0;
const maskOf = xs => xs.reduce((m,i)=>m|(1<<i),0);
let canon=0, patterns=0, stable=0, badRule=0;
// One rule, distinct first sides. The last column of a finite order is used
// only to test a nonempty tail, never as a surrogate for a limit ordinal.
for (let n=2;n<=16;n++) {
  const rows=range(n).map(i=>maskOf(range(n).filter(z=>z>=i)));
  const seen=new Set();
  for (let a=1;a<=n;a++) {
    const h=1<<(a-1);
    const first=maskOf(range(n).filter(i=>(rows[i]&h)===h));
    assert.equal(first,(1<<a)-1);
    assert(has(first,0));
    seen.add(first); canon++;
  }
  assert.equal(seen.size,n);
  badRule++;
}
// Nonempty exclusion patterns. Complement of each position block contains
// each set indexed by a member of the pattern.
for(let code=0;code<1<<16;code++){
  const cols=range(4).map(z=>(code>>4*z)&15);
  const pos=range(4);
  let kept=15;
  for(const p of new Set(cols)) if(p) {
    const other=maskOf(pos.filter(z=>cols[z]!==p));
    for(const i of pos) if(has(p,i)) {
      const Ci=maskOf(pos.filter(z=>!has(cols[z],i)));
      assert.equal(Ci & other,Ci);
    }
    kept &= other; patterns++;
  }
  assert.equal(kept,maskOf(pos.filter(z=>cols[z]===0)));
}
// A bound on every candidate next point forces the associated hit
// at all tested lower bounds. Inspect all nonempty families of nonempty
// subsets of four points, without selecting a preferred candidate.
const pos=range(4);
for(let family=1;family<1<<15;family++){
  const H=range(15).filter(i=>has(family,i)).map(i=>i+1);
  for(let l=-1;l<3;l++){
    const next=H.map(h=>pos.find(z=>l<z&&has(h,z)));
    if(next.includes(undefined))continue;
    const f=Math.max(...next)+1;
    for(let z=f+1;z<=5;z++){
      assert(H.every(h=>pos.some(t=>l<t&&t<z&&has(h,t))));
      stable++;
    }
  }
}
console.log({canon,badRule,patterns,stable});
