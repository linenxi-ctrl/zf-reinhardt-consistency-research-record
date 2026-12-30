'use strict';
// Finite checks of the order calculations. Not a finite elementary
// embedding or a model of the measure hypotheses.
const assert = require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i);
const digits=(n,b,k)=>seq(k).map(i=>Math.floor(n/(b**i))%b);
const bit=(n,i)=> (n>>i)&1;
const subsets=(n,size)=>seq(n).filter(i=>bit(size,i));
let layers=0,quotients=0,pairs=0,tests=0,intersectionFails=0,common=0;

// In a finite stratified wellorder two records may denote the same point.
// Collapse by strict comparisons including a marker. The first-level and
// position pair is injective but summing the layer lengths overcounts.
for(let n=1;n<=7;n++)for(let k=0;k<3**n;k++){
  const stage=digits(k,3,n);
  const H=seq(3).map(m=>seq(n).filter(i=>stage[i]<=m));
  const codes=stage.map((m,i)=>m*n+H[m].indexOf(i));
  assert.equal(new Set(codes).size,n);
  const terms=H.flat().concat([n]);
  const mark=terms.length-1;
  const cmp=terms.map(x=>terms.map(y=>x<y));
  let reps=[];
  for(const i of seq(terms.length)) if(cmp[i][mark]){
    if(reps.every(l=>cmp[i][l]||cmp[l][i]))reps.push(i);
  }
  assert.equal(reps.length,n);
  layers++;
}
// Principal evaluations on a small product, restricted on purpose.
// Test equivalence, order reflection and the first missing position.
const P=seq(24).map(code=>[code%2,Math.floor(code/2)%3,Math.floor(code/6)]);
for(const b of seq(3)){
  for(let r=1;r<=b+2;r++){
    const allowed=P.filter(f=>f[b]<r);
    const ranks=new Set(allowed.map(f=>f[b]));
    assert.equal(ranks.size,r);
    for (const f of allowed) for(const g of allowed) {
      const less=seq(3).filter(i=>f[i]<g[i]);
      const eq=seq(3).filter(i=>f[i]===g[i]);
      assert.equal(less.includes(b),f[b]<g[b]);
      assert.equal(eq.includes(b),f[b]===g[b]);
      pairs++;
    }
    quotients++;
  }
}
// For one rank at each layer the upper obstruction is upward closed.
// Taking a maximum over finitely many ranks works; this tests only the
// final monotonicity step, not the uncountable cofinality used on paper.
for(const k of seq(5**5)){
  const least=digits(k,5,5), at=Math.max(...least);
  assert(least.every(i=>i<=at));
  assert(seq(at).every(i=>least.some(j=>j>i)));
  common++;
}
// Quantifiers: taking images before intersecting can strictly enlarge
// the result. The actual nested infinite example is a paper argument.
for(let code=0;code<3**4;code++){
  const f=digits(code,3,4);
  for(let A=0;A<16;A++)for(let B=0;B<16;B++){
    const image=X=>new Set(subsets(4,X).map(i=>f[i]));
    const IA=image(A), IB=image(B), joint=image(A&B);
    const both=[...IA].filter(v=>IB.has(v));
    assert([...joint].every(v=>both.includes(v)));
    if(both.length>joint.size)intersectionFails++;
    tests++;
  }
}
assert(intersectionFails>0);
assert.deepEqual([layers,quotients,common,tests],[3279,9,3125,20736]);
console.log('45: PASS', {layers,quotients,pairs,common,tests,intersectionFails});
