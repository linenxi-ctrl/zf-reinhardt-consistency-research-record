'use strict';
// These are finite truth tables for rows and restriction. They do not
// witness rank comparison, elementarity or nonprincipal ultrafilters.
const assert=require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i);
const read=(n,i)=>n>>i&1;
const cells=seq(3), positions=seq(4);
const mask=xs=>xs.reduce((m,k)=>m|(1<<k),0);
let pulled=0, lostWithoutFixed=0, cuts=0, misses=0;
// e skips a point. Extra target points are unconstrained. The lifted table
// is checked along e only. k permutes rows, with a nonempty fixed set.
const e=[0,2,3], k=[0,2,1];
const lift=seq(8).map(q=>mask(cells.filter(z=>read(q,z)).map(z=>e[z])));
const source=seq(512).map(l=>cells.map(i=>(l>>(3*i))&7));
for(let t=0;t<4096;t++){
  const target=cells.map(i=>(t>>4*i)&15);
  const S=cells.map(i=>mask(cells.filter(z=>read(target[i],e[z]))));
  for(let y=0;y<8;y++){
    const K=mask(cells.filter(z=>read(y,z)).map(z=>e[z]));
    for(let l=0;l<512;l++){
      const Q=source[l];
      // L(k(i)) at e(z) is Q(i) at z.
      for(let i=0;i<3;i++) {
        const L=lift[Q[k[i]]];
        if(((target[i]^L)&K)!==0)continue;
        const agree=((S[i]^Q[i])&y)===0;
        if(k[i]===i){assert(agree); pulled++;}
        else if(!agree)lostWithoutFixed++;
      }
    }
  }
}
assert(lostWithoutFixed>0);
// A common strict bound on all first differences reduces equality to one cut.
for(let a=0;a<256;a++)for(let b=0;b<256;b++){
  const diff=[(a^b)&15,(a^b)>>4];
  const p=diff.map(d=>positions.find(i=>read(d,i))??0);
  const cut=Math.max(...p)+1, front=(1<<cut)-1;
  assert.equal(diff.every(d=>(d&front)===0),a===b);
  cuts++;
  if(a!==b && diff.every(d=>(d&(front>>1))===0))misses++;
}
assert(misses>0);
console.log({pulled,lostWithoutFixed,cuts,misses});
