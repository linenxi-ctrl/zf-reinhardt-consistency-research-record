'use strict';
// Round 46 finite sanity checks. These tests model only the abstract
// diagonal and coordinate-collapse steps. They are not set-theoretic models.
const assert = require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i);
let diagonal=0, collapse=0, images=0, normalRows=0;

// A finite representative list with a common strict upper bound cannot be
// cofinal. This is the finite shadow of the quotient diagonal argument.
for (let n=2;n<=8;n++) {
  const reps=seq(n).map(i=>2*i+1);
  const g=2*n+1;
  assert(reps.every(x=>x<g));
  assert(!reps.some(x=>g<x));
  diagonal++;
}

// If two endpoints have the same selected coordinate sequence, the endpoint
// labels collapse. The check deliberately assumes the selector itself.
for (let theta=1;theta<=5;theta++) for (let x=0;x<10;x++) for (let y=0;y<10;y++) {
  const sx=seq(theta).map(i=>x+i);
  const sy=seq(theta).map(i=>y+i);
  if (sx.every((v,i)=>v===sy[i])) { assert.equal(x,y); collapse++; }
}

// Image of a large row set needs no injectivity. Every row in I maps into
// the image, which is the only implication used for A=a''I.
for (let m=1;m<=8;m++) for (let mask=1;mask<(1<<m);mask++) {
  const I=seq(m).filter(i=>(mask>>i)&1);
  const A=new Set(I.map(i=>i%m));
  assert(I.every(i=>A.has(i%m)));
  images++;
}

// A row table can have common theta and successor labels without supplying
// a selector of cofinal maps. The test records the distinction explicitly.
for (let m=1;m<=7;m++) {
  const rows=seq(m).map(i=>({successor:true,theta:3,normal:true}));
  assert(rows.every(r=>r.successor&&r.theta===3&&r.normal));
  const hasSelector=false;
  assert.equal(hasSelector,false);
  normalRows++;
}
assert.deepEqual([diagonal,collapse,images,normalRows],[7,50,502,7]);
console.log('46: PASS', {diagonal,collapse,images,normalRows});