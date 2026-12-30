'use strict';
// Boolean tests for point realizability, sums over fibres and diagonal separation.
const assert=require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i);
const X=seq(4), I=seq(2), A=seq(16);
const bit=(x,i)=>x>>i&1;
const mask=xs=>xs.reduce((a,b)=>a|(1<<b),0);
let shortFailures=0, realizable=0, sums=0, tables=0, separated=0;
const point=x=>mask(A.filter(a=>bit(a,x)));
const points=X.map(point);
// Every unrealizable truth assignment is refuted by at most one test
// per possible realizing point. This bound uses finite witnesses only.
for(let v=0;v<65536;v++){
  let rem=15, tests=[];
  for(const x of X){
    const t=A.find(a=>bit(v,a)!==bit(a,x));
    if(t===undefined)continue;
    tests.push(t);
    rem&=bit(v,t)?t:15^t;
  }
  assert.equal(rem,mask(X.filter(x=>v===points[x])));
  if(!rem){assert(tests.length<=4);shortFailures++;}
  else realizable++;
}
assert.equal(realizable,4);
for(let code=1;code<15;code++){
  const pi=x=>bit(code,x);
  const fibre=I.map(i=>X.filter(x=>pi(x)===i));
  for(const x of fibre[0])for(const y of fibre[1]){
    const q=[x,y], D=q.map(point);
    for(const w of I){
      const U=points[q[w]];
      for(const a of A){
        assert.equal(bit(U,a),bit(D[w],a)); sums++;
      }
      for(let r=0;r<4096;r++){
        const row=X.map(z=>(r>>3*z)&7);
        const T=I.map(i=>mask(seq(3).filter(t=>{
          const column=mask(X.filter(z=>bit(row[z],t)));
          return bit(D[i],column);
        })));
        const equal=mask(X.filter(z=>row[z]===T[pi(z)]));
        assert.equal(bit(U,equal),1); tables++;
      }
    }
    for(const x2 of fibre[0])for(const y2 of fibre[1]){
      const D2=[point(x2),point(y2)];
      const B=I.map(i=>A.filter(a=>bit(D[i],a)&&!bit(D2[i],a))
        .reduce((p,a)=>p&a,15));
      const diag=mask(X.filter(z=>bit(B[pi(z)],z)));
      for(const i of I)if(D[i]!==D2[i]){
        assert.equal(bit(D[i],diag),1);
        assert.equal(bit(D2[i],diag),0);separated++;
      }
    }
  }
}
console.log({shortFailures,realizable,sums,tables,separated});
