// 仅检查本阶段文档、实例编号、版本锚点。运行 node work/round47calibration/calibration_check.cjs
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const root = path.resolve(__dirname, '../..');
const a = '01_主线/', b = '04_审计/';
const files = [a+'ConsistencyCalibrationSummary.md',b+'ConsistencyCalibrationTheory.md',
 a+'CalibrationRankFragments.md',a+'CalibrationLocalStructures.md',
 a+'CalibrationSections.md',a+'CalibrationExpansionBarrier.md',
 b+'ConsistencyCalibrationReport.md'];
const nav = ['STATUS.md','PROJECT_MAP.md','README.md','HANDOFF.md'];
const read = f => fs.readFileSync(path.join(root,f),'utf8');
const assert = (x,msg) => { if(!x) throw Error(msg); };
const sha = f => crypto.createHash('sha256').update(fs.readFileSync(path.join(root,f))).digest('hex');
const docs=files.map(read);
console.log('相对一致性校准　文档验证　2026-12-29');
console.log('范围为本阶段文件、项目入口、数式定界、片段清单、来源缓存的版本和锚点。');
console.log('不验证数学真值、文献证明、模型存在或语法一致性。未调用 Lean。');
assert(sha(b+'ConsistencyCalibrationTask.md')==='58399bcb5d8aae419c41bf335bd15eae867496eeB2CE0DE9A3BB28D17B0E4379'.toLowerCase(),'任务书与接收版本不一致');
console.log('任务书与接收版本逐字节相同。');
let links=0,maths=0;
for (let i=0;i<files.length;i++) {
 const f=files[i],s=docs[i];
 assert(!s.includes('\uFFFD') && !s.includes('\0') && s.startsWith('# '), f+' 编码');
 assert(!/T_NBG|^# 第四十八轮|尚未构造一个明确的无选择模型/m.test(s), f+' 检查旧草稿残留');
 let block=false, cols=0;
 for(const row of s.split(/\r?\n/)){
  if(row.trim()==='$$'){block=!block;continue;}
  if(block)continue;
  assert((row.match(/\$/g)||[]).length%2===0,f+' 行内数式 '+row);
  if(row.startsWith('|')){const c=row.split('|').length; if(cols)assert(c===cols,f+' 表格 '+row);cols=c;}else cols=0;
 }
 assert(!block,f+' 公式块');
 for(const [x] of s.matchAll(/\$\$[\s\S]*?\$\$|\$[^\n$]*?\$/g)){
  let z=0;
  for(const t of x.replace(/\\[{}]/g,'')){if(t==='{')z++;if(t==='}')z--;assert(z>=0,f+' 括号 '+x);}
  assert(z===0,f+' 括号 '+x);maths++;
 }
 for(const [,url] of s.matchAll(/\]\(([^)\n]+)\)/g)){
  if(/^https?:/i.test(url))continue;
  const p=path.resolve(root,path.dirname(f),url.split('#')[0]);
  if(p.endsWith('ConsistencyCalibrationValidation.log'))continue;
  assert(fs.existsSync(p),f+' 链接 '+url); links++;
 }
}
console.log('通过　'+files.length+' 篇正文，'+maths+' 个数式片段，'+links+' 处本地引用（不含本日志自引用）。');
for(const f of nav){
 const s=read(f);
 for(const k of files)assert(s.includes(path.basename(k)),f+' 缺入口 '+k);
}
console.log('通过　四份项目入口各含七篇正文的引用。');
const t=docs[1];
for(let i=1;i<=7;i++){
 assert(t.split('\n').filter(x=>x.startsWith('| '+i+' |')).length===1,'模式 '+i);
 assert(t.split('\n').filter(x=>x.startsWith('| $A_'+i+'$ |')).length===1,'结论 '+i);
 assert(docs[2].includes('A_'+i),'缺证明索引 '+i);
}
const labels=(n,p)=>Array.from({length:n},(_,i)=>p+(i+1));
const G=n=>new Set([...labels(7,'core'), 'nontrivial','critical','image','restriction',
 ...['E','Sep-j','Rep-pure','Rep-bound'].flatMap(p=>labels(n,p))]);
const T=n=>new Set([...G(n),...labels(Math.min(n,7),'A')]);
const L=n=>new Set([...labels(7,'core'),'domain','orbit',...['E-D','Sep-local','Rep-local'].flatMap(p=>labels(n,p)),...labels(Math.min(n,7),'A')]);
const H=n=>n===0?T(7):new Set([...T(n===1?7:n+6),'Rep-iter',...labels(n-1,'Rep-j')]);
for (const f of [G,T,L,H])for(let i=0;i<100;i++){const nxt=f(i+1);assert([...f(i)].every(x=>nxt.has(x)),f.name+' 非递增');}
const delta=[...H(1)].filter(x=>!H(0).has(x));
assert(H(0).size===46 && delta.length===1 && delta[0]==='Rep-iter','H0,H1');
console.log('通过　四列名义公理编号 0 至 100 级递增，H0 有 46 项（未合并公式重复），H1 增量仅 Rep-iter。');
const sources=[
 ['work/round47/schlutzenberg_2006_01077.html','2006.01077v4',['S2.Thmdfn5','S2.Thmdfn7','S3.Thmdfn5','S3.Thmdfn9','S4.Thmdfn2','S4.Thmdfn3','S5.Thmdfn1','S5.Thmdfn5','S8.Thmdfn2','S8.Thmdfn4']],
 ['work/round47/goldberg_2107_13119.html','2107.13119v1',['S2.Thmthm1','S2.Thmthm2','S2.Thmthm6','S3.Thmthm1']],
 ['work/round47calibration/chanArxiv.html','1906.04344v2',['S4.Thmtheorem11','S5.Thmtheorem6','S5.Thmtheorem10','S5.Thmtheorem13','S5.Thmtheorem20']],
 ['work/round47calibration/GoldbergSuccessors.html','2106.05916v3',['S2.Thmthm1','S3.Thmthm13']]];
for (const [p,v,ids] of sources) {
 assert(docs.join('\n').includes(v),'正文缺版本号 '+v);
 if(!fs.existsSync(path.join(root,p))){console.log('跳过　本地无缓存 '+v);continue;}
 const s=read(p);
 assert(s.includes(v) && ids.every(x=>s.includes('id="'+x+'"')),p+' 版本或锚点');
 console.log('通过　arXiv:'+v+'　'+ids.length+' 处原文锚点　SHA-256 '+sha(p));
}
console.log('正文和入口的 SHA-256');
for (const f of [...files,...nav]) console.log(sha(f)+'  '+f);
console.log('文档检查完成。');
