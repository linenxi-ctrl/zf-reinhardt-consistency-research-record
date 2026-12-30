"""第 48 轮的集合模型证明核查。只从同级研究库读入必要模块。"""
from pathlib import Path
import os, subprocess, shutil, sys, argparse, tempfile, hashlib, re
HOME=Path(__file__).resolve().parent
BASE=Path(os.environ.get('BK_LEAN',HOME.parents[2]/'large-cardinal-research'/'berkeley'/'lean'))
LEAN=Path(os.environ.get('LEAN_EXE') or shutil.which('lean') or r'D:\lean4331\lean-4.33.1-windows\bin\lean.exe')
def execute(cmd, where, env):
    p=subprocess.run(cmd,cwd=where,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     encoding='utf-8',errors='replace',timeout=750)
    print(p.stdout.rstrip(),flush=True) if p.stdout.strip() else None
    if p.returncode: raise SystemExit(p.returncode)
    return p.stdout
def order(target):
    out={}
    def walk(n):
        if n=='Init' or n.startswith('Lean.') or n in out: return
        p=HOME/(n+'.lean')
        if not p.exists():p=BASE/(n+'.lean')
        if not p.exists(): raise SystemExit(f'缺模块 {n}，当前基础库位置为 {BASE}')
        source=p.read_text(encoding='utf-8')
        for name in re.findall(r'^import ([\w.]+)',source,re.M):walk(name)
        out[n]=p
    walk(target)
    return out
def build(where, args):
    files=order(args.target)
    base_hashes=dict(line.split() for line in (HOME/'base.sha256').read_text(encoding='utf-8-sig').splitlines() if line.strip())
    where.mkdir(exist_ok=True,parents=True)
    env=dict(os.environ,LEAN_PATH=str(where),PATH=str(LEAN.parent)+os.pathsep+os.environ['PATH'])
    info=execute([str(LEAN),'--version'],where,env)
    if '4.33.1' not in info:print('提示，本项目原核对版本为 Lean 4.33.1')
    rebuild=False
    for n,p in files.items():
        code=p.read_bytes()
        digest=hashlib.sha256(code).hexdigest()
        if p.parent!=HOME and base_hashes.get(n)!=digest:
            raise SystemExit(f'基础模块 {n} 与记录版本不同，须先审计来源和改动')
        q=where/p.name
        if not q.exists() or q.read_bytes()!=code:
            q.write_bytes(code)
            rebuild=True
        if p.parent==HOME and re.search(r'\b(sorry|admit|axiom|unsafe)\b',code.decode('utf-8')):
            raise SystemExit('检测到占位或新公理 '+n)
        print(n,digest,flush=True)
        if not (where/(n+'.olean')).exists() or rebuild or n==args.target:
            log=execute([str(LEAN),'-j2','-DwarningAsError=true','-o',n+'.olean',q.name],where,env)
            rebuild=True
            if p.parent==HOME:
                for nm in re.findall(r'^#print axioms ([\w.]+)',code.decode('utf-8-sig'),re.M):
                    match=re.search(r"'(?:[\w.]*\.)?"+re.escape(nm)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
                    empty=re.search(r"'(?:[\w.]*\.)?"+re.escape(nm)+r"' does not depend on any axioms",log)
                    if not match and not empty:raise SystemExit('缺公理报告 '+nm)
                    if match and set(map(str.strip,match.group(1).split(',')))-{'propext','Classical.choice','Quot.sound'}:
                        raise SystemExit('有未列明的元公理 '+nm)
    if args.replay:
        execute([str(LEAN.parent/'leanchecker.exe' if os.name=='nt' else LEAN.parent/'leanchecker'),'--fresh','-v',args.target],where,env)
    print('完成核查。元语言的经典选择不提供模型内的选择函数。')
if __name__=='__main__':
    sys.stdout.reconfigure(encoding='utf-8')
    opt=argparse.ArgumentParser()
    opt.add_argument('--target',default='Main48')
    opt.add_argument('--replay',action='store_true')
    opt.add_argument('--incremental',action='store_true')
    args=opt.parse_args()
    if args.incremental:build(Path(tempfile.gettempdir())/'reinhardt48_local_lean433',args)
    else:
        with tempfile.TemporaryDirectory(prefix='reinhardt48_check_') as where:build(Path(where),args)
