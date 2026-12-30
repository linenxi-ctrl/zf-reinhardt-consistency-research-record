"""第二阶段复查。项目根目录运行 python work/calibrationH1_check.py --all --log。
默认只跑本轮文件和相邻的第 46、47 轮接口。--all 另跑项目历史回归。
仅验证文档、有限计算及抽象形式化，不判定集合理论的相容性。
"""
from pathlib import Path
from itertools import product, permutations
import sys, re, hashlib, os, subprocess, shutil, argparse

root = Path(__file__).resolve().parents[1]
main = '01_主线/CalibrationH1.md'
audit = '04_审计/CalibrationH1Audit.md'
task = '04_审计/ConsistencyCalibrationPhase2Task.md'
theory = '04_审计/ConsistencyCalibrationTheory.md'
prev = '01_主线/CalibrationRankFragments.md'
paper = 'work/round47/schlutzenberg_2006_01077.html'
excerpt = 'work/round47calibration/S.txt'
log = '04_审计/CalibrationH1Validation.log'
formal = '05_Lean形式化/CalibrationH1.lean'
script = 'work/calibrationH1_check.py'
lines = []
def report(s):
    print(s, flush=True)
    lines.append(s)
def check(test, err):
    if not test:
        raise RuntimeError(err)
def read(p):
    return (root / p).read_text(encoding='utf-8-sig')
def sha(p):
    return hashlib.sha256((root / p).read_bytes()).hexdigest().upper()

def documents():
    for p, digest in [(task, '3475B9DA639ECFBF6BE0473195417859265F38364E70BF679BDFFB8294590D04'),
                      (theory, '5ACA6C8A971A91E947AE88234BAEF1C2DDFCADF0CBB7C4B25592CD63A6636A71'),
                      (prev, '8884A27EB6642451BF6EFD41666CB4878F25ABE408F87F610C6ACA90CDD7B137')]:
        check(sha(p) == digest, f'基线发生变化，先核对版本 {p}')
    report('通过  任务书、原理论和原秩段证明与研究开始时的 SHA-256 相符。')
    manifest = lambda s: re.findall(r'^\| [1-7] \| .+$', s, re.M)
    old, new = manifest(read(theory)), manifest(read(audit))
    check(old == new and len(old) == 7, '原表抄录')
    labels = re.findall(r'^\| ([A-Z]\d|IT) \| [^|\n]+ \| (\d+) \| [^|\n]+ \| [^|\n]+ \|$', read(audit), re.M)
    wanted = {f'{x}{n}' for x in 'CESPZA' for n in range(1,8)} | {'N1','N2','J0','J1','IT'}
    check(len(labels) == len(wanted) == 47 and set(dict(labels)) == wanted, '逐项行号')
    check(all(int(n) in (0,2,4,8,16,32,64) for _,n in labels), '余量编号')
    check(len(re.findall(r'^\| \$A_[1-7]\$ \|', read(audit), re.M)) == 7, '全域后果行号')
    report('通过  四列表 28 个单元格与原表逐字相同，7 项全域后果和 47 个名义项目编号齐备。')
    hand = read('HANDOFF.md')
    check(all(x in hand for x in (main,audit,formal,log,script,'## 十三、')), '交接入口')
    nmath = nlinks = 0
    for p in (main,audit):
        doc = read(p)
        check(doc.startswith('# ') and '\ufffd' not in doc and '\0' not in doc, '编码 '+p)
        cols = None
        block = False
        for n,row in enumerate(doc.splitlines(), 1):
            if row == '$$':
                block = not block
                continue
            if not block:
                check(row.count('$') % 2 == 0, f'{p} 第 {n} 行数式定界')
            if row.startswith('|'):
                if cols is None:
                    cols = row.count('|')
                check(cols==row.count('|') and row.endswith('|'), f'{p} 第 {n} 行表格')
            else:
                cols = None
        check(not block, p+' 公式块')
        for expr in re.findall(r'\$\$[\s\S]*?\$\$|\$[^$\n]+?\$', doc):
            depth=0
            for c in re.sub(r'\\[{}]', '', expr):
                depth += (c=='{') - (c=='}')
                check(depth >= 0, expr)
            check(depth==0,expr)
            nmath+=1
        for link in re.findall(r'\]\(([^)\n]+)\)',doc):
            if link.startswith('https://'):
                continue
            target = ((root/p).parent/link.split('#')[0]).resolve()
            if target in (root/log, root/paper, root/excerpt) and not target.exists():
                report('另计  '+link+'（日志或外部文献缓存）')
                continue
            check(target.is_file(), '缺少引用 '+link)
            nlinks+=1
    report(f'通过  两份文档的表格、{nmath} 个数式片段及 {nlinks} 处本地链接，交接入口已核对。')
    if (root/paper).exists() and (root/excerpt).exists():
        html = read(paper)
        check('2006.01077v4' in html and all(f'id="{i}"' in html for i in
              ('S8.Thmdfn2','S8.Thmdfn3','S8.Thmdfn4','S9','S9.Thmdfn1')), '原文锚点')
        for anchor in ('649 Theorem 8.2.', '661 Definition 8.3.', '663 Theorem 8.4.', '688 9 Questions'):
            check(anchor in read(excerpt),'编号本 '+anchor)
        report('通过  arXiv:2006.01077v4 的 5 个锚点和 4 处编号文本定位。未对文献证明作机器验证。')
    else:
        report('略过  本地没有完整的文献缓存，正文保留外部版本链接。')

def ranks():
    pair = lambda a,b:max(a,b)+2
    family = lambda n:n+1
    graph = lambda a,b:family(pair(a,b))
    trace = graph(0,0)
    q = family(trace)
    numbered = graph(0,trace)
    truth = graph(0,trace)
    history = graph(0,truth)
    cls = family(trace)
    relation = graph(cls,cls)
    check((trace,q,numbered,truth,history,cls,relation) == (3,4,6,6,9,4,7), '编码账')
    check(numbered<=8 and history<=16 and relation<=32,'预留界')
    report('通过  采用扁平图编码的余量加法。轨道图 3，收集 4，编号表 6，真值表 6，部分表图 9，商序关系 7。')

def finite():
    # 允许值相同、允许值与别的指标相同。只禁止每个位置等于自己的值。
    p = lambda t,v:frozenset((frozenset((t,)),frozenset((t,v))))
    count=hits=loops=0
    for n in range(1,6):
        for vals in product(range(n+1), repeat=n):
            data = [p(t,v) for t,v in enumerate(vals)]
            U=set().union(*data)
            if any(t==v for t,v in enumerate(vals)):
                for i,v in enumerate(vals):
                    if i==v:
                        found=set().union(*(z for z in U if i in z))
                        check(found=={t for t,y in enumerate(vals) if y==i}, '首命中纤维')
                        hits+=1
                continue
            L={frozenset().union(*z) for z in data}
            for k in range(n+1):
                K={frozenset([a]) for a in range(k)}
                check({z for z in data if z<=L|K}==set(data[:k]),'Kuratowski 前缀')
                count+=1
        for perm in permutations(range(n)):
            for t in range(n):
                if perm[t]==t:
                    continue
                z=t
                for _ in range(2*n+1):
                    check(perm[z]!=z, '单射进入固定点')
                    z=perm[z]
                loops+=1
    # 有限集合上的任意跳跃映射，不要求它是保序自嵌入。只检验缺口保持。
    gap=0
    for m,r,N in [(1,3,5),(2,4,6),(2,5,7)]:
        choices=tuple(range(m))+tuple(range(r+1,N))
        for f in product(choices,repeat=N):
            for mask in range(1<<N):
                s={i for i in range(N) if mask>>i&1}
                a=set(s)
                while True:
                    b=a|{f[t] for t in a}|{0}
                    if a==b:
                        break
                    a=b
                check((a & set(range(m,r+1))) == (s & set(range(m,r+1))), '缺口有限检验')
                gap+=1
    report(f'通过  前缀筛选 {count} 次，命中纤维 {hits} 次，有限单射轨道 {loops} 次，缺口闭包 {gap} 次。')
    report('有限例子只检查编码与集合运算，有限线序上未假装存在非平凡初等自嵌入。')

def execute(args):
    result = subprocess.run(args, cwd=root, capture_output=True, encoding='utf-8', errors='replace')
    out = (result.stdout+result.stderr).strip()
    check(result.returncode==0, str(args)+'\n'+out)
    return out

def regression(alltests):
    lean=os.environ.get('LEAN_EXE') or shutil.which('lean') or r'D:\lean4331\lean-4.33.1-windows\bin\lean.exe'
    report(execute([lean,'--version']))
    report('Node '+execute(['node','--version']))
    paths = sorted((root/'05_Lean形式化').glob('*.lean')) if alltests else [root/formal,root/'05_Lean形式化/CriticalQuotient.lean']
    jobs = sorted((root/'work').glob('[0-9][0-9]_*_check.cjs')) if alltests else [root/'work/46_critical_check.cjs',root/'work/47_boundary_check.cjs']
    for path in paths:
        output=execute([lean,'-DwarningAsError=true',str(path.relative_to(root))])
        if path==root/formal:
            check(not re.search(r'\b(sorry|admit|axiom|unsafe)\b',read(path)), '本次形式化存在占位')
            names=('noIndexLoop','prefixTag','unionPointImage','imageGap','orbitGap','sameBound')
            check(all(f"'CalibrationH1.{nm}' does not depend on any axioms" in output for nm in names),output)
            report(output)
        report('通过  '+path.name)
    for path in jobs:
        output=execute(['node',str(path.relative_to(root))])
        report('通过  '+path.name)
    report(f'顺序完成 {len(paths)} 个 Lean 文件的严格编译及 {len(jobs)} 份 Node 有限回归。只对本轮六条命题逐项检查无公理依赖。')

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--all',action='store_true')
    parser.add_argument('--log',action='store_true')
    args=parser.parse_args()
    if hasattr(sys.stdout,'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    report('相对一致性校准第二阶段  文档、有限计算和抽象引理检查')
    report('Python '+sys.version.split()[0]+'  模式 '+('全项目历史回归' if args.all else '本轮及相邻接口'))
    documents()
    ranks()
    finite()
    regression(args.all)
    report('核心文件 SHA-256')
    for name in (task,theory,prev,main,audit,'HANDOFF.md',formal,script):
        report(sha(name)+'  '+name)
    report('检查结束。模型存在、秩段绝对性及相对一致性仍属纸面证明。')
    if args.log:
        (root/log).write_text('\n'.join(lines)+'\n',encoding='utf-8',newline='\n')
