from pathlib import Path
import subprocess, sys
root = Path(__file__).resolve().parent
lean = Path(r"D:\lean4331\lean-4.33.1-windows\bin\lean.exe")
target = root / "Round49.lean"
p = subprocess.run([str(lean), str(target)], stdout=subprocess.PIPE,
                   stderr=subprocess.STDOUT, encoding="utf-8")
print(p.stdout, end="")
if p.returncode:
    raise SystemExit(p.returncode)
if "depends on axioms:" in p.stdout:
    bad = []
    for line in p.stdout.splitlines():
        if "depends on axioms:" in line and "does not depend on any axioms" not in line:
            bad.append(line)
    if bad:
        raise SystemExit("发现未预期元公理依赖: " + " | ".join(bad))
print("Seed49 端点有限接口核查通过。")

