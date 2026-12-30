# 复现报告

## 一致性原型

主要原型位于 `07_一致性研究/02_Lean库补充/prototype/`，脚本使用 Lean 4.36.0。依赖路径通过环境变量提供，不写死本机路径。先设置环境变量，再执行总构建。

```powershell
$env:REINHARDT_LEAN_BIN = '<path-to-lean-4.36.0-bin>'
$env:REINHARDT_LEAN_PATH = '<path-to-YesMetaZFC>/.lake/build/lib/lean'
Set-Location 07_一致性研究/02_Lean库补充/prototype
pwsh -NoProfile -ExecutionPolicy Bypass -File .\BuildAll.ps1
```

本次实际复跑结果如下。

- 审计目录　`07_一致性研究/04_验证与日志/audit-20261230-174030-291`
- Lean 版本　4.36.0
- 源码模块　153
- `#print axioms` 输出　714
- 退出码　0
- 源码标记扫描　通过
- 允许的全局依赖　`propext`、`Classical.choice`、`Quot.sound`
- 信任标记　未发现 `sorryAx`、`admit`、`unsafe`、`native_decide`、`extern` 或 `trustCompiler`

该审计目录中的文件用途如下。

- `summary.log` 记录开始时间、模块退出码和总结果
- `manifest.csv` 记录模块、导入、源码哈希、退出码、公理行数和日志位置
- `axioms.txt` 记录实际 `#print axioms` 输出
- `tools.csv` 记录 Lean、`Check.ps1` 和 `BuildAll.ps1` 的哈希
- `oleans/` 是机器生成物，默认不作为公开源码

## ZF 工具候选

`08_ZF本身研究/03_Lean形式化/` 有独立的局部工具链。最新全链日志为 `08_ZF本身研究/05_验证与日志/共同超滤子全链-验证-20261230-172410-146.log`，其中 `SeedFixation.lean`、`SeedReadback.lean` 和 `TaggedApplication.lean` 退出码均为 0。`UnboundedSeedObstacle.lean` 的最新日志为 `UnboundedSeedObstacle-验证-20261230-172450-365.log`，退出码为 0。

## 复现边界

构建通过只说明当前 Lean 源码在给定依赖下通过编译和公理输出检查。它不证明纸面集合论命题，不证明来源理论相容，也不把 `Classical.choice` 改写成对象理论的选择公理。

## 链接和路径检查

本次整理已检查 Markdown 相对链接、顶层入口和敏感标记。历史研究文件仍可能包含机器路径或内部工作记录，因此公开 manifest 只纳入入口文档、审计摘要、源码导航和经过筛选的日志。原始材料保留在原目录，排除项见 `verification/manifests/exclusions.md`。
