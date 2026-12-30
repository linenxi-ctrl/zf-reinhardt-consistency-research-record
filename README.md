# ZF 加 Reinhardt 一致性研究记录

这是一个关于无选择集合论、Reinhardt 型类初等嵌入和相对一致性路线的研究档案。仓库同时保存了证明尝试、形式化局部机制、阶段审计和撤回记录。项目名称描述研究过程，不预设一致性或不一致性结论。

## 当前裁决

本项目没有证明 Reinhardt 理论或 `ZF(j)` 的一致性，也没有证明其不一致性。项目的主要公开价值是严格的局部机制、条件桥、形式化验证和对失败路线的精确审计。

原不一致性主线在第 47 轮后冻结。第 48 至 69 轮继续完善了局部投影、端点分支、测度固定性和失败诊断，但没有得到完整矛盾。第 50 轮固定点闭无界集反证和第 69 轮高阶重复读回均已由后续纠正文件撤回。

当前最稳妥的相对一致性成果是 `S_UK` 到 `ZF(j)` 的严格 2 档单向条件桥。它以超滤子 Reinhardt 来源和对偶 Kinna–Wagner 原则为前提。编码 rank Berkeley 结果仍需完成自然标准来源到编码 `SelfGraph` 的逐模型语义保真。

## 主要入口

- [项目总审计](PROJECT_AUDIT.md)
- [成果目录](RESULTS_CATALOG.md)
- [矛盾台账](CONTRADICTION_LEDGER.md)
- [轮次索引](ROUND_INDEX.md)
- [复现报告](REPRODUCIBILITY.md)
- [当前状态](STATUS.md)
- [原始项目地图](PROJECT_MAP.md)

## 目录说明

- `01_主线/` 保存不一致性主线和各轮数学备忘录
- `02_覆盖与正规理想分支/` 保存覆盖、迹和理想分支
- `03_辅助/` 保存辅助引理
- `04_审计/` 保存逐轮审计、独立复核、纠正和验证日志
- `05_Lean形式化/` 保存早期局部形式化
- `06_文献/` 保存文献摘录和来源核查
- `07_一致性研究/` 保存模型、来源桥、阶段报告和 Lean 原型
- `08_ZF本身研究/` 保存新工具候选、局部形式化和障碍
- `work/` 保存历史工作记录和侧翼审计
- `docs/` 保存面向公开阅读的重定向文档
- `reports/` 保存阶段报告和归档索引
- `verification/` 保存公开构建和清单说明。最新快照位于 `verification/build-logs/lean-audit-20261230-174030-291/`
- `archive/original-layout/` 保存整理前根目录快照与原始布局说明

## Lean 和复现

主要一致性原型使用 Lean 4.36.0。先准备本机 Lean 目录和 YesMetaZFC 构建库，并设置环境变量 `REINHARDT_LEAN_BIN` 指向包含 `lean.exe` 的目录，设置 `REINHARDT_LEAN_PATH` 指向 YesMetaZFC 的 `.lake/build/lib/lean` 目录。然后在 `07_一致性研究/02_Lean库补充/prototype/` 执行

```powershell
$env:REINHARDT_LEAN_BIN = '<path-to-lean-4.36.0-bin>'
$env:REINHARDT_LEAN_PATH = '<path-to-YesMetaZFC>/.lake/build/lib/lean'
pwsh -NoProfile -ExecutionPolicy Bypass -File .\BuildAll.ps1
```

脚本会为每次运行建立独立审计目录，扫描信任标记，逐模块保存日志，并收集 `#print axioms`。最新审计统计见 [REPRODUCIBILITY.md](REPRODUCIBILITY.md)。

`08_ZF本身研究/03_Lean形式化/` 是独立的局部工具链。它的日志单独保存在 `08_ZF本身研究/05_验证与日志/`，不能与一致性原型的模块数混加。

## 公理审计摘要

最新一致性原型复跑通过 153 个模块，收集 714 条 `#print axioms` 输出，退出码为 0。日志中出现的依赖只有 `propext`、`Classical.choice` 和 `Quot.sound`。`Classical.choice` 是 Lean 对象层依赖，不能改写成项目对象理论已经加入选择公理。

## 非结论声明

- 形式化通过不等于完整自然语言证明通过
- 条件桥不等于来源理论已经相容
- 编码版来源不等于文献标准来源已经逐模型对齐
- 玩具模型、有限接口和外部语义反例不等于完整目标理论反模型
- 局部秩段模型不等于 `V` 到 `V` 的 Reinhardt 自嵌入
- 项目不宣称论文发表、同行评审、文献首创性或大基数强度比较已经完成

## 许可证

许可证尚未由项目所有者选择。请参阅 [LICENSE_PLACEHOLDER.md](LICENSE_PLACEHOLDER.md)。

## 引用和贡献

引用时请同时注明研究档案版本、相关轮次和审计文件。贡献应优先补充可复核的数学备忘录、反例、模型语义边界或复现日志。新的 Lean 引理应先有明确数学命题和审计范围。

## 许可证

本项目原创研究档案内容采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。完整文本见 [LICENSE](LICENSE)，署名说明见 [LICENSE_NOTICE.md](LICENSE_NOTICE.md)。第三方论文、PDF、摘录、外部库代码和商标不因本项目许可证而获得授权。

## 联系作者

如果有人证明 ZF 加 Reinhardt 嵌入不一致，欢迎通过 [1165643861@qq.com](mailto:1165643861@qq.com) 告知我。我也欢迎通过这个邮箱讨论 Reinhardt 基数的一致性问题和其他数学问题，或者访问我的 [Bilibili 主页](https://space.bilibili.com/1271113014?spm_id_from=333.1007.0.0)。
