# DeepSeek 侧翼并行任务书（F–J）：不干扰 GPT 主线的五路推进

日期：2026-12-27  
项目目录：`D:/SHU/ReinhardtStudy`  
调度方：Gemini Pro（副总控 / 审计防火墙）  
执行方：DeepSeek-V4.1 Flash（主控 + 5 个并行子代理）  
主线隔离声明：**GPT 当前正在独立推进 `(CW_α)` 主线（见 `work/17_gpt_independent_cw_alpha.md`）。本轮 F–J 全部为侧翼、上游体检、支线清算与 Lean 形式化任务；在 Gemini 完成复核并决定升级汇报之前，不向 GPT 推送任何中间报告，也不修改任何主线 canonical 文档。**

---

## 0. 执行铁律（所有子代理必读）

1. **禁止修改主线与顶层文档**：不得修改 `01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`README.md`、`STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`。所有产出必须写入 `work/`（Lean 新草稿写入 `work/lean_drafts/`）。
2. **严禁越界声称**：当前项目既未证明 `ZF(j)` 不一致，也未证明其一致。任何 Lean 抽象证明都不代表对 `j, Q_i, h, HOD, 超滤子` 的验证。
3. **采用第十四轮固定性口径**：令 $F = j\restriction V_\Gamma$、$Q_i = j^i(F)$，其中 $j(\Gamma)=\Gamma$ 且 $\Gamma > h+\omega$；正确公式是 $Q_i(j^i(x)) = j^{i+1}(x)$，且尾序列最小反例引理给出 $\forall\alpha<\Gamma\,\exists N\,\forall i\ge N,\,Q_i(\alpha)=\alpha$（但不自动逐点固定 $V_h$ 中所有子集，见 `work/17_gpt_independent_cw_alpha.md §3.3`）。
4. **反例优先、诚实标缺口**：若某命题无法证明，必须优先尝试构造最小反例或指出精确失败点，严禁使用“显然”“同理”“可标准化”跳过量词交换或无选择挑选。
5. **统一交付结构**：每份报告必须包含：`1. 结论（已证/条件成立/已否/未决）`、`2. 精确命题与量词`、`3. 逐条依赖清单（含是否用选择）`、`4. 精确缺口或反例`、`5. 建议是否需要向 Gemini 申请升级汇报给 GPT`。

---

## 1. 五个并行子任务（F–J）

### 子任务 F：Lean 4 编译器护航的新引理形式化

- **目标**：利用 `D:\lean4331\lean-4.33.1-windows\bin\lean.exe -DwarningAsError=true` 作为确定性外部裁判，把第十四轮及上一轮 A–E 已经确认的纯抽象核心结论写成零 `sorry`、零警告的独立 Lean 4 文件（仅 `import Init`，风格与 `05_Lean形式化/` 保持一致）。
- **必须形式化的模块**（全部放在 `work/lean_drafts/`）：
  1. `QiTail.lean`：第十四轮尾序列最小反例固定性引理（抽象良基序上，若序列 `s : Nat → α → α` 满足 `j` 将 `s` 映为尾序列，则每个受控元素最终被固定）。
  2. `CommonWitnessCriteria.lean`：
     - DeepSeek D 的纯 ZF 交非空判据 D1（抽象满射/共尾界下递减非空族交非空）；
     - DeepSeek D 的锐性反例 D2'（有限支撑指示函数族每层匹配但交为空）；
     - DeepSeek B 的定理 5.1（抽象弱正规滤子下“严格退缩大集”与 `A ∈ B_*` 等价）。
- **验收标准**：
  - 全部通过 `& 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe' -DwarningAsError=true`；
  - 附完整 `#print axioms` 输出与编译日志；
  - 明确标注边界：仅验证抽象命题，不验证 `ZF(j)` 对象。
- **输出文件**：`work/lean_drafts/QiTail.lean`、`work/lean_drafts/CommonWitnessCriteria.lean`、报告 `work/ds_F_lean_new_lemmas.md`。

---

### 子任务 G：支线 L1 清算——$\triangleleft_h$ 在 BK/BF 候选类上的反链与可比性探测

- **背景**：上一轮 `work/ds_A_sum_representation.md` 留下未决主缺口 **L1**：BK/BF 候选对 $P,Q$（$\rho_h(P)=y \ne z=\rho_h(Q)$）之间是否必然存在 $P\triangleleft_h Q$ 或 $Q\triangleleft_h P$ 的求和表示？如果能证明 $\triangleleft_h$ 允许不可比反链且 BK/BF 约束无法排除它，就可正式关闭求和表示路线，避免主线后续浪费额度。
- **必读文件**：`work/ds_A_sum_representation.md`、`work/14_fibre_projection_boundary.md`、`02_覆盖与正规理想分支/ParentTrace.md`、`02_覆盖与正规理想分支/UniversalTrace.md`、`01_主线/Fibre.md`。
- **具体任务**：
  1. 核查 No-Berkeley 的 $\triangleleft_h$ 定义下，两个不同比较秩的 $\mathcal{W}_h$ 超滤子是否必然 $\triangleleft_h$-可比；若否，给出最小不可比反链构造（先在抽象/ZFC 模型或已知超滤子结构中构造，再说明在 ZF 中是否保持）。
  2. 检查 BK/BF 候选的额外约束（同父项 $l_*W'=D$、$\mathcal{B}_D$ 与 $\mathcal{B}_*$ 上一致、无允许参数函数投影）能否阻止反链，或恰恰与反链相容。
  3. 明确裁决：L1 是“可证”“可否（整条求和路线应关闭）”还是“等价于新的实质缺口”。
- **输出文件**：`work/ds_G_sum_order_antichain.md`。

---

### 子任务 H：第八轮无界分支 & 第九轮可分割分支的独立压缩审计

- **背景**：`STATUS.md` 明确列出“第八轮无界情形”和“第九轮可分割情形”是独立未完成问题；即使第十二轮测度原子分支闭合，这两条分支也必须解决。当前 GPT 不碰这两条分支，适合并行摸底。
- **必读文件**：
  - 第八轮：`02_覆盖与正规理想分支/LeastWidth.md`、`TraceLimits.md`、`TraceIdeal.md`；
  - 第九轮：`02_覆盖与正规理想分支/IdealSplit.md`、`MovingCells.md`、`TraceAtoms.md`。
- **具体任务**：
  1. 分别写出第八轮无界分支、第九轮可分割分支目前精确的“剩余待排情形”命题（含全部量词、参数域和 HOD/V 区分）。
  2. 检查这两个分支内部是否存在尚未暴露的隐蔽缺口（特别是：无选择挑选、可数交保正性、共尾度跳跃、或与 `(CW_α)` 同构的共同见证问题）。
  3. 判断每个分支能否用现有基础设施直接压缩成一个最小待攻命题，并列出 1–2 个最优先的反例或攻击入口。
- **输出文件**：`work/ds_H_branch8_branch9_audit.md`。

---

### 子任务 I：上游基础防线体检（`AdaptiveCover §2` + `FixedRanks/RightMap/OrbitCover` + `BO` 上游链）

- **背景**：第十四轮解除了固定性假缺口，但 `STATUS.md` 和 `work/13_weak_normal_BP_audit.md` 仍标记多处与固定性无关的上游风险。若主线所依赖的地基存在真漏洞，必须尽早发现并经 Gemini 复核后预警 GPT。
- **必读文件**：
  - `01_主线/AdaptiveCover.md`（重点 §2）
  - `01_主线/FixedRanks.md`、`RightMap.md`、`OrbitCover.md`
  - `02_覆盖与正规理想分支/FixedTests.md`（BH/BI）、`UniversalTrace.md`（BJ/BK）、`SeparatorLimits.md`（BL/BM/BN/BO/BP）
  - `work/13_weak_normal_BP_audit.md`
- **具体任务**：
  1. **逐行审计 `AdaptiveCover §2`**：验证 $h$ 存在性的归谬中，序列 $H$ 是否真的仅由 $\delta$ 纯一阶定义（检查“极限基数”“合格图”“全部可能像”的一阶化与集合性）、$j(H)=H$ 是否无漏洞、以及 $h$ 封闭性与 $\Theta(V_\xi)<h$ 是否无隐藏选择公理。
  2. **逐行审计 `FixedRanks`、`RightMap`、`OrbitCover`**：挑出所有与固定性无关的量词次序、保序性、集合反射余量、或暗用共同见证的步骤，逐条标明“无误 / 需小补丁 / 实质缺口”。
  3. **逐行审计 `BO` 上游链（BH → BI → BJ → BK → BL → BM → BN → BO）**：核实每一跳在无选择 ZF 下是否成立，特别是 `BM` 的 $D$-极限粘合是否依赖可定义挑选，以及 `SeparatorLimits §5` 中 $\mathcal{W}_h$ 的良序假设边界。
- **输出文件**：`work/ds_I_upstream_foundation_audit.md`。

---

### 子任务 J：第十四轮后全库依赖图 v2 与文献边界对齐

- **背景**：`work/04_dependency.md` 仍停留在第十三轮固定性缺口视角，分类已过期；同时需要把项目当前遇到的核心障碍（`(CW_α)` 轮廓 Hartogs 界、无选择下的弱正规超滤子与 $\triangleleft_h$ 反链）与 `work/05_literature.md` 及 `06_文献/McCallum-v2.pdf` 对齐，看看文献里是否有现成定理或已知障碍。
- **必读文件**：`work/04_dependency.md`、`work/05_literature.md`、`work/11_deepseek_summary.md`、`work/15_deepseek_merge.md`、`06_文献/McCallum-v2.pdf`（如可读）、`STATUS.md`。
- **具体任务**：
  1. 在 `work/ds_J_dependency_v2.md` 中重建全库（`01_主线/` + `02_覆盖与正规理想分支/` + `03_辅助/`）定理依赖表，按第十四轮后真实状态重新分类：
     - `(1)` 固定性勘误后已恢复、且暂未发现其他缺口；
     - `(2)` 条件于上游未核查项（与子任务 I 交叉对应）；
     - `(3)` 阻塞在主线 `(CW_α)` 或 `B_*` 分离；
     - `(4)` 阻塞在第八/九轮独立分支；
     - `(5)` 已被证明为假/已撤回（如第 12 轮 §6 严格退缩充分条件）。
  2. 对照 `work/05_literature.md` 梳理：Goldberg、Schlutzenberg、Woodin 等关于 Reinhardt 基数、无选择下 Ketonen/Mitchell 序、弱正规超滤子、$\Theta(V_h)$ 的已知结果，明确哪些可以直接引用、哪些与本项目假设存在潜在冲突。
  3. 附一份“纯排版与记号瑕疵补丁清单”（如 `TestChain.md:109,121` 的 `\n` 与 `\\forall`、`SeparatorLimits.md §5` 补写 `D ∈ W_h`），供后续统一清理，本次不直接改原文。
- **输出文件**：`work/ds_J_dependency_v2.md`。

---

## 2. 汇总与升级汇报机制

请 DeepSeek 主控在 5 个子代理全部完成后，生成一份总汇总文件 `work/19_deepseek_side_summary.md`，按以下四栏归类：

1. **红灯预警（需立即报 Gemini 复核，可能需通知 GPT）**：上游地基实质漏洞（来自 I）、或直接影响主线前提的新反例。
2. **支线裁决（报 Gemini 复核）**：L1 是否可正式关闭（来自 G）、第八/九轮分支的精确压缩命题（来自 H）。
3. **确定性资产（可直接验收）**：Lean 4 零警告编译通过的新模块（来自 F）、全库依赖图 v2 与补丁清单（来自 J）。
4. **未决与失败记录**：所有未闭合项与精确失败点，严禁包装成正面进展。

---

## 3. 给 DeepSeek 的直接启动提示词

> 请阅读 `D:/SHU/ReinhardtStudy/work/18_deepseek_side_tasks.md`，按其中要求在项目目录中并行启动 F、G、H、I、J 五个子代理。严格遵守第 0 节铁律：不得修改任何主线/顶层 canonical 文档，所有报告写入 `work/ds_F_...` 至 `work/ds_J_...`，Lean 新草稿写入 `work/lean_drafts/` 并必须用 `D:\lean4331\lean-4.33.1-windows\bin\lean.exe -DwarningAsError=true` 实测通过。全部完成后，把汇总写入 `work/19_deepseek_side_summary.md` 交回 Gemini 审计，不要主动改动 GPT 主线文件。
