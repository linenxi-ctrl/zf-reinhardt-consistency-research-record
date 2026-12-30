# DeepSeek Fork 专线任务书（纯 `Init` Lean 4 形式化工厂 Q1–Q4 + 工程体检 R）

日期：2026-12-28  
项目目录：`D:/SHU/ReinhardtStudy`  
定位：**充分利用 DeepSeek 无限额度 + Lean 4 编译器硬裁判，不引入 Mathlib 或外部大基数库，全线保持纯 `import Init` + `lean.exe 4.33.1 -DwarningAsError=true`。**  
隔离声明：**不得修改任何 canonical 文档（`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`README.md`、`STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`）；禁止读取 `work/gpt_log/`；禁止触碰 GPT 第十六轮（统一短表 / 辅助种子固定外图 / 尾列）以及主 DeepSeek 正在做的 `K–P` 文件（特别不要动 `LocalProfileEscape.lean`）。**

---

## 0. 为什么不引入外部 Mathlib / 大基数 Lean 库（所有子代理必读）

1. **工具链隔离**：本机为独立 `D:\lean4331\lean-4.33.1-windows\bin\lean.exe`（v4.33.1），无 Lake/Mathlib 缓存；现有 13 个 `.lean` 全部仅 `import Init`。
2. **公理与对象 mismatch**：社区现有 `ZFSet` / `ZFLean` 等库主要构建于 Lean 经典类型论之上以服务 **ZFC** 与集模型强迫，而非无选择 **$\mathsf{ZF}(j)$** 中的真类初等嵌入 $j:V\to V$。
3. **最高性价比**：在数学主线尚未闭合前，纯 `import Init` 的抽象骨架形式化编译秒级完成、零依赖、零维护成本，由编译器 100% 自动验收。

所有新 `.lean` 文件**必须**满足：
- 顶部 `import Init`、`set_option autoImplicit false`；
- 零 `sorry`、`admit`、`axiom`、`constant`、`opaque`、`native_decide`、`unsafe`、`partial`；
- 通过 `& 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe' -DwarningAsError=true <file>.lean`（退出码 0、stderr 0 字节）；
- 文件末尾附 `#print axioms` 输出，并在报告中明确标注“仅验证抽象条件命题，不验证 $\mathsf{ZF}(j)$ 对象”。

---

## 1. 可并行派发给 Fork 子代理的任务（Q1–Q4 + R）

### Q1：`work/lean_drafts/CommonWitnessGeneral.lean`
- 把 `CommonWitnessCriteria.lean` 的 **D2′ 锐性反例**从 `Nat → Bool`（$\omega$ 版）推广到**任意无限良序指标类型 `I`**（有限非空支撑函数族：每初段有匹配见证、递减非空、交为空、无界首真值映射破坏 `bounded`）；
- 形式化 **D4 抽象版**（`BoundedProfiles §6` / `ds_D` 命题 D4）：若某截断指标 `i₀` 使 `s ↦ s ↾ i₀` 在轮廓集 `S` 上单射，且目标 `s₀` 逐层可匹配，则 `s₀ ∈ S`；
- 形式化 `ProfileOrbits.md §5` 的**孤立点局部正面结论**抽象版：双向截断记录相等 + `t₀ ∈ X` 在某层 `η` 唯一决定 ⇒ `t₀ ∈ Y`。

### Q2：`work/lean_drafts/IdealSplitAbstract.lean`
- 形式化 `TraceIdeal.md` 的**引理 AC / 定理 AD 抽象骨架**（小族对 `<χ` 并封闭的抽象公理下的“无界覆盖矛盾”与“回退函数存在正纤维”）；
- 形式化 `MovingCells.md §7` 的 **`Z_m` 有限阶段非紧骨架**（递减条件列 `Z_m` 每层非空但总交为空 ⇒ 任意有限子集 `Q` 不能对所有 `m` 保持非空交）。

### Q3：`work/lean_drafts/Round10_11_Skeleton.lean`
- 为第 10–11 轮桥梁（`AtomOracle.md` / `BoundedProfiles.md` / `CofinalityMerge.md` / `MatchedSuccessors.md`）补充**尚未被 `05_Lean形式化/` 覆盖的纯抽象逻辑骨架**：
  - 抽象“按最小代表序号分类 + 完备滤子挑出一类稳定”引理（对应 `BoundedProfiles §1` / `ProfileTests §2` 第一步）；
  - 抽象“双向截断匹配传递性”与“记录类等价关系商计数保持”；
  - 抽象“短类之并 + 对角交保持正性”骨架（纯滤子/小族公理版）。

### Q4：`work/lean_drafts/Round12_Bridge_Skeleton.lean`
- 补充第 12 轮 `SeparatorLimits.md` / `UniversalTrace.md` / `ds_A_sum_representation.md` 中尚未形式化的纯抽象引理：
  - **引理 A1 抽象版**：给定良基关系上的递归定义 `i ∈ A_w ↔ A_w ∩ i ∉ w_i`，验证存在唯一性与“对偶求值”（若求和定义成立则 `A_w ∈ P ↔ h \ A_w ∈ Q`）；
  - **弱正规超滤子拉回抽象版**（`SeparatorLimits §5` / `ds_C`）：保序嵌入拉回保持真超滤子与“退缩 ⇒ 有界”；
  - **单调 + 尾段有界 ⇒ 全局有界**（`SeparatorLimits §4–5` BO/BP 桥）。

### R：第十五轮后全库工程一致性与精确补丁清单（`work/ds_R_repo_hygiene_r15.md`）
- 遍历全库 Markdown 校验相对链接有无断链；
- 扫描字面 `\n`、`\\forall`、`\\exists`、`\\iff` 及未标注撤回的旧公式 `Q_i(\alpha)=j^{i+1}(\alpha)`；
- 核对第 15 轮 4 篇文档（`ProfileOrbits.md` / `ProfileTests.md` / `LocalProfileWidth.md` / `work/18_high_critical_external_height.md`）在 `PROJECT_MAP.md`、`HANDOFF.md`、`README.md`、`STATUS.md` 中的收录对齐，合并 `ds_I`/`ds_J` 小补丁成一份精确 diff 建议表（只出报告不改原文）。

---

## 2. 汇总输出

全部子代理完成后，由 Fork 主控生成一份精简汇总：`work/23_deepseek_fork_summary.md`，列出：
- 4 个新 `.lean` 文件的编译状态、退出码、stderr、`#print axioms` 条数与未覆盖边界；
- 任务 R 发现的断链/排版/文档未同步项数量及路径。

---

## 3. 直接发给 Fork DeepSeek 的启动提示词

> 请阅读 `D:/SHU/ReinhardtStudy/work/22_deepseek_fork_tasks.md`，并行启动子代理执行 Q1、Q2、Q3、Q4（纯 `import Init` Lean 4 形式化工厂，不安装任何外部库/Mathlib）和 R（全库工程体检）。严格遵守隔离声明：不得修改任何主线/顶层 canonical 文档，不得读取 `work/gpt_log/`，不得触碰 GPT 第十六轮或主 DeepSeek 的 K–P 产出（包括 `LocalProfileEscape.lean`）。每个新 `.lean` 文件必须通过 `D:\lean4331\lean-4.33.1-windows\bin\lean.exe -DwarningAsError=true` 零警告验收。完成后将总汇总写入 `work/23_deepseek_fork_summary.md`。
