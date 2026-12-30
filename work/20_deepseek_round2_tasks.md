# DeepSeek 侧翼并行任务书（第二批 K–P，已与 GPT 第十六轮去重隔离）

日期：2026-12-28  
项目目录：`D:/SHU/ReinhardtStudy`  
调度方：Gemini Pro（副总控 / 审计防火墙）  
执行方：DeepSeek-V4.1 Flash（主控 + 5 个并行子代理）  
主线隔离声明：**已核对 GPT 最新进度：GPT 正在独立推进第十六轮（围绕“统一短表 / 把低序数作为辅助种子加入父项限制单点取值并推进到整条尾列 / 固定外图情形”）。因此本批已彻底撤掉原预研“统一短表”的子任务 O，避免与 GPT 撞车。以下 K、L、M、N、P 五路全部与 GPT 第十六轮零重叠；在 Gemini 复核并决定升级汇报之前，不向 GPT 推送任何中间报告，也不修改任何 canonical 文档。**

---

## 0. 执行铁律（所有子代理必读）

1. **禁止修改主线与顶层文档**：不得修改 `01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`README.md`、`STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`。所有报告写入 `work/ds_K_...` 至 `work/ds_P_...`，Lean 新草稿写入 `work/lean_drafts/`。
2. **禁止触碰 GPT 正在做的方向**：不要尝试“构造覆盖 $d\restriction h$ 的统一短表 $G$”，不要做“把低序数作为辅助种子加入父项 / 固定外图推到尾列”的探索，也不要读取 `work/gpt_log/`。
3. **严禁越界声称**：当前项目既未证明 `ZF(j)` 不一致，也未证明其一致。任何 Lean 抽象证明都不代表对 `j, Q_i, h, HOD, 超滤子` 的验证。
4. **采用第十四轮固定性口径**：$F=j\restriction V_\Gamma$、$Q_i=j^i(F)$、$j(\Gamma)=\Gamma>h+\omega$、$Q_i(j^i(x))=j^{i+1}(x)$、$\forall\alpha<\Gamma\,\exists N\,\forall i\ge N,\,Q_i(\alpha)=\alpha$（逐点非统一，不自动固定 $V_h$ 中任意子集）。
5. **反例优先、诚实标缺口**：遇到证明卡点必须优先构造最小反例（明确区分纯 ZF 抽象反例、ZFC 类比与 `ZF(j)` 内结论），严禁用“显然”“类似”掩盖量词交换或无选择挑选。
6. **统一交付结构**：每份报告必须包含：`1. 结论（已证/条件成立/已否/未决）`、`2. 精确命题与量词`、`3. 逐条依赖清单（含是否用选择）`、`4. 精确缺口或反例`、`5. 是否建议 Gemini 升级汇报给 GPT（红灯 / 支线突破 / 常规归档）`。

---

## 1. 五个零撞车并行子任务（K、L、M、N、P）

### 子任务 K：GPT 第十五轮 4 篇已落盘文档的逐行独立体检（防踩坑最高优先级）

- **背景**：GPT 刚写完第十五轮并已在第十六轮中引用它（特别是 `LocalProfileWidth` 的逃逸引理）。此时对其逐行体检性价比最高——一旦抓出真漏洞并经 Gemini 复核，能立刻避免 GPT 在第十六轮白烧 Plus 额度。
- **必读文件**：
  - `02_覆盖与正规理想分支/ProfileOrbits.md`
  - `02_覆盖与正规理想分支/ProfileTests.md`
  - `02_覆盖与正规理想分支/LocalProfileWidth.md`
  - `work/18_high_critical_external_height.md`
- **重点核查清单**（逐条给出“无误 / 需小补丁 / 实质漏洞”及行号证据）：
  1. **`ProfileOrbits.md`**：
     - §2 复合见证 $d_2=(p\restriction V_{\tau_d})\circ d$、$e_2=(p\restriction V_{\tau_e})\circ e$ 是否严格保持 `OrbitCover` 高起点见证的全部条件、封闭性与源高度余量？
     - §3 平稳分割 $\vec T$ 的 HOD 构造与闭点论证 $p(\beta)=\beta$ 是否严格无选择？
     - §4 奇异情形“固定 $f:\nu\to h$，对每个 $i$ 取首个读数”以及“由 $t\restriction V_\eta$ 唯一决定序数作用推出矛盾”有无隐蔽跳跃？
  2. **`ProfileTests.md`**：
     - §2 关键计数 $\tau^{|\theta+1|} < \chi$（其中 $\tau=(2^h)^{\mathrm{HOD}}$，$\theta\le\tau$）：在当前测度原子分支下，$\chi$ 在 HOD 中可测（从而强不可达），核对 $\tau<\chi$ 是否已有上游证明，以及原文是否漏引了“$\chi$ 在 HOD 中可测/强极限”这一前提；
     - §3 弱正规超滤子与 $m_B(\xi)$ 的合并论证（特别是 $h$ 奇异时的 $H_i$ 构造）是否真的无选择？
     - §4 引理中 $\operatorname{cf}^V(h)>\omega$ 的证明，以及“固定无界多个 HOD 正则基数 $\theta$ 的 $p_i$”是否无漏洞？
  3. **`LocalProfileWidth.md`**：
     - §1 $R_*$ 的存在性与“不把 $h, R_*$ 写进 $\theta(\beta)$、$\vec T(\theta,\delta)$ 的定义”在 $V_\tau$（$\tau>R_*$）中是否严格绝对（特别检查“与每个 OD 闭无界集相交”在 $V_\tau$ 内计算的绝对性！）？
     - §2 逃逸引理及其“固定正则基数处的加强”（特别是行序型界 $\lambda_a < \theta$ 的计算）是否无隐蔽选择？
     - §3 局部分叉定理与推论（$\Theta(X_\eta) > \operatorname{cf}^V(h)$）是否严格成立？
  4. **`work/18_high_critical_external_height.md`**：
     - §1 任意 $\gamma<\delta$ 下 $h_\gamma$ 存在性归谬中，$Q_i$ 固定 $\gamma$ 与 $H_\gamma$、以及 $Q_i\in\mathcal Q_\gamma$ 是否严格无误？
     - §2 $h_{\nu_\gamma} > h_\gamma$ 是否严格成立？
- **输出文件**：`work/ds_K_round15_audit.md`。

---

### 子任务 L：第八轮无界分支 `(U-OPEN)` 实弹试攻与障碍探测

- **背景**：上一轮 H 已把第八轮无界分支压缩为 `(U-OPEN)`（是否存在 OD 正族 $U\subseteq B$ 使命中下标最终超过任意 $t<\chi$）。GPT 完全没碰第八轮。
- **必读文件**：`work/ds_H_branch8_branch9_audit.md`（第八轮部分）、`02_覆盖与正规理想分支/LeastWidth.md`、`TraceLimits.md`、`TraceIdeal.md`、`work/18_high_critical_external_height.md`。
- **具体任务**：
  1. **攻击入口 1（`(8-WIDTH)/(8-cover)`）**：尝试把 `U_ev` 中的序列按命中下标增长速度或首次跨界步数做 HOD/OD 分层，检验能否构造宽度 $<\chi$ 的统一规则或一致 OD 的 $\chi$ 列小族覆盖 `U_ev`；若受阻，精确指出卡在哪一条量词/非 OD 共尾列障碍，并给最小抽象反例。
  2. **攻击入口 2（与 $\operatorname{cf}^V(h)>\omega$ 及 $h_\gamma$ 分层联动）**：检验第十五轮新得的 $\operatorname{cf}^V(h)>\omega$ 与 $h_\gamma$ 分层，能否对 $\operatorname{cf}^V(\chi)=\omega$ 或 `U_ev` 给出新的约束或矛盾。
  3. **攻击入口 3（短枚举引理 `AE`）**：检验能否在 `U_ev` 上把 $(s_n, p_n)$ 压进 $<\delta$ 短枚举，或证明为什么不能。
- **输出文件**：`work/ds_L_branch8_attack.md`。

---

### 子任务 M：第九轮可分割分支 `SPLIT-OPEN` 实弹试攻（重点攻坚 `(9-ODP)`）

- **背景**：上一轮 H 发现一个极锐利的切口——在 `MovingCells.md` 的 `SPLIT` 分支中，定理 `AP` 已排除“固定 $p\in P_c$ + 序数可定义时间界 $g$”。只要 $P_c$ 中存在哪怕一个序数可定义成员 $p$（`(9-ODP)`），就能用 `p` 定义出 OD 的 $N_p(v)$ 并与 `AP` 冲突，直接闭合第九轮可分割分支；GPT 完全没碰第九轮。
- **必读文件**：`work/ds_H_branch8_branch9_audit.md`（第九轮部分）、`02_覆盖与正规理想分支/IdealSplit.md`、`MovingCells.md`、`TraceAtoms.md`、`02_覆盖与正规理想分支/ProfileTests.md`（§4）。
- **具体任务**：
  1. **核心判定 `(9-ODP)`**：在 `SPLIT` 假设下，尝试证明或反驳“$P_c$ 中存在 OD 元素”。特别注意：
     - 能否由 $Q_i\restriction V_R$ 构造出落入 $P_c$ 的成员？（明确核查 $Q_i\restriction V_R$ 是否 OD——通常 $j$ 非纯集合语言可定义，$Q_i$ 未必 OD！）
     - 能否反过来用 `ProfileTests.md §4` 式的闭点论证，**证明 $P_c$ 中根本不可能有 OD 元素**？若能证出，就能彻底盖棺 `(9-ODP)`！
  2. **备选入口（`(9-BOUND)` 与 $Z_m(v)$ 检验门）**：若 `(9-ODP)` 走不通，检查能否不把 $p$ 放进参数、而是对全体 $p\in P_c$ 取一致统计量（如 $\inf_{p\in P_c} N_p(v)$ 或 $Z_m(v)$ 的某种 OD 投影）来绕开 `p` 非 OD 的障碍；若失败，给出精确障碍与最小反例。
- **输出文件**：`work/ds_M_branch9_attack.md`。

---

### 子任务 N：Lean 4 编译器护航——复核 `ProfileOrbits.lean` + 形式化第十五轮三条抽象骨架

- **目标**：继续发挥 Lean 4 编译器的确定性裁判优势，只形式化已落盘的第十五轮结果（不碰 GPT 第十六轮）。
- **具体任务**：
  1. **只读复跑并审计** GPT 刚新增的 `05_Lean形式化/ProfileOrbits.lean`（不得修改原文件！运行 `lean.exe -DwarningAsError=true` 核对退出码、stderr、`#print axioms`，并逐条比对它与 `ProfileOrbits.md` 的逻辑对应及未形式化边界）。
  2. **新建 `work/lean_drafts/LocalProfileEscape.lean`**（仅 `import Init`，`set_option autoImplicit false`，零 `sorry`/零警告），形式化第十五轮另外三条核心抽象骨架：
     - **抽象逃逸引理**（对应 `LocalProfileWidth.md §2`）：若关系 $G$ 覆盖 $t_0$ 且每行受限于统一控制函数 $g$，而 $g$-闭点 $\rho$ 被 $d$ 固定却又在 $d$ 下被移到不交集合 $T_{d(c)}$，则直接矛盾；
     - **抽象编码反推引理**（对应 `ProfileTests.md §4`）：若 $t_1(p(a))=t_2(a)$ 且 $t_1$ 单射，则 $p$ 由 $(t_1,t_2)$ 唯一确定，从而若封闭类 $\mathcal C$ 中两成员可恢复唯一逆复合，则 $t_1,t_2\in\mathcal C \implies p\in\mathcal C$；
     - **共尾度下界抽象引理**（对应 `work/18_high_critical_external_height.md §2`）：若保序映射 $q$ 满足 $q[h]\subseteq h$、$q(h)>h$ 且 $q$ 逐点固定长度 $\nu$ 的共尾列 $f:\nu\to h$，推出与 $q(h)>h$ 矛盾。
- **验收标准**：全部通过 `& 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe' -DwarningAsError=true`，附完整 `#print axioms` 输出与边界说明。
- **输出文件**：`work/lean_drafts/LocalProfileEscape.lean`、报告 `work/ds_N_lean_round15.md`。

---

### 子任务 P：第十至十一轮“中段桥梁”逐行体检（补齐子任务 I 的盲区）

- **背景**：上一批子任务 I 已体检完 `AdaptiveCover §2`、`FixedRanks/RightMap/OrbitCover` 和第十二轮 `BH→BO`，但中间的**第十轮与第十一轮**（从测度原子 `TraceAtoms` 过渡到 `FixedTests` 的 6 篇关键桥梁文档）尚未做逐行无选择体检！GPT 当前不碰第 10–11 轮，而第 12、15 轮（含 `ProfileTests §2`）都直接依赖 `AR/BC/BF` 等定理。
- **必读文件**：
  - `02_覆盖与正规理想分支/AtomOracle.md`（AS、AU 等）
  - `02_覆盖与正规理想分支/AtomBranches.md`（AW、AY 等）
  - `02_覆盖与正规理想分支/BoundedProfiles.md`（AZ 等）
  - `02_覆盖与正规理想分支/CofinalityMerge.md`（BA、BB 等）
  - `02_覆盖与正规理想分支/MatchedSuccessors.md`（BC 等）
  - `02_覆盖与正规理想分支/ParentTrace.md`（BF、BG 等）
- **重点核查清单**（逐条标“无误 / 需小补丁 / 实质缺口”及行号证据）：
  1. 无选择 ZF 核查：每处“取代表 / 取短类并 / 对角交 / 删小族”是否真的只用 HOD 规范良序或序数编码取最小，有无隐藏的 `V`-AC / `DC`？
  2. 量词核查：每条定理的量词次序（特别是 `BC §5`、`AZ §4`、`BF`、`BG`）是否与下游引用完全一致，有无任何地方把 `∀ξ∃w` 偷换成 `∃w∀ξ`？
  3. 计数与完备性核查：`BoundedProfiles §1` 的最小代表数 $\le\tau$ 与 `ProfileTests §2` 引用的 $\tau^{|\theta+1|}<\chi$ 接口是否严丝合缝？`AR` 的删例外对 `BC/BF` 的“无穷多个好步骤”是否严格闭合？
- **输出文件**：`work/ds_P_round10_11_audit.md`。

---

## 2. 汇总与升级汇报机制

请 DeepSeek 主控在 5 个子代理全部完成后，生成总汇总文件 `work/21_deepseek_round2_summary.md`，按四栏归类：

1. **红灯预警（需立即报 Gemini 复核并决定是否急报 GPT）**：子任务 K 在第十五轮 4 篇新文档、或子任务 P 在第十至十一轮 6 篇桥梁文档中发现的任何实质漏洞或未证前提。
2. **独立分支战报（报 Gemini 复核）**：第八轮 `(U-OPEN)`（L）与第九轮 `SPLIT-OPEN` / `(9-ODP)`（M）的攻防结果与新负结果。
3. **确定性资产（可直接验收）**：`ProfileOrbits.lean` 复核结果 + `LocalProfileEscape.lean` 零警告通过日志（N）。
4. **未决与失败记录**：严禁包装成正面进展。

---

## 3. 给 DeepSeek 的直接启动提示词

> 请阅读 `D:/SHU/ReinhardtStudy/work/20_deepseek_round2_tasks.md`，按其中要求在项目目录中并行启动 K、L、M、N、P 五个子代理（注意：原 O 已取消，不要做“统一短表”或“辅助种子固定外图”，也不要读取 `work/gpt_log/`）。严格遵守第 0 节铁律：不得修改任何主线/顶层 canonical 文档，所有报告写入 `work/ds_K_...`、`work/ds_L_...`、`work/ds_M_...`、`work/ds_N_...`、`work/ds_P_...`，Lean 新草稿写入 `work/lean_drafts/LocalProfileEscape.lean` 并必须用 `D:\lean4331\lean-4.33.1-windows\bin\lean.exe -DwarningAsError=true` 实测通过（同时只读复跑 `05_Lean形式化/ProfileOrbits.lean`）。全部完成后，把汇总写入 `work/21_deepseek_round2_summary.md` 交回 Gemini 审计，不要主动改动 GPT 主线文件。
