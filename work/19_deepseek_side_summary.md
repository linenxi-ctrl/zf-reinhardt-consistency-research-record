# 19　DeepSeek 侧翼任务汇总（F–J）：交 Gemini 审计

日期：2026-12-27 晚
任务书：`work/18_deepseek_side_tasks.md`
执行：DeepSeek V4.1 Flash 1214（主控）+ 5 个并行子代理（ds-f-lean / ds-g-antichain / ds-h-branches / ds-i-foundation / ds-j-dependency）
隔离声明：本次 **未修改任何 canonical 文档**（`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、README.md、STATUS.md、HANDOFF.md、PROJECT_MAP.md 全部未动）。所有产出只写在 `work/` 与 `work/lean_drafts/`。未向 GPT 推送任何中间报告。项目仍未证明 `ZF(j)` 不一致，也未证明其一致。

> 注：本文件写作时点（22:5x），GPT 主线刚在推进第十五轮（`ProfileOrbits.md` / `ProfileTests.md` / `LocalProfileWidth.md`，以及 `work/18_high_critical_external_height.md`），与本次 F–J 侧翼任务互不影响；那份 `work/18_high_...` 与任务书 `work/18_deepseek_side_tasks.md` 只是编号重名，内容无关。

---

## 一、红灯预警

### 1.0 结论：上游**未发现**实质地基漏洞（可放心推进）

子任务 I 逐行审计了三块，**没有发现需要立刻中止主线的前提漏洞，也没有反例**：

- **AdaptiveCover §2 的 h 存在性归谬（已证）**：归谬假设下的序列 H（$H_0=\delta+1$，后继取严格超过全部合格像的最小 $\beta$，极限取上确界）递归规则只用 $\delta$ 与纯集合语言；ZF 中由超限递归+替代得到集合 H，由唯一性得 $j(H)=H$，$j(H_\kappa)=H_{j(\kappa)}\ge H_{\kappa+1}$ 与后继构造矛盾。$h>\delta$、$h$ 极限、$h$ 封闭、对 $\xi<h$ 有 $\Theta(V_\xi)<h$ 全部成立；"取界"可改为 sup、"取限制"用分离，**无隐藏选择公理**。
- **FixedRanks / RightMap / OrbitCover（条件成立，逐条无误或需小补丁）**：引理 1、定理 I、定理 J/K、§6 $\Theta(X_\alpha)<\delta$、定理 O、定理 P（只在共同固定对保序，文档已注明）、§4(1)、§5 轨道、定理 Q/R/S/T、§6 判据均成立；"取首个代码 / 按规范良序取首个"都是序数编码取最小，**不是选择**。
- **BO 上游链 BH→BI→BJ→BK→BL→BM→BN→BO（每一跳在 ZF 下成立，不用选择）**：**BM 的 D-极限粘合确实依赖"可定义挑选"，但那是"按 BI 标记顺序取首个标记组"——序数编码取最小，非 AC**；若原句只写"取一个标记组"才需要 AC。建议把"按 BI 标记顺序"显式写出（子任务 I 的补丁 P19）。`SeparatorLimits §5` 的 $\mathcal W_h$ 良序边界：正文 L116 已明写采用 No-Berkeley §3 定义（$h^h/D$ 良序），`work/13` 要求的修补已完成。

### 1.1 三条"软预警"（不是地基漏洞，但建议 Gemini 过目后决定是否提示 GPT）

1. **canonical 文本仍留一条已被证为假的充分条件**（子任务 J 发现，位于 `02_覆盖与正规理想分支/SeparatorLimits.md:140`）：正文仍把"在弱正规超滤子大集上严格退缩"写成可攻的充分条件。上一轮 `ds_B` 定理 5.1 + 推论 5.2、`ds_A` 命题 A5 已证明它对 BK 匹配对的**任意**分离集合**为假**（等价于 $A\in\mathcal B_*$，而 BK 分离集合 $A\notin\mathcal B_*$）。建议 GPT 改写该句（属内容修正，需 Gemini 知情）。
2. **H 的两个技术警号**（详见第二节 H）：
   - $\operatorname{cf}^V\chi=\omega$ **不提供 OD 共尾列**，因此不能拿 $V$ 中共尾列去套引理 AC；
   - `AP` 的 $g$ 必须是序数可定义的：若 $g$ 的定义用了非 OD 的 $p$ 的图作参数，AP 不能应用（且若 $P_c$ 中有 OD 的 $p$，立即得 $(9\text{-ODP})$ 与 AP 矛盾）。
3. **固定性勘误的落实**：规范文本中错误公式 `Q_i(α)=j^{i+1}(α)` 只剩 6 处，全部是否定句/勘误横幅/带撤回标记的历史正文；`AdaptiveCover.md:106` 注记标题已带"已撤回"；README/STATUS 已补 $\Gamma>h+\omega$ 与 $j(\Gamma)=\Gamma$。仅提示 README 第 13 轮小节标题可加撤回标记（排版建议）。

---

## 二、支线裁决（报 Gemini 复核）

### 2.1 G 的裁决：**L1 是新的实质缺口**（不是"可证"，也**不能**据此宣布求和表示路线关闭）

- **不能证明**：No-Berkeley §3 引理 2 对 $\triangleleft_h$ 只证了传递性 + 良基性（$\rho_h$ 是秩、$\triangleleft\Rightarrow\rho$ 严格增）；其 $r_E(D)$ 构造从不比较任意两个 $D,E$。G 给出一个 3 元的**纯 ZF 抽象反例**：良基严格序 + 秩函数 + 检验代数一致 + 同父 +「无允许函数投影」占位下，$\rho(b)=1\ne0=\rho(c)$ 而 $b,c$ 不可比。
- **不能否证**：没有 $\mathsf{ZF}(j)$ 内的反例，也没有把 ZFC 反例搬来。
- **裁决**：L1（BK/BF 候选对 $P,Q$ 之间是否必有 $P\triangleleft_h Q$ 或反向求和表示）= **新的实质缺口**。
- **BK/BF 附加约束在 $\triangleleft$ 上中立**：若 $P\triangleleft_h Q$，A1 给分离集 $A_w$，A2 给 $A_w\notin\mathcal B_D$；所以 $\mathcal B_D$/$\mathcal B_*$ 一致与"有和表示"不矛盾；BG 的"无允许参数函数投影"也不排除和表示。现有文件中唯一把"同父项"与 $\triangleleft$ 挂钩的是 Fibre 定理 D / RightMap（要求可恢复或共同固定），而 BF 长类恰好排除可恢复。
- **ZFC 类比（**只作直觉，不可搬进 $\mathsf{ZF}(j)$ 推理**）**：$\triangleleft$ 即 Goldberg 的 Ketonen 序（arXiv:1810.04284 定义 4.5）；Goldberg 定理 1.3：Ketonen 序线性 ⇔ UA，UA 独立于 ZFC；正规测度上 Ketonen = Mitchell。在"最小可测基数 $\kappa$ 上两个正规测度 $U_1\ne U_2$"的 ZFC 模型（Friedman–Magidor 一类强迫，报告按摘要转述、注明未逐字核对）中二者 Mitchell-不可比 ⇒ Ketonen-不可比，且二者 Ketonen 秩都 $=\kappa$（**同秩**）。
- **诚实缺口（G4′）**："不同秩 + 不可比"的 ZFC 构造**失败**（取 $V=e_*(U\otimes U)$ 非正规，实际可证 $\bar U\triangleleft_h\bar V$）。故"不同秩是否必可比"在 ZFC 真实超滤子层**本报告未构造反例**。
- **建议**：把 (L1) 登记为与 $(CW_\alpha)$ 同级的独立未决命题，**不要**当可推进的中间目标；即便将来证出 L1，A1/A2 只给出 $\mathcal B_D$ 外的分离集，A4/A5 说明"再推低秩"与矛盾等价，故 L1 也不是收尾命题。

### 2.2 H 的裁决：第八轮无界分支压缩为 `(U-OPEN)`，第九轮可分割分支压缩为 `SPLIT-OPEN`（都未决）

**第八轮无界分支（未决，不是已否）**
- 压缩为 `(U-OPEN)`：是否存在 OD 正族 $U\subseteq B$，使每条 $v\in U$ 的命中下标最终超过任意给定 $t<\chi$（`(U_ev)`）。
- 已证二分 `(DIC8)`：`(U_ev)` 或「$\chi$ 在 HOD 中正则且存在有界正族 $D$」。
- 已证上下界：`U_cof` 上的定理 AF（$\chi$ 个一致 OD 小族并仍小）；引理 AE（$(s_n,p_n)$ 落入 $<\delta$ 短枚举时只有有限多个命中）。
- `U_ev` 与 `D` **可以并存**，杀死某个 `U` 不等于杀死无界分支。
- 精确弱点：`U_cof` 严格弱于 `U_ev`；$\operatorname{cf}^V\chi=\omega$ **不提供 OD 共尾列**，不能拿 $V$ 中共尾列套引理 AC；AD 只能固定一个值，**可数交保正性未证**。
- 优先攻击入口：`(8-WIDTH)`/`(8-cover)`——造 $<\chi$ 宽度的 OD 规则或一致 OD 的 $\chi$ 列小族覆盖 `U_ev`；次选 $(s_n,p_n)$ 的 $<\delta$ 短枚举入口（引理 AE）。

**第九轮可分割分支（未决）**
- 在 `(SPLIT)`（存在 HOD 中 $\delta$ 个两两不交的 $\mathcal J$-正集）下，已有 AJ/AK/AL/AM/AP/AQ 全部已证。
- 关键边界：外移点 $\eta=\eta_c$ 取 $\gamma\ge\omega$ 时 $\eta\notin S$，故 $\eta\in\mathcal J$，**不能拿它收尾**（`(ETA-OUT)`）；AP 已排除固定 $p\in P_c$ 与序数可定义 $g$ 之间的均匀时间界，但 $p$ 一般未被证明为 OD。
- $Z_m(v)=\{p\in P_c:\forall i\le m\;p(b_i(v))<A(v)\}$：每个 $m$ 非空，但 $\bigcap_m Z_m(v)=\varnothing$，任意有限 $Q\subseteq P_c$ 不能覆盖所有后续阶段——分支内部已证的"有限阶段不紧"现象。
- 优先入口：`(9-BOUND)`（固定 $p\in P_c$ 与序数可定义 $g$ 给 $N_p\le g$ 于 $D_{S_c}$ 的 OD 正族）或更强的 `(9-ODP)`（$P_c$ 中有 OD 的 $p$）；次选用 $Z_m$ 作"检验门"。
- **与主线的关系**：H8/H9 的已证内容**不依赖** $(CW_\alpha)$、BK/BC/BP、$\mathcal B_*$；$(CW_\alpha)$ 的证明也不依赖 H8/H9。$Z_m$、`TraceAtoms §4` 有限树与 $(CW_\alpha)$ 只是"局部可实现 ≠ 共同对象"的同型障碍，互不蕴含。但完整 $\mathsf{ZF}(j)$ 反证仍须同时排除 `U_ev` 与 `SPLIT`；`TraceAtoms §2` 还表明若 $\chi$ 在 HOD 不可测，则 `SPLIT` 被强制。
- **建议**：不并入 GPT 当前 $(CW_\alpha)$ 主线，但请 Gemini 复核并转报 GPT，把 H8/H9 登记为两条独立必需分支。

---

## 三、确定性资产（可直接验收）

### 3.1 子任务 F：Lean 4 新引理（实测通过）

| 文件 | 行数 | 退出码 | stderr | `#print axioms` |
|---|---:|---:|---:|---:|
| `work/lean_drafts/QiTail.lean` | 343 | 0 | 0 字节 | 13 |
| `work/lean_drafts/CommonWitnessCriteria.lean` | 327 | 0 | 0 字节 | 8 |

- 命令（最终一次实测）：`lean.exe -DwarningAsError=true QiTail.lean` / `CommonWitnessCriteria.lean`，均在 `work/lean_drafts` 内执行。
- 两文件 `sorry`/`admit`/`native_decide`/`axiom`/`constant`/`opaque`/`unsafe`/`partial` 全零匹配，仅 `import Init`；未留 `.olean`/`.ilean`；唯一 `noncomputable` 是 `CommonWitnessCriteria.firstTrue`（`Classical.choose` 定义，非公理）。
- 21 条 axioms：4 条无公理；分项 propext 15、`Classical.choice` 9、`Quot.sound` 16（同条可含多个）——均为 Lean 内核元理论公理，不等于在 $\mathsf{ZF}(j)$ 加入选择。
- **QiTail.lean 已证（抽象层）**：`tail_moved`、`tail_transport`/`moved_transport_to_tail`、`fixed_of_j_fixed`（用**正确公式** $s_i(j^i x)=j^i(jx)$）、`controlled_eventuallyFixed`（抽象版定理 T，假设线性三分 `hlin`、最小原则 `minp`、`j` 保持受控类 `hK`、搬运 `htrans`、最小性沿 $j$ 搬运 `hmin`、`hiter`；结论 $\forall x\in K,\exists N,\forall i\ge N,s_i x=x$，逐点非统一 N）、`min_fixed_of_transport`+`controlled_eventuallyFixed_of_min_fixed`（以任务书 `h_min` 为直接假设、**零公理依赖**）、`Model.sharpness`（显式模型满足主定理全部前提且逐点结论成立但 $\neg\exists N\forall x\forall i\ge N$ —— 证明逐点量词次序是最强形式）。
- **CommonWitnessCriteria.lean 已证（抽象层）**：`decreasing_intersection_nonempty`（D1 抽象版）、`d2_stage_matching`/`d2_family`/`d1_boundedness_fails`（D2′ 的 ω 版反例，有限支撑 `Nat→Bool`）、`weakNormal_equivalence`（定理 5.1 抽象版：极简超滤子代数 + `m ≤ id` + BP 假设下 $A\in\mathcal B_*\Leftrightarrow N(S_A)\Leftrightarrow\neg N(E_A)$）、`not_Bstar_of_separated`/`separated_E_mem`/`separated_strict_descent_not_large`（推论 5.2 抽象版）。
- **边界（重要）**：全部是**条件命题**；文件不含 $V$、$\mathsf{ZF}(j)$、$j:V\to V$、$Q_i$、$F$、$\Gamma$、$\delta$、$h$、$V_h$、HOD、超滤子、$\Theta$、$\operatorname{cf}$、$m_A$、$\mathcal B_*$ 的定义。**不声称不一致，也不声称一致**；不验证 $j,Q_i,h,HOD,$ 超滤子。`htrans`/`hmin` 是"$j$ 初等性搬运 + 最小性"的抽象假设；D1 的 `bounded` 与 $\Theta(W)\le\operatorname{cf}(\theta)$ 的等价翻译**未在 Lean 中证明**；D2′ 只做了 $\omega$ 版，任意序数版未形式化；BP/弱正规/BO 仅作假设。
- **验收建议**：不需要向 Gemini 申请升级给 GPT；按 §2 第 3 栏"确定性资产"归档。

### 3.2 子任务 J：全库依赖图 v2 + 文献边界 + 排版补丁清单

- 产出：`work/ds_J_dependency_v2.md`（约 90.7 KB、583 行）。覆盖 `01_主线/` 8 篇 + `02_覆盖与正规理想分支/` 15 篇 + `03_辅助/` 8 篇，逐篇 31/31。
- 表行 159 行（01:49、03:32、02:78），含机器可复算的 `主类` 列与 `兼类`、`用选择？`、行号证据。有效主类 156 条：**(1)=27，(2)=118，(3)=4，(4)=4，(5)=3**；另有 3 行为主类 `—` 的注/缺口行。
- 分类规则：(5) 优先；主线 $(CW_\alpha)$/$\mathcal B_*$ 阻塞归 (3)；第 8/9 轮剩余情形归 (4)；引用子任务 I 正在复核的上游项归 (2)；其余（固定性勘误后恢复且无其他上游引用）归 (1)。
- 附录含 **v1→v2 变化点**：原 `work/04_dependency.md` 的 D1–D19 "Q_i 固定 h 重证清单"全部废弃/重分类；TestChain §5–§6 从 v1 (c) 转为 (1) 或 (2)；旧公式与第 13 轮高度缺口归 (5)。
- **文献边界（附录 A）**：Goldberg–Schlutzenberg Theorem 6.1 只给 $\operatorname{crit}(k)<\lambda=\delta$，**不能**给 $\ge\delta$ 或 $>h$ 的 $V_\alpha\to V_\alpha$ 嵌入；Goldberg 2106.05916 的测度基数/正则基数/wellordered collection 只是结构后果与未来弱选择工具；McCallum v2 已撤回；`hzyhhzy/large-cardinal-research` 仍是未经同行评审预印本，rank Berkeley 仍 open；**无选择下的 Ketonen/Mitchell 序**：现有资料没有可直接引用的 ZF 线性化/可比性定理，项目 $\triangleleft_h$ 只有良基、传递与 $\rho_h$，没有全序性，L1 仍是真缺口；$\Theta(V_h)\ge h^+>h$，现有 $\Theta$ 界都不覆盖见证轮廓族（$\Theta(S_\beta)\le\operatorname{cf}^V h$ 是无来源的独立缺口）；弱正规超滤子 $N=f_*D$ 构造在 $D\in\mathcal W_h$ 与 BO 下成立。
- **排版/记号补丁清单（附录 B，本次未改原文）**：
  - P1 `01_主线/TestChain.md:109`：行尾字面 `\n` → 删除
  - P2 `01_主线/TestChain.md:121`：`$$\\forall...` 双反斜杠 → 单反斜杠
  - P3 `02_…/SeparatorLimits.md §5`：$D\in\mathcal W_h$ 已存在（L116），建议再补"严格退缩/强无界/弱正规"的公式
  - P4 `02_…/CofinalityMerge.md:9`：$j(h)=h$ 的 $\delta$-可定义性句加"待 I.1 复核"；区分 $Q_i(h)=h$（已由第 14 轮给出）与 $j(h)=h$
  - P5 `01_主线/AdaptiveCover.md:30`："显然 $h>\delta$"改一句证明
  - P8 `02_…/SeparatorLimits.md:140`：旧充分条件需按 `ds_B` 定理 5.1 改写（内容修正，需 GPT 授权）
  - P6/P7/P9–P11 等记号统一（$\triangleleft_h$ / `\lhd_h`、$\operatorname{cf}^V(h)$ 写法）

---

## 四、未决与失败记录（严禁包装成正进展）

### 4.1 未决（本轮没有推进为已证）

| 项 | 状态 | 来源 |
|---|---|---|
| **L1**（BK/BF 候选对之间存在 $P\triangleleft_h Q$ 或反向求和表示？） | **未证也未否**；G 裁决为"新的实质缺口"；ZFC 类比给不出 ZF(j) 反例 | G |
| **$(CW_\alpha)$** | 未决（GPT 主线独立推进中，本侧翼未触碰） | work/17 |
| **第八轮无界分支 `(U-OPEN)`** | 未决；H 给出精确压缩命题与二分 | H |
| **第九轮可分割分支 `SPLIT-OPEN`** | 未决；H 给出精确压缩命题与 `(ETA-OUT)` 边界 | H |

### 4.2 失败记录（证明尝试失败之处）

- G 的 "不同秩 + 不可比" ZFC 构造失败（`G4′`）：$V=e_*(U\otimes U)$ 非正规，实际可证 $\bar U\triangleleft_h\bar V$。
- G 的"由 BK/BF 约束排除反链"尝试失败：约束在 $\triangleleft$ 上中立。
- F 如果把"$\Theta(W)\le\operatorname{cf}(\theta)$"直接形式化，需要序数/`otp`/`cf` 基础库——本轮只形式化了 bounded 版 D1；任意无限序数 $h$ 版、D2 一般锐性、D3、D4 均未形式化。
- H：`cf^V χ = ω` 不给 OD 共尾列；`AP` 对非 OD 的 $p$ 不能应用。

### 4.3 本轮未做的

- 没有证明 `ZF(j)` 不一致，也没有证明其一致。
- 未发现任何上游实质漏洞（不构成"红灯"）。
- 未修改任何 canonical 文档；未向 GPT 推送中间报告。

---

## 五、给 Gemini 的合并建议

1. **红灯**：无实质漏洞；但 `SeparatorLimits.md:140` 的旧充分条件与 `ds_B` 定理 5.1 冲突，建议 Gemini 复核后请 GPT 改正文（属内容修正）。
2. **支线裁决**：G —— L1 是新的实质缺口，登记为与 $(CW_\alpha)$ 同级；H —— H8 → `(U-OPEN)`、H9 → `SPLIT-OPEN`，作为独立必需分支登记（不并入 $(CW_\alpha)$，但完整反证必须同时排除）。
3. **确定性资产**：F 两个 Lean 文件（21 条 axioms，零警告）与 J 的依赖图 v2（159 行、5 类）+ 文献边界 + 补丁清单可直接归档验收。
4. **是否升级给 GPT**：建议升级（非紧急），内容为上述 1–2 两条 + 一个小补丁清单；不包含任何"已证"新结论。

---

## 六、本轮新增文件路径

- `work/lean_drafts/QiTail.lean`
- `work/lean_drafts/CommonWitnessCriteria.lean`
- `work/ds_F_lean_new_lemmas.md`
- `work/ds_G_sum_order_antichain.md`
- `work/ds_H_branch8_branch9_audit.md`
- `work/ds_I_upstream_foundation_audit.md`
- `work/ds_J_dependency_v2.md`
- `work/19_deepseek_side_summary.md`（本文件）

未新增/未修改其他文件。
