# 40　两篇 2026-12 下旬集合论预印本评估：对 ZF(j) / ReinhardtStudy 的影响、可借鉴工具与战略风险

日期：2026-12-28　执行：DeepSeek（主控）+ 5 个并行子代理（S1 精读 Goldberg / S2 精读 Poveda / S3 对 ZF(j) 的直接影响 / S4 搬运性排查 / S5 战略）
工作目录：`D:\SHU\ReinhardtStudy`　全部推导在无选择 ZF(j) 背景下工作；未修改任何 canonical 文件。

**阅读范围与证据分级**（全文统一标注）：
- 【原文】＝ 直接读到 PDF 抽取文本（`work/papers_202612/CanonicalModel.txt` 792 行 / `Poveda_2612.36019.txt` 722 行），给行号。
- 【原文自述】＝ 论文作者自述（含 AI 声明、致谢、状态声明）。
- 【二手】＝ web 检索得到的公开信息（只有摘要/片段，附 URL，需警惕）。
- 【推断】＝ 我们的判断，不是任何一方已证结论。
- 【项目】＝ 项目已有结论（HANDOFF / STATUS / 01_主线 / work 报告）。

---

## 0　一页结论（先看）

1. **两篇都完全不涉及 Reinhardt / Berkeley 基数 / I0 / 无选择大基数**（原文 0 次提及；`Berkeley` 只出现在 Goldberg 的作者机构名）。两篇都在 **ZFC + 大基数** 下工作：Goldberg 假设 ZFC + proper class of supercompact；Poveda 假设 ZFC + proper class of Woodin + supercompact。**对 ZF(j) 的真相（不一致/一致）没有直接逻辑含义**：既不证明 ZF(j) 不一致，也不证明其一致，也不构造 `j:V→V` 的模型。【原文/检索】
2. **但它们确实“砍掉”了项目文献层唯一明确押注的 HOD 路线**：Goldberg Thm 3.11（`proper class of extendible ⇒ HOD conjecture false`）在 ZFC 中否证了 HOD 猜想，而项目过去（`work/05_literature.md:250` 等）把它当作“等待证明的外部前提”。【原文定理 + 二手】
3. **对项目主线的技术性影响 = 0 条可直接搬的定理**：Galvin–Hajnal 秩 `‖f‖_κ`、canonical sets、`Q_{<κ}` generic 无关性、Tower Sealing、self-generic 结构 `X*` 都依赖 AC / forcing theorem / 全局良序 / `P_{ω1}`-club 滤子，**在纯 ZF(j) 下逐项不可搬**。唯一可能“需改造”的候选是**把 Galvin–Hajnal 序压到 δ-序数层（δ-版 `<_GH^δ`）**，但那是 δ-序数 club 上的改法，不依赖两篇论文的具体定理。【推断】
4. **项目三条现行主线（(CW_α)/small family 试金石；[η,η⁺) 编码层；HOD amenability 墙）中，前两条不受影响，第三条受损**（受损的是“可跨过”期待，不是已证定理）。`HANDOFF.md`/`STATUS.md`/`PROJECT_MAP.md`/`README.md` 中「HOD 猜想」出现 **0 次**（已 grep 核实），主线证明不依赖它。【项目】
5. **战略建议**：主线继续攻 **[η,η⁺) 编码层**（`ImageClubFilter`/`CofinalTables`/`StationaryEscape` 第 3–4 节）；降级/封存 HOD 押注路线（S5 列 33 条、其中 18 条建议降级）；并行低投入整理「精确障碍定理」候选。

---

## 1　论文基本信息与可信度边界

### 1.1 两篇的身份

| 项 | Goldberg `CanonicalModel.txt` | Poveda `Poveda_2612.36019.txt` |
|---|---|---|
| 标题 | A canonical model of set theory（L3） | The failure of the Ultimate-L conjecture（L3） |
| 署名 | Berkeley Inner Model Theory Group（L4）；正文自述本版由 Gabriel Goldberg 执笔、可能再加作者（L12–14）【原文自述】 | Alejandro Poveda（L4） |
| 日期 | December 27, 2026（L5）；作者主页快照显示 Dec 26 | arXiv:2612.36019v1 [math.LO] 21 Dec 2026（L34） |
| 状态 | **非 arXiv**（检索未见条目）、无 DOI、无期刊；作者主页自托管预印本；**未同行评审** | arXiv 预印本 v1；**未同行评审**（第三方 Lean 仓库 README 也注明 not refereed） |
| 工作背景 | “We work throughout in ZFC assuming a proper class of supercompact cardinals.”（L52） | ZFC（L590, L623, L669, L676）+ proper class Woodin + supercompact |
| AI | **significant use of AI**：模型 N 的定义源于与 GPT-6.3 Astra 的长对话，“the central stationary tower constructions are due to Astra”；Elliot Glazer 做了 “an extensive AI audit”（L732–737）【原文自述】 | **“No use of AI was made in the completion of this paper.”**（L682–684）；致谢 Goldberg、Magidor、Sargsyan、Velickovic、Woodin 读稿 |

### 1.2 可信度边界（措辞据此）

- Goldberg 文对 **Thm 3.10 自己写 “We state the next theorem somewhat vaguely”**（L702–704），未给证明，而 Thm 3.11 的证明第一句就视它成立（L719–720）。【原文自述】
- Thm 3.11 的证明引用了外部 [24] Woodin *Suitable Extender Models I*（class iteration）与 [25] Woodin *In search of Ultimate-L* 的 Thm 3.39（HOD dichotomy），编号未在本项目核对。【原文】
- 两篇互为依赖：Goldberg 的 §2.4 直接用 Poveda 的 Theorem 2.16（L260–261），整条线最终依赖 Poveda 预印本。
- Poveda 的 Cor 3.8 依赖 Woodin 的未证 Remark（[Woo19, Remark 4.4]，L637 起），Cor 3.9 还需 ZFC + extendible 的一致性假设（原文论述）。
- 故本报告凡用 Thm 3.11 都写成「**若 Thm 3.11 成立**」或「在原文的证明链下」；两篇都应当作「作者声称的预印本结论」，不能当作已确认的 ZFC 定理直接引用。

---

## 2　核心定理与假设核查

### 2.1 Goldberg：canonical 的核心定义

**Galvin–Hajnal 序（`<GH`）**（L73–77）：
$$f <_{GH} g \iff f(a \cap X_f) < g(a \cap X_g)\ \text{对 club 多个 } a \in P_{\omega_1}(X_f \cup X_g),$$
其中 $G$ 是类函数 $f: P_{\omega_1}(X) \to \mathrm{Ord}$，$X_f$ 是支撑（support），$G_{<\kappa}$ 为 $|X_f|<\kappa$ 的 $f$；$\|f\|_\kappa$ 是 $f$ 在 $(G_{<\kappa}, <_{GH})$ 中的 **Galvin–Hajnal 秩**。原文没有给出 $\|f\|_\kappa$ 的显式公式，只把它当作该良基序的序数秩（S1 已注明）。

**Definition 2.1**（L78–85）：
- 称 $f \in G_{<\kappa}$ 为 **$\kappa$-canonical**，若它是 $G_{<\kappa}$ 中秩 $\|f\|_\kappa$ 的 $\le_{GH}$-最小函数；
- 序数集 $S$ 称 **$\kappa$-canonical**，若它在任何 $\kappa$-canonical 函数下的前像**包含一个 club 或与一个 club 不交**；
- 若存在 supercompact $\kappa$ 使 $f$（或 $S$）为 $\kappa$-canonical，则称其 **canonical**；$\eta$ 的 canonical 子集记 $C_\eta$。

**Definition 2.2**（L90–99）：$N$ 是包含所有 canonical 序数集、且对 $P_{\omega_1}(X)$（$X\in N$）上的 club 滤子谓词封闭的最小内模型；等价地 $N = \bigcup_{\eta\in\mathrm{Ord}} L(C_\eta)[F_\eta]$，其中 $F_\eta$ 是 $P_{\omega_1}(C_\eta)$ 上的 club 滤子。

**动机/来源**（L44–47）：类比 Feng–Magidor–Woodin 的 universally Baire 集、Steel 的 $\mathrm{Hom}^2$、Müller–Sargsyan 的 uB powerset；stationary tower 刻画让人想起 Taranovsky。

### 2.2 Goldberg：主要定理与其证明链

| 编号 | 陈述（原文意译，保留量词） | 位置 |
|---|---|---|
| Thm 2.3 (Invariance) | 若 $\kappa$ supercompact，$G\subseteq Q_{<\kappa}$ 是 $V$-generic，$j:V\to M$ 是 associated generic ultrapower： (1) $j\restriction\mathrm{Ord}$ 与 $G$ 的选择无关； (2) 序数集 $S$ canonical $\iff$ $j(S)$ 与 $G$ 无关； (3) $N^M = N^{V[G]}$； (4) 在 $V[G]$ 的某个 forcing 扩展中存在 $V$-generic $H\subseteq\mathrm{Col}(\omega,<\kappa)$ 使 $N^{V[G]}=N^{V[H]}$ | L101–110 |
| Thm 2.5 | $\kappa$ supercompact，$H$ Col-generic $\Rightarrow$ 进一步 forc 后存在 $N\to N^{V[H]}$ 的 elementary embedding，故 **$N$ 的理论对 set forcing 不变** | L122–124 |
| Lemma 2.6 | 若 $\kappa$ supercompact 且 $j:V\to M$ 是 $Q_{<\kappa}$-generic ultrapower，则对任意 $A\in N$，$j(A)\cap V$ 与 generic 选择无关 | L133–134 |
| Thm 2.7 | $C_\eta = \mathcal P(\eta)\cap N$ | L140 |
| Thm 2.8 | 对任意 $X\in N$，$P_{\omega_1}(X)$ 上的 club 滤子限制到 $N$ 是一致正细超滤子 | L142–143 |
| Cor 2.9 | **$N$ 中 $\omega_1$ 是 supercompact 基数** | L152 |
| Thm 2.10 | $N$ 中每个实数集都是 universally Baire | L153 |
| Cor 2.11 | $N\vDash \mathrm{AD}_{\mathbb R}$ | L168 |
| Thm 2.13 | 函数/集合的 $\kappa$-canonical $\iff$ $Q_{\delta}$-canonical（对 supercompact $\kappa\le\delta$）；Cor 2.14：在一个 supercompact 上 canonical 即在所有上 canonical | L189–196 |
| Thm 2.15 | **Canonical function theorem**：每个序数都由一个 hereditarily $Q_{<\kappa}$-canonical 函数表示 | L200–201 |
| Thm 2.16 | **Poveda**：若 $j:V\to M$ 是 $Q_{<\kappa}$-generic ultrapower，则存在 $M$-generic $H\subseteq j(P_\lambda)$ 使 $\bigcup H=j[V_{\lambda+\omega}]$ | L260–261 |
| Thm 2.24 | $V_\kappa$ 中的 countably distributive proper forcing 保持 canonical 序数集及其 canonical 像；推论 $ (C_\eta)^{V[g]}=C_\eta$ | L417–418 |
| Thm 2.29 | Sealing theorem（canonical 版）：$C_\eta^M = C_\eta^{V[G]}$ | L485–487 |
| Thm 2.31 | 存在 $V$-generic $H\subseteq\mathrm{Col}(\omega,<\kappa)$ 使 $V[G][H]$ 同时是 $V[G]$ 和 $V[H]$ 的 countably distributive proper 扩张 | L529–530 |
| Thm 3.3 | 若 $\kappa$ supercompact，$i:V\to P$ 初等且 $\mathrm{crit}(i)>\kappa$、$P$ 对 $<\kappa$-序列封闭，则对所有 $\eta$，$i\restriction C_\eta \in N$；若还有 $V_{i(\eta)+\omega}\subseteq P$ 则 $i\restriction C_\eta\in N^P$ | L616–618 |
| Thm 3.6 |（Usuba/Woodin）$W$ 是 $\delta$-supercompact 的 weak extender model $\Rightarrow$ $W$ 有 $\delta$-cover 与 $\delta$-approximation 性质 | L659–660 |
| Thm 3.7 | 若 $\delta$ extendible，则 $N$ 是 $\delta$-supercompact 的 weak extender model（从而有 $\delta$-cover / $\delta$-approximation） | L668–669 |
| Thm 3.10 | 第一个 extendible 之上，$V$ 中的大基数性质 downward absolute to $N$（**原文自称 “stated somewhat vaguely”，未给证明**） | L702–706 |
| Prop 3.12 | $N$ 中每个正则不可数基数经 $\omega$-club 滤子可测 | L711–712 |
| Prop 3.13 | 若 $\lambda$ 是 extendible 的奇异极限，则 $\lambda$ 在 $N$ 中奇异且 $(\lambda^+)^N=\lambda^+$ | L714–715 |
| **Thm 3.11** | **“Assume there is a proper class of extendible cardinals. Then the HOD conjecture is false.”** | L64–65, L708–709 |

**Thm 3.11 的 7 步证明链**（L719–729，逐句）：
1. 由 Thm 3.10，$N$ 含 proper class 个 extendible 基数；
2. 用 Woodin 的 class iteration of collapse forcings（[24] proof of Thm 226）在 $N$ 上力迫，得到 $W\vDash\mathrm{ZFC}$ + proper class extendible；
3. 该力迫 weakly homogeneous，故 $\mathrm{HOD}^W\subseteq N$；
4. 由 Prop 3.12 + Prop 3.13，$N$ 满足“对 proper class 多个奇异 $\lambda$，$\lambda^+$ 可测”；
5. 于是 $N$ 中不存在 $\lambda^+\to\mathcal P(\lambda)$ 的单射，故 $(\lambda^+)^{\mathrm{HOD}^W}<(\lambda^+)^N$；
6. 由 HOD dichotomy theorem [25, Thm 3.39]，HOD hypothesis 在 $W$ 中失败；
7. 在首个 extendible 以上的 supercompact 处截断 $W$，得一个存在 extendible 且 HOD hypothesis 失败的 ZFC 集合模型 — 反驳 HOD conjecture。

**原文是否提到 Reinhardt/Berkeley/I0/choiceless**（S1 与 S3 双检）：Reinhardt 0 次、I0 0 次、Kunen 0 次；`Berkeley` 只在机构/研讨会名（L4、L15–16、L19–20）；`choiceless` 只在 “Usuba's choiceless set-theoretic geology”（L643）与文献标题里。N 内部满足 AD（L31–32, L53）与 $\mathrm{AD}_{\mathbb R}$（Cor 2.11）——**AC 只在 N 内部失败，V 里仍旧是 ZFC**。

### 2.3 Poveda：定理与证明骨架

| 编号 | 陈述 | 位置 |
|---|---|---|
| Main Theorem | “Suppose that there is a class of Woodin cardinals and a supercompact cardinal. Then Woodin's Tower Sealing principle holds. Consequently, the Ultimate-L conjecture is false.” | L12–14 |
| Thm 2.1 | $\delta$ supercompact，$\varphi$ 为 $\Pi_2$ 公式，$\mathbb P\in\{\mathbb P_{<\delta},\mathbb Q_{<\delta}\}$：对每个 generic $J\subseteq\mathbb P$ 与 $a\in M$，$M\vDash\Box_{\omega_1}\varphi(a)\Rightarrow V[J]\vDash\varphi(a)$；$\mathbb P=\mathbb P_{<\delta}$ 时可用 $\Box_\delta$ | L27–30 |
| Thm 3.4 (Tower Sealing) | $\delta$ supercompact + proper class Woodin，则 $\mathbf 1\Vdash_{\mathbb P} j(\check\Gamma_\infty)=\Gamma_\infty^{\dot J}$（$\Gamma_\infty$ = 全体 uB 实数集） | L592–594 |
| Thm 3.7 | 若 $J\subseteq \mathbb Q_{<\delta}$ 泛型，则 $\Gamma_\infty = L(\mathbb R,\Gamma_\infty)\cap\mathcal P(\mathbb R)$（**注意：不是** $U_L = L(\mathbb R,\Gamma_\infty)$；S2 已纠正） | L644–646 |
| Cor 3.8 | 若 $V=\text{Ultimate-}L$，则**不存在 supercompact 基数** | L659–664 |
| Cor 3.9 | **Woodin 的 Ultimate-L 猜想失败** | L674–680 |

**证明骨架**：反设某 $\Pi_2$ 公式 $\varphi(a)$ 不成立 → 取 $p\in J$ 与 name（用 $\mathbb P$-name）→ 用 losing theorem for generic ultrapower 得 $\{x:\Box_\delta\varphi(f(x))\}\in J$ → 取 $\Sigma_2$-正确层 $V_\lambda$ → 选 $\mathcal X\prec V_\Theta$（含全部参数），设 $\mathcal X$ 的 Mostowski collapse → 用 forcing $\mathbf X^*$（$\omega_1$-directed-closed 或 $\delta$-directed-closed）加一个 self-generic 结构 $\mathcal X^*$ → 由 $\mathcal X^*$ 诱导 $\mathcal X$-generic $G$ → 关键等式 **(Υ)**：$\bar{\mathcal X}[G]_{\bar\lambda^{++}}=V[H]_{\bar\lambda^{++}}$ —— 由覆盖引理（Lemma 2.12）与泛型超幂分析（Lemma 2.17）得到 → 矛盾。

### 2.4 已指出的疑点 / 公开讨论

- **检索结果（S1/S2）**：截至 2026-12-28，**未找到任何 MathOverflow / 博客 / 论坛的技术性讨论、勘误或 error report**；只找到自动摘要/新闻，以及第三方 AI 生成的 Lean 形式化仓库（未人审，非验证）。搜索摘要里提到 Poveda 预印本被列在 arXiv（21 Dec 2026）；Goldberg 文未检索到 arXiv 条目。【二手】
- **内部风险（【推断】，非外部指控）**：
  - Goldberg：Thm 3.10 原文“somewhat vaguely”且无证明；Thm 3.11 中有一步跳（“$\lambda^+$ 可测 ⇒ 无单射”；“截断 W 得集合模型”；“$\mathrm{HOD}^W\subseteq N$”）；整链**单点依赖** Poveda 预印本；AI 参与度显著（作者自述）。
  - Poveda：Cor 3.8 依赖 Woodin 未证 Remark（[Woo19, Remark 4.4]）；Cor 3.9 额外需要 ZFC+extendible 的相容性；Thm 2.1 的 $\Box_\delta/\Box_{\omega_1}$ 分案、$j(\delta)=\delta$、Thm 3.7 的 $H$ 存在性、$\Theta$ 高度与 $\Sigma_1/\Sigma_2$ 收尾都需专家核对。

---

## 3　对 ZF(j) / Reinhardt 基数的直接影响

1. **没有直接逻辑含义**：两篇都不证明 ZF(j) 不一致或一致，也不给出 `j:V→V` 模型；Thm 3.11 是**元数学陈述**（ZFC + 真类 extendible 不能证明 HOD 假设；存在 ZFC 模型使其失败），造的是 ZFC 模型 $W$，不是 ZF(j) 模型。
2. **Woodin HOD 框架下被“砍掉”的路线**：Woodin 的 ZF 定理「HOD 猜想 + 真类 extendible ⇒ ¬∃j:V→V」（项目记录于 `work/05_literature.md:250`）的前件是 HOD 猜想 —— 现在它在 ZFC 中被 Thm 3.11 否证。该路线从「尚待证明的大问题」变为「前三件已被否证，路线关闭」。
3. **但要注意层次**：Thm 3.11 否证的是 **HOD 猜想**，不是 HOD 二分法本身（二分法仍是 ZFC 定理）；被否的是「HOD 假设是 ZFC+extendible 的定理」。
4. **ZF(j) 里不能「假装用 ZFC 的 HOD 二分法」**：`HOD ⊨ ZFC` 只让 HOD 对自身宇宙用 ZFC 定理，不是 V 与 HOD 的关系；而且 ZF(j) 不证明「真类多个 extendible」（项目只记录了真类多个正则/可测基数与 almost extendible 结构）。事实纠正：**ZF(j) 证明 ¬AC（Kunen 1971）**（不是「不证 ¬AC」）。
5. **$j:HOD\to HOD$ 的期待要改**：Woodin Cor 25 与 Goldberg 2021「强紧致 + HOD 假设 ⇒ 无 HOD→HOD」所依赖的 HOD 假设，在 ZFC+extendible 下不再保证；但 **ZF(j) 里 `j|HOD` 的初等性与 K1–K3/N4 阻塞定理不变**（N1–N4 是纯 ZF(j) 结果，不用外部选择）。
6. **Rank Berkeley 结论不变**：N 中的 AD、ω₁ supercompact、ω-club 滤子可测（Prop 3.12/Cor 2.9）都在 ZF+AD 内模型里，不能搬进 V，也不能替换 rank Berkeley 论证。

---

## 4　技术可借鉴性（S4 结论，逐项）

| 对象 | 裁决 | 挂在哪一步 |
|---|---|---|
| `<_GH` 定义 | 需改造（δ-版 / $F_j$ 版可写） | $P_{\omega_1}(X)$ 的 club 滤子需 $\mathrm{AC}_\omega/\mathrm{DC}_\omega$；项目无该层 |
| `‖f‖_κ` | **不可搬** | 强良基 + 秩存在（DC 缺口）；ZFC 基数读法 |
| κ-canonical function/set | **不可搬** | canonical function theorem（supercompact / 塔 / 泛型） |
| Thm 2.3(1) generic 无关性 | **不可搬** | $P_\lambda$ 力迫、stationary reflection、generic 存在、Łoś |
| 换成 $Q_i$ 尾迭代 / $j\restriction V_\delta$ | 不是类似物（已有第 14 轮结论） | $Q_i$ 是 $j$ 的确定像，无 generic 维度 |
| $X\langle\sigma\rangle$ / $H_{\mathrm{Pov}}$ 模拟 | **不可搬** | 良序 $\prec$、测度 $U$、forcing/generic、$\mathrm{AC}_\omega$ |
| Tower Sealing / $X^*$ / (Υ) | **不可搬** | 全局良序 ◁（AC）、$2^\delta$-supercompact、forcing theorem、$\Sigma_2$ 反射、基数算术 |
| small family 试金石 | **不可搬** | 轴不同（值 vs 成员）；ZFC 前提 |
| $[\eta,\eta^+)$ 编码层 | **不可搬**（仅结构类比） | N/cover/基数算术非 ZF(j) |
| 像滤子 | **需改造**（可试种子式 $G_j=\{A\subseteq\delta:\exists D\text{ club},\ j''D\subseteq^* A\}$） | 类型层不同（$A\subseteq\delta$ vs $A\subseteq P_{\omega_1}(X)$） |
| CofinalTables | **不可搬** | 项目 $W$ 来自 SuccessorMeasure，不是 $G/P$ |
| 可数交/共同记录 | **不可搬** | 层不同（$\omega_1$-完备 vs $\delta$-交；$\mathrm{AC}_\omega$） |
| T2 玩具模型 | **不可搬** | 无接口 |
| (H) 的替代来源 | **不提供** | 两文无 $V_\alpha\to V_\alpha$ 自嵌入；项目已补（`SuccessorMeasure.md` §2） |

**净结论**：两篇新论文对 ZF(j) 的**正面工具 = 0 条定理**；可保留的只是“定义语法与问题意识”（canonical、sealing、generic-invariance、Usuba 的 `‖Y‖` 词汇）。项目现有主线仍需按第三十七轮总结 §4 自建。

---

## 5　战略建议

### 5.1 「押注 HOD 猜想 / HOD amenability」的分支清单（S5，共 33 条，18 条建议降级）

- **应降级 18 条**：H1–H9（把“HOD 猜想 / HOD 反射”当实质前件）与 A1–A6、A8–A10（把“j|HOD 可和/可定义”“HOD 资料可搬到 V”当实质前件）。
- **中性/合法 12 条**：只用 HOD ⊨ ZFC、HOD 内规范良序、ω-Jónsson 等。
- **文献更新 1 条**：Ultimate-L 相关条目（`work/05_literature.md:326–332, 368, 250` 等）。
- **主线（01_主线/）无任何证明依赖 HOD 猜想**（grep 0 次）；主线的 HOD 相关表述都属于“HOD amenability 缺口”（墙 c），不是 HOD 猜想。

### 5.2 三条主线的受影响情况

| 主线 | 状态 |
|---|---|
| (CW_α) / small family 试金石 | **不受影响**（纯 ZF(j)、不用“HOD 与 V 贴近”） |
| [η,η⁺) 编码层（29–37 轮） | **不受影响**，仍是当前最有生产力主线 |
| HOD amenability 墙 | **受损**（受影响的仅是“可跨过”的期待，非已证定理） |

### 5.3 「精确障碍定理」候选（S5，按优先级 A > B > C）

- **A. HOD-不可和障碍**：把 K1–K4/N4 的阻塞定理化（须补 HOD-可数性一步）。
- **B. small 族不存在 + 逃逸坐标无界**：B1 现成，B2 待证。
- **C. $V_{h+1}$ 代码不可能覆盖 $H$**：把奇层缺口定理化，暂无证明雏形。

### 5.4 下一步定位（客观建议）

- **主线**：继续攻 **$[\eta,\eta^+)$ 编码层**（`ImageClubFilter` / `CofinalTables` / `StationaryEscape` 第 3–4 节）——唯一“不受影响 + 有近期进展”的主线。
- **并行低投入**：整理 A（必做）、试 B2。
- **新派生问题**（“HOD 猜想失败 + Reinhardt ⇒ ?”）只做 1 轮限额筛查。
- **HOD 押注路线全部封存**；不再把 Thm 3.11 或 Thm 3.4 当 ZF(j) 的工具引用。
- 若要引用这两篇，写清：「在 ZFC + 大基数假设下（作者声称，预印本，未同行评审）」。

---

## 6　本轮未修改 / 自检

- 未修改 STATUS.md、HANDOFF.md、PROJECT_MAP.md、01_主线/、02_覆盖与正规理想分支/、05_Lean形式化/ 等任何现有文件。
- 未读 `D:\CodexData\`；未新建 Lean 文件；未宣称 ZF(j) 被证伪或证相容。
- 两篇 PDF 已下载并抽取为文本，存于 `work/papers_202612/`（`CanonicalModel.pdf/.txt`、`Poveda_2612.36019.pdf/.txt`）。
- 五路子报告：`work/ds_S1_goldberg_canonical.md`、`ds_S2_poveda_ultimateL.md`、`ds_S3_impact_on_reinhardt.md`、`ds_S4_transferable_tools.md`、`ds_S5_strategy.md`。
- 公开讨论检索（web_search）为二手信息，已在 §2.4 如实标注“未找到技术性讨论/勘误”。
