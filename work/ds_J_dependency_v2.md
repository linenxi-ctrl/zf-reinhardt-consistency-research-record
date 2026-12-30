# 子任务 J：全库依赖图 v2 与文献边界对齐

日期：2026-12-27（第十四轮固定性勘误后）  
执行：ds-j-dependency（DeepSeek 侧翼子代理）  
唯一写入文件：`work/ds_J_dependency_v2.md`（未修改任何 canonical 文档）  
依据：`work/18_deepseek_side_tasks.md` §1 子任务 J、§0 铁律。

> **边界声明**：本报告不证明 $\mathsf{ZF}(j)$ 不一致，也不证明其一致。文中“已证”均指项目文本中的纸面推导（本报告只作阅读核对，不独立重证）；Lean 文件只验证抽象条件命题，不验证 $j,Q_i,h,\mathrm{HOD}$ 或超滤子。  
> **skill 检查**：开工前已查看可用 skill 目录；没有与“集合论依赖图 / 文献边界审计”匹配的 skill，本任务未调用任何 skill（`office` 等不适用）。  
> **PDF 说明**：`06_文献/McCallum-v2.pdf` 存在（398,775 B）；本机无 `pdftotext`，本会话未另行解析 PDF，文献判定沿用 `work/05_literature.md` §3.3 与 `README.md` §4 已记录的审计结论。

---

## 1　结论（已证 / 条件成立 / 已否 / 未决）

### 1.1　本报告的一句话

**固定性勘误已经移除了第十三轮的全部“高度固定性假缺口”；v2 依赖图重建后，剩余问题集中为四类：(2) 上游 I 清单的独立复核、(3) 主线共同见证 $(\mathrm{CW}_\alpha)$ 或 $\mathcal B_*$ 分离集合、(4) 第八/九轮独立分支，以及 (5) 两处已证假/已撤回的旧陈述。** 全库主类统计见 §3.7；没有新的数学定理被本报告证明。

### 1.2　按统一口径分条

**已证（纸面；本轮只作阅读核对）**

1. **第十四轮尾列固定性定理**（`01_主线/TestChain.md` L116–122；`work/01_Qi_audit.md` §3.2）：令 $F=j\restriction V_\Gamma$、$Q_i=j^i(F)$，其中 $j(\Gamma)=\Gamma$ 且 $\Gamma>h+\omega$。则对每个 $\alpha<\Gamma$，存在 $N$ 使所有 $i\ge N$ 都有 $Q_i(\alpha)=\alpha$；且正确恒等式为 $Q_i(j^i(x))=j^{i+1}(x)$。这把 v1 中全部标为 (c) 的直接 $Q_i$ 固定性步骤恢复。
2. **纯 ZF 的核心（不受固定性缺口影响、也避开 I 清单）**：`TestChain` §1–§6 与第14轮勘误的单图/两图核心；`Fibre` 定理 D（以文档明写的“$h$ 封闭”为局部假设）；`SeedGap` 判据 E 与相邻项等价（§1–§2、§4）；`SeedBlocks` 全篇；`LocalWindow` 定理 F；`Marginal` 引理 G、§4–§6；`Projection` §2–§3；以及 DeepSeek A 的引理 A1、D 的 D1/D2/D2′（外部结论见 §3.5）。`TraceAtoms` §1 的 $\delta$ 强极限部分也属纯 ZF，但其 $\lvert\mathcal P(\delta)\rvert^{\mathrm{HOD}}<\chi$ 半句用 $h$ 封闭（AC-1），整行归主类 2（兼 1）。
3. **固定性位相已恢复（不等于整体无条件已证）**：`TestChain` §5–§6、`AdaptiveCover` §3–§6、`FixedRanks` 引理 1/定理 I,J,K/§6、`LimitOrder` §3–§5、`RightMap` §2–§5 等中由第14轮尾列定理补上的“$Q_i$ 逐点最终固定每个 $\alpha<\Gamma$”这一步成立；但这些条目的整体主类多数仍是 2（条件于 I 清单）或兼 3，不能因为固定性恢复就写成“无条件已证”。

**条件成立（当前不能称无条件已证）**

4. **条件于子任务 I 的上游清单（主类 2）**：`AdaptiveCover` §2 的 $h$ 存在性；`FixedRanks`/`RightMap`/`OrbitCover` 的量词、保序、反射余量；`FixedTests` BH/BI、`UniversalTrace` BJ/BK、`SeparatorLimits` BL–BP 的 BO 上游链；以及 $\mathcal W_h$/$D\in\mathcal W_h$ 的接口。凡依赖这些项的下游定理，v2 主类记为 2（兼类另注）。I 未回之前，不把它们当作“无条件已恢复”。
5. **条件于主线接口（主类 3）**：从 `MatchedSuccessors` §5、`BoundedProfiles` §4/§6/§7 的“逐截段有见证 $\Rightarrow$ 共同见证”量词缺口 $(\mathrm{CW}_\alpha)$，以及从 BK/BF 候选对到 $\mathcal B_*$ 分离集合的构造。当前没有任何原文证明这两者之一。
6. **条件于第 8/9 轮独立分支（主类 4 或兼 4）**：第八轮无界情形与第九轮可分割情形（`TraceLimits` §4、`TraceIdeal` §6–§7、`IdealSplit`、`MovingCells`、`TraceAtoms`）。即使上游 (2) 与 I 全部通过，这两支仍未被排除。

**已否 / 已撤回**

7. **第十二轮 §6 末句的“严格退缩充分条件”对 BK 匹配候选的分离集合为假**：`ds_B` 定理 5.1 + 推论 5.2（`work/ds_B_rank_descent.md` L211–248）与 `ds_A` 命题 A5（`work/ds_A_sum_representation.md` L308–317）。等价地，对 BK 候选的任意分离集合 $A$ 与每个弱正规 $N$，都有 $\{\xi:m_A(\xi)<\xi\}\notin N$。原文 `SeparatorLimits.md` L140 仍把它写成“尚待证明的充分条件”，该措辞已过期（见附录 B 的 P8）。
8. **第十三轮“高度固定性缺口”及错误公式已撤回**：`Q_i(\alpha)=j^{i+1}(\alpha)$` 一般不成立；`Q_i=j^{i+1}\restriction V_\Gamma$` 的读法错误；`FixedHeightAudit.md` 与 `ReinhardtBridge.md` 顶部的撤回说明、`TestChain.md` L109–122、`README.md` 第十四轮节、`STATUS.md` L5–11、`HANDOFF.md` L11–19 均记录。v1 的 (a)–(e) 分类因此整体作废。

**未决（不可写成已证）**

9. **$\mathsf{ZF}(j)$ 不一致性**：仍未证明，也未证明一致。
10. **$(\mathrm{CW}_\alpha)$ 共同见证**：未证也未否；有精确充分条件（D3 的 $\Theta(S_\beta)\le\operatorname{cf}^V(h)$；D4 的有界决定），但项目没有它们的来源。
11. **$\mathcal B_*$ 分离集合（或 $L1$：BK 候选对之间是否存在 $\triangleleft_h$ 求和表示）**：未证也未否；$\triangleleft_h$ 只有良基、传递，没有全序性（No-Berkeley 引理 2）。
12. **第八轮无界情形、第九轮可分割情形**：未决（STATUS L24–30）。
13. **$I$ 清单上游项**（`AdaptiveCover §2`、`FixedRanks/RightMap/OrbitCover`、BO 上游链、$\mathcal W_h$ 接口）：我在本轮阅读中**没有发现新的具体反例**，但它们仍是“未独立核查”。子任务 I 若报实质漏洞，应升为红灯。

### 1.3　统计摘要（主表，不含外部工作稿）

主类（按“最要紧的当前缺失项”取一个主类；兼类列另记；定义见 §3.0）：

| 主类 | 含义 | 条目数 |
|---|---|---:|
| (1) | 固定性勘误后恢复、且暂未发现其他缺口 | 27 |
| (2) | 条件于上游未核查项（I 清单） | 118 |
| (3) | 阻塞在主线 $(\mathrm{CW}_\alpha)$ 或 $\mathcal B_*$ 分离 | 4 |
| (4) | 阻塞在第八/九轮独立分支 | 4 |
| (5) | 已被证明为假 / 已撤回 | 3 |
| 有效主类合计 | | 156 |
| 注/缺口行（主类 `—`，不计入） | | 3 |
| 表行合计 | | 159 |

> 统计由 `work/ds_J_dependency_v2.md` 主表的 `主类` 列直接读取（脚本复核，§3.7 给复算口径）。主表行数 159；类间可兼（兼类列），故逐篇有交叠，属预期。

---

## 2　精确命题与量词

### 2.1　固定性定理（第十四轮口径，已证）

设 $\Gamma$ 满足 $j(\Gamma)=\Gamma$ 且 $\Gamma>h+\omega$；$F=j\restriction V_\Gamma$，$Q_i=j^i(F)$。则对一切 $i<\omega$、$x\in V_\Gamma$，
$$
Q_i(j^i(x))=j^{i+1}(x),
$$
且
$$
\forall\alpha<\Gamma\;\exists N=N(\alpha)<\omega\;\forall i\ge N\quad Q_i(\alpha)=\alpha .
$$
注意：$N$ 依赖 $\alpha$，**不存在**对 $\alpha<\Gamma$ 统一的 $N$；该定理只是 $\mathsf{ZF}(j)$ 中的固定性结论，不是不一致性证明。原写法 $Q_i(\alpha)=j^{i+1}(\alpha)$ 对一般 $\alpha$ 不成立（只有 $\alpha=j^i(x)$ 型像点才有该等式）。

### 2.2　当前主线阻塞项 $(\mathrm{CW}_\alpha)$（未决）

取自 `work/17_gpt_independent_cw_alpha.md` §1–§2（并见 `ds_D` §6.3、`MatchedSuccessors` §5 L76–88）：

- 固定一个 BC/BK 好步骤，实际极限 $\alpha=A(v)$，候选右秩 $z=L_s(y)[\xi]$（$\xi<\alpha$），以及实际父项 $D$、候选下一超滤子 $W'$、原两图 $d,e$（均固定）。
- 令 $S$ 为满足下列全部条件的完整见证 $\mathfrak w'$ 的 $V_h$-轮廓之集：$A(v_{\mathfrak w'})=\alpha$、$E'_n=D$、$E'_{n+1}=W'$、$w'_n=z$；轮廓取 $d'\restriction V_h=e'\restriction V_h$。
- **已知（`BoundedProfiles` §4 L69–79）**：$\forall\xi<h\;\exists s\in S\;(s\restriction V_\xi=s_0\restriction V_\xi)$，其中 $s_0=d\restriction V_h$。
- **目标 $(\mathrm{CW}_\alpha)$**：$s_0\in S$，即
$$
\exists\mathfrak w'\;\bigl[\text{上述固定条件全部成立，且 }d'\restriction V_h=d\restriction V_h,\ e'\restriction V_h=e\restriction V_h\bigr].
$$
- 量词差别：已知是 $\forall\xi<h\,\exists\mathfrak w'_\xi$；目标是 $\exists\mathfrak w'\,\forall\xi<h$。**不能交换**。若 $d\restriction V_h\in S$ 成立，则 `BoundedProfiles` §4 会得到 $\forall\nu<\alpha\,\exists\mathfrak w'\,\forall\xi<h$ 的保留整张限制的延伸（L71–79），进而接到 $\mathcal B_*$ 分离路线。
- 已证的两条充分条件（`ds_D` 引理 D1/定理 D3/命题 D4，见 §3.5）：
$$
\Theta(S_\beta)\le\operatorname{cf}^V(h)\ \Longrightarrow\ (\mathrm{CW}_\alpha),
\qquad
\bigl[\exists\xi_0<h:\ s\mapsto s\restriction V_{\xi_0}\text{ 在 }S_\beta\text{ 上单射}\bigr]\ \Longrightarrow\ (\mathrm{CW}_\alpha).
$$
项目现有 $\Theta$ 界只覆盖固定秩超滤子族及其有限/可数幂集（`FixedRanks` §6：$\Theta(X_\alpha)<\delta$；`AtomOracle` AT：$\Theta(Z_k)\le c+1<\delta$），**不覆盖**见证轮廓族 $S_\beta$。

### 2.3　$\mathcal B_*$ 与分离判据（已证，模 BO/BP/BK）

- 定义（`SeparatorLimits` §4 L84–89）：$m_A(\xi)=\min\{\operatorname{rank}(t):t\in V_h,\ A\cap\xi\in\mathrm{OD}(t)\}$。有 $m_A(\xi)\le\xi$ 且 $m_A$ 单调不减（`ds_B` 引理 2.1）。
- **BO**（`SeparatorLimits` 定理 BO，L91–112）：$A\in\mathcal B_*\iff\sup_{\xi<h}m_A(\xi)<h$。
- **BP**（`SeparatorLimits` 推论 BP，L118–126；`ds_C` 复核）：对任意已经给定的、含全部尾段的弱正规 $N\in\mathcal W_h$，
$$
A\notin\mathcal B_*\iff \{\xi<h:m_A(\xi)=\xi\}\in N\iff \{\xi<h:m_A(\xi)<\xi\}\notin N .
$$
前提：$D\in\mathcal W_h$（$h^h/D$ 良序）以保证该 $N$ 存在（原 §5 L116 的当前文本已补写 $D\in\mathcal W_h$ 与 No-Berkeley 定义；“退缩/无界”的严格公式仍建议补全，见附录 B P3）。
- **`ds_B` 定理 5.1**（L211）：对任意 $A\subseteq h$ 与任意弱正规 $N$，
$$
A\in\mathcal B_*\iff \{\xi<h:m_A(\xi)<\xi\}\in N\iff \{\xi<h:m_A(\xi)=\xi\}\notin N .
$$
- **`ds_B` 推论 5.2**（L230）：BK 匹配对 $P\ne Q$、$P\cap\mathcal B_*=Q\cap\mathcal B_*$，任取 $A\in P\triangle Q$，则 $A\notin\mathcal B_*$，且对每个弱正规 $N$：$\{m_A=\xi\}\in N$、$\{m_A<\xi\}\notin N$。
- **因此当前主线的第二目标可精确写为**：
$$
\exists\text{ BK/BF 候选对 }(P,Q)\ \exists A\subseteq h\ \bigl[A\in P\triangle Q\ \land\ A\in\mathcal B_*\bigr].
$$
由 $P\cap\mathcal B_*=Q\cap\mathcal B_*$，这个条件一旦成立立即矛盾；它恰好是“直接构造 $\mathcal B_*$ 分离集”的命题，不是任何更弱的中间命题。

### 2.4　$L1$（求和表示存在性，未决）

$$
\exists w\ \exists (P,Q)\ \bigl[P,Q\text{ 是一个 BK/BF 候选对，且 }w\text{ 见证 }P\triangleleft_h Q\text{ 或 }Q\triangleleft_h P\bigr].
$$
No-Berkeley §3 只给 $\triangleleft_h$ 良基、传递、$\rho_h$ 为秩；**没有线性性**。即使 $L1$ 成立，仍须证明 $A_w\in\mathcal B_*$，否则只得到 $\mathcal B_*$ 之外的分离集合（`ds_A` A1/A2/A4/A5；`SeparatorLimits` §6）。

### 2.5　第八/九轮分支的精确剩余命题（未决；节录）

- 第八轮（`TraceLimits` §4 L77–88）：至少一种情形成立：
  1. $\operatorname{cf}^V\chi=\operatorname{cf}^V\mu=\omega$，且存在正子族，每条成员的实际命中下标最终超过 $\chi$ 内任意给定界；
  2. $\mu=\operatorname{cf}^{\mathrm{HOD}}\chi>h$，存在正子族 $\mathcal D\subseteq\mathcal B^*$ 使每个成员 $A<\mu$；并且对任意序数可定义正子族 $\mathcal E\subseteq\mathcal D$，$S_{\mathcal E}=\{A(\vec v):\vec v\in\mathcal E\}$ 在 HOD 中是 $\mu$ 上的平稳集，且其每点在 $V$ 中共尾度为 $\omega$。
- 第九轮（`IdealSplit` §3、`TraceAtoms` §2）：若正集 $X$ 不能被分成 $\delta$ 个互不相交的正子集，则 $\chi$ 在 HOD 中为正则极限基数，$X$ 集中在
$$
R=\{\alpha\in(h,\chi):\operatorname{cf}^{\mathrm{HOD}}\alpha=\alpha,\ \operatorname{cf}^V\alpha=\omega\};
$$
并且 $\mathcal P(X)/(\mathcal J\restriction X)$ 的大小严格小于 $\delta$（定理 AN），存在 $\nu<\delta$ 个原子和 HOD 正规测度 $U_i$；有限树的每个节点有真实见证（AO/AY），但**没有**一条指定无穷枝上的共同见证（`TraceAtoms` L60）。
- 若可分割，则 `MovingCells` 给出必须移动的正集、定理 AK/AL/AM/AQ 的量化约束；两者均未闭合。

---

## 3　逐条依赖清单（含是否用选择）

### 3.0　分类规则与读表方法

**分类是“现行证明状态 / 当前最要紧缺失项”的组合**，允许交叠；每行给 `主类` 与 `兼类`（— 表示无）。主类按下列优先级取第一个命中者（这是本报告的操作定义，便于机器统计）：

| 代码 | 判定（本报告操作定义） |
|---|---|
| **(5)** | 该陈述本身已被证明为假，或已被原文/项目明确撤回（历史错误公式、已证假的充分条件等）。 |
| **(3)** | 该陈述（或其在文中的接口用途）**额外需要**主线当今阻塞项：$(\mathrm{CW}_\alpha)$ 型的逐截段→共同见证，或 $\mathcal B_*$ 分离集合（含“整张低限制有统一代码”型充分条件）。 |
| **(4)** | 该陈述的适用/闭合还需要第八轮无界情形或第九轮可分割情形被排除；或它本身就是这两支的“剩余情形”登记。 |
| **(2)** | 证明闭包中含子任务 I 正在复核的上游项：`AdaptiveCover §2` 的 $h$；`FixedRanks`/`RightMap`/`OrbitCover`；`FixedTests` BH/BI、`UniversalTrace` BJ/BK、`SeparatorLimits` BL–BP 及 BO 上游链；$\mathcal W_h$/$D\in\mathcal W_h$ 接口（work/13）。 |
| **(1)** | 固定性勘误后已恢复，且不在上述 I 清单、也无 (3)/(4)/(5) 记录。 |

说明：

- **“用选择？”列**：全表一律为“否”。项目只在 $\mathsf{ZF}(j)$ 中工作（允许含 $j$ 的分离/替代）；出现的“HOD 中规范良序/规范选取”是 ZF 可证的 HOD 内部良序，不是外部 AC；出现的“取一个代表/取最小元”是单个非空集合的存在实例化或序数良序最小元。DeepSeek C/E 复核亦一致（`ds_C` §3、`ds_E`；`ds_B` §8）。唯一需要留意的是 $\mathcal W_h$ 的**定义**要求 $h^h/D$ 良序——这是假设/定义条件，不是 AC。
- **“上游依赖”与局部假设的界线**：一行只有在证明中**引用**了 I 清单节点（或其下游）的结果时才把该节点记入“上游依赖”并影响主类 2 的判定；文档在开头明写的局部假设（例如 `Fibre.md` L5“$h>\omega$ 封闭”、`SeedGap.md` L9 的 $d,e,h,k,L$ 上下文、`LocalWindow.md` 的封闭 $s$）不计为上游，这类条件性 ZF 引理仍归主类 1。若把 mainline 的实际 $h$ 代入这些引理，则它们当然也受 AC-1 保护；表内 `兼类`/理由列尽量注出。按此口径，`TraceAtoms §1` 的 $\lvert\mathcal P(\delta)\rvert^{\mathrm{HOD}}<\chi$ 半句引用 $h$ 封闭 → 主类 2；`SeedGap §3` 末句引用定理 A → 主类 2。
- **“上游依赖”列**用本文件 ID；`NB` 表示 `large-cardinal-research/berkeley/No-Berkeley.md` §3（比较秩/$\triangleleft_h$/引理 2/3）及其上游 ZF(j) 背景；未逐条重复写 ZF(j)。
- 主表只收 `01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/` 的 31 篇 canonical 文档；第 14 轮后的 work/ 裁决另列 §3.5。

### 3.1　`01_主线/`（8 篇）

| ID | 位置 | 结果（简写） | 上游依赖 | 主类 | 兼类 | 用选择？ | 分类理由 / 证据（行号） |
|---|---|---|---|---|---|---|---:|---|
| TC-1 | TestChain §1 (L18–24) | 二分定理：$T_0=\varnothing$ 或 (1) 每 $T_m\ne\varnothing$ 且 $T_{m+1}=\{t\in T_0:P_m(t)\}$；(2) $c_m$ 严增、达到者恰失败于第 $m$ 项；(3) 任意有限多个可数完备超滤子可同图满足 | NB | 1 | — | 否 | 不涉 $h$/$Q_i$；单图 $V_\kappa$ 与比较秩。L18–24。 |
| TC-2 | TestChain §2 (L30–41) | 尾列 $s_i=t^i\cdot t$：初等、$\operatorname{crit}(s_i)=t^i(\operatorname{crit}t)$；$\kappa=\bigcup_N\bigcap_{i\ge N}F_{s_i}$；每个可数完备超滤子含尾交 | TC-1,NB | 1 | — | 否 | 只用 $t$ 在定义域内的取像；不涉 $h$。L30–41。 |
| TC-3 | TestChain §3 (L45–57) | 只查最后一项：$r=j(t)$，$P_i(t)\leftrightarrow r(\beta_i)=\beta_i$，$P_{n+1}\Rightarrow P_n$ | TC-1,TC-2,NB | 1 | — | 否 | 单图 $r=j(t)$，不涉 $h$/$Q_i$。L45–57。 |
| TC-4 | TestChain §4 (L61–63) | $c_m$ 严格递增；达到 $c_m$ 的图必失败于第 $m$ 项；全通过者最小化矛盾 | TC-1–3 | 1 | — | 否 | L61–63。 |
| TC-5 | TestChain §5 (L65–97) | 两图版本：任意预界之上有封闭 $h>\delta$ 与 $d,e$；每个有限初段 $Z_m\ne\varnothing$，每候选恰通过一个有限初段 | TC-2,TC-4,NB | 1 | — | 否 | **L91 的直接 $Q_i$ 固定 $h$ 句已由第14轮勘误（L116–122）恢复**；其余为 ZF(j)。 |
| TC-6 | TestChain §6 (L99–107) | 短集逃逸：$B$ 由有限序数＋一个 $V_\delta$ 参数唯一定义、$\operatorname{otp}(B)<\delta$ ⇒ $\exists N\forall n\ge N\,u_n\notin B$ | TC-5,TC-2 | 1 | — | 否 | L105 直接 $Q_i$；第14轮恢复。L107 的“仅可数/可由 $e$ 定义不够”是范围限定。 |
| TC-7 | TestChain 第14轮勘误 (L116–122) | $Q_i=j^i(F)$、$j(\Gamma)=\Gamma$、$\Gamma>h+\omega$ ⇒ $\forall\alpha<\Gamma\exists N\forall i\ge N\,Q_i(\alpha)=\alpha$；$Q_i(j^i(x))=j^{i+1}(x)$ | ZF(j),NB | 1 | — | 否 | 最小反例论证；`work/01_Qi_audit.md` §3.2；STATUS L9–11、HANDOFF L13–19。 |
| TC-8 | TestChain 历史注记 (L109–114) | 旧断言“$Q_i(\alpha)=j^{i+1}(\alpha)$”“$Q_i(h)=h$ 需另证、只固定 $\delta$ 以下” | — | 5 | — | — | 已撤回（L116 宣告；HANDOFF L13–19；README 第十四轮节）。 |
| AC-1 | AdaptiveCover §2 (L28–38) | 最小无界高度 $h>\delta$ 存在且封闭；$\Theta(V_\xi)<h$（$\xi<h$）；$d,e$ 在 $V_h$ 上共同限制 $s$，$h<k=d(h)<L=e(h)$，$k,L$ 封闭 | NB,ZF(j) | 2 | — | 否 | **I.1 的直接审计对象**；`work/02_repair_direction1.md` 认为无缺口但非独立复核；L30 含“显然 $h>\delta$”（见附录 B P5）。 |
| AC-2 | AdaptiveCover §3 (L42–65) | 可移动性引理 (2)：任意 $n$、有限 $B\subset h$、$\gamma<\delta$ 存在 $p:V_{R+\omega}\to V_{R+\omega}$ 初等，$\gamma<\operatorname{crit}(p)<\delta$，固定 $\delta,h,R,a,B$，固定 $E_i$（$i<n$），移动 $u_n$ | TC-5,AC-1 | 2 | 1 | 否 | L59 的 $Q_i$ 句经第14轮恢复（L110–112）；上游 AC-1 待 I；L65 明确不选见证。 |
| AC-3 | AdaptiveCover §4(1) (L78) | $l_*E_{n+1}=E_n$，$u_n<u_{n+1}$；$p$ 实际移动每个 $u_m$（$m\ge n$） | AC-2 | 2 | 1 | 否 | L78。 |
| AC-4 | AdaptiveCover §4(2)(3) (L79–80) | 有限初段可实现；整列不能由序数＋一个 $V_\delta$ 参数定义 | AC-3,TC-5,TC-6 | 2 | 1 | 否 | L79–80。 |
| AC-5 | AdaptiveCover §5 定理 A (L84–92) | $\forall G\ \exists\vec E\in\mathcal C\ \forall n\ u_n\notin\{G(\vec E\restriction n,x):x\in V_h\}$ | AC-3,AC-4 | 2 | 1 | 否 | 只用 AC-2 移动性；L22 的量词顺序说明。 |
| AC-6 | AdaptiveCover §6 (L94–104) | 给定任意高 $\Omega$ 后，一条 $\vec E$ 同时排除预先指定的任意大有限批规则 | AC-5 | 2 | 1 | 否 | L102 不主张 $V$ 的统一真值谓词。 |
| AC-7 | AdaptiveCover 历史注记 (L106–108) | 旧断言“$Q_i$ 只固定 $\delta$ 以下、需另证 $h$ 固定” | — | 5 | — | — | 已撤回（L110–112）。 |
| F-1 | Fibre §1 定理 D (L18–41) | $[q]_D\mapsto W_q\mapsto\rho(W_q)$ 给 $o(D)\to\mathcal R(D)$ 双射并严格保序；$\operatorname{otp}\{\rho(W):W\in\mathcal R(D)\}=o(D)$ | NB | 1 | — | 否 | 纯 ZF/HOD 外部计数；不用 $Q_i$。L18–41。 |
| F-2 | Fibre §1 (1) (L34–39) | $\rho(W)<o(W)$（严格上界） | NB | 1 | — | 否 | L34–39。 |
| F-3 | Fibre §2 (L45–56) | 若 $D$ 含全部尾段，$\lambda=(h^+)^{\mathrm{HOD}}<o(D)$ | F-1,NB | 1 | — | 否 | 只用 HOD 内规范良序与序数递归（HOD$\models$ZFC 是 ZF 定理）；L50–56。 |
| F-4 | Fibre §3 (L62–67) | 同一 $e$ 可实现 §1 的全部 $W_q$；不能只按“同一张图产生”减少后继 | F-1 | 1 | — | 否 | L62–67。 |
| F-5 | Fibre §4 (L71–77) | 另有 $o(D)$ 个不同后继秩即使不允许反向恢复（需外层 $o(D)^h/D$ 良序） | F-1 | 1 | — | 否 | L71–77 注明附加假设；L79 说明二重超滤子未必来自同一 $e$。 |
| SG-1 | SeedGap §1 判据 E (L10–18) | $W$ 可反向恢复到 $D$ $\iff y\in J_b$（$y=\pi(b,e(q)(b))$ 型）；唯一保序双射 $\epsilon_b:o(D)\to J_b$ | NB,F-1 | 1 | — | 否 | L14–18。 |
| SG-2 | SeedGap §2 (L33–60) | 四项等价；$J_m=J_n\iff\forall i\in[n,m)\ d(u_i)\in J_n$；固定 $J_n$ 含全部后续 $d(u_i)$ | SG-1,F-1 | 1 | — | 否 | L43–60。 |
| SG-3 | SeedGap §3 (L62–81) | 对照实验：$\mu(b)=\min(k\setminus J_b)$ 严增；新族仍可套用定理 A/定理 B 的删除 | SG-1,SG-2,AC-2 | 2 | 1 | 否 | 构造部分纯 ZF（L62–80）；L81 的“定理 A 也适用”经 AC-2 传 AC-1，故主类 2、兼 1。 |
| SG-4 | SeedGap §4 (L85–95) | 固定 $d,e,b,u$ 时可造 $o(D)$ 个秩；互相可重编码但都不可恢复 | SG-2 | 1 | — | 否 | L85–95。 |
| FR-1 | FixedRanks §1 引理 1 (L11–30) | 若 $p:V_{R+\omega}\to V_{R+\omega}$ 初等、固定 $R$、$q\restriction V_R\in\mathcal P(A)$，则 $\operatorname{otp}C(A)<\operatorname{crit}(q)$；特别 $<\delta$ | AC-1,TC-5,NB | 2 | 1 | 否 | **I.2 明列 FixedRanks**；L22–30；L30 的 $Q_i$ 固定全部标记经第14轮恢复。 |
| FR-2 | FixedRanks §2 定理 I (L34–65) | $\mu_{n+1}<c_n\le\theta_n<\mu_{n+2}<\delta$；$c_n=\min(H\setminus C_n)$；$C_n$ 严格递增 | FR-1,AC-2,TC-5 | 2 | 1 | 否 | L47–63；L40 用尾交（已恢复）。 |
| FR-3 | FixedRanks §3 定理 J (L68–95) | $J(\alpha,\beta)$、$M(\eta)$、$T(\alpha,\beta)$ 的序型均 $<\delta$（允许换超滤子，无需恢复假设） | FR-1,MG-1,F-1 | 2 | 1 | 否 | L81–83。 |
| FR-4 | FixedRanks §4 定理 K (L97–125) | 序数可定义部分 $G(v,x)$ 的并可由序数可定义 $g(n,\alpha,i)$（$i<h$）枚举 | FR-1,AC-1,TC-5 | 2 | 1 | 否 | L115 用 $Q_s$ 固定参数（经第14轮恢复）；L109–117。 |
| FR-5 | FixedRanks §4 推论 (L119–125) | 三种预测做法等价（整前缀、$n,u_n$、$n,u_n$ 预测 $w_n$） | FR-4,FR-3 | 2 | 1 | 否 | L119–125。 |
| FR-6 | FixedRanks §5 (L127–135) | 两种覆盖检验等价；“未限制固定 $n,u_n$ 后 $w_n$ 的数目” | FR-4,MG-1 | 2 | — | 否 | L129–135。 |
| FR-7 | FixedRanks §6 (L138–156) | $\Theta(X_\alpha)<\delta$；对两投影固定联合超滤子族同样；统一 $Y$ 的界 $\operatorname{otp}Y<\Theta(X_\alpha)<\delta$ | FR-1,AC-1 | 2 | 1 | 否 | L146 的 $Q_i$ 句经第14轮恢复；L148 明确未给超滤子本身良序。 |
| LO-1 | LimitOrder §1 (L7–32) | 所有商同一良序 $\Omega=\operatorname{otp}(J)<k$；$X_n$ 递增；$E_{n+1}$ 可恢复 $\iff t_n\in X_n$ | SG-1,SG-2,F-1,AC-1 | 2 | 1 | 否 | 依赖 h/k/L 与 AC-1；不直接写 $Q_i$。L7–32。 |
| LO-2 | LimitOrder §2 定理 L (L42–57) | 无穷多不可恢复 $\iff$ $X_n$ 不最终稳定 $\iff$ $\Omega$ 不能由有限点生成 | LO-1 | 2 | 1 | 否 | L42–57。 |
| LO-3 | LimitOrder §3 定理 M (L61–79) | $N(u_{n+1})=\max\{N(u_n),N(w_n)\}$，$\sup_nN(u_n)=\omega$；对短集 $A$，$\{n\in I:w_n\in A\}$ 有限 | LO-2,AC-1,TC-5 | 2 | 1 | 否 | L61 定义 $N$ 用 $Q_i$（经第14轮恢复）；L79 用反射/固定性。L81 明确 $I$ 用外部 $j$。 |
| LO-4 | LimitOrder §4 (L85–102) | 可恢复步的截面等式与 $N(x_n)=N(w_n)$；最终恢复时 $\operatorname{otp}[\alpha,\sigma)\ge\delta$ | LO-3,FR-3 | 2 | 1,3 | 否 | L87–88 的 $Q_i$ 等价式（经第14轮恢复）；L102 尚待解决句为缺口登记。 |
| LO-5 | LimitOrder §5 推论 N (L105–131) | 沿 $I$ 的 $\lambda_n=\kappa_{s'_n}$ 共尾 $\delta$；对任意允许 $G$，$\{u_{n+1},w_n\}$（可恢复时还 $x_n$）避开 $G(v_n,V_{\lambda_n})$ | LO-3,LW-1,AC-1 | 2 | 1 | 否 | L121 用 $Q_{s'_n}$（经第14轮恢复）；L130 范围提醒。 |
| RM-1 | RightMap §1 (L9–29) | $R(s)=\max\{s,H(s)\}+\omega\cdot4$；$D_x=\{A:d(x)\in e(A)\}$，$\Phi(x)=\rho_h(D_x)\in I_h$；$a(d(x))=k$；$R(k)+\omega\cdot3<L$ | AC-1,F-1,NB | 2 | 1 | 否 | **I.2 明列 RightMap**；L9–29。 |
| RM-2 | RightMap §2 (L33–42) | $\mathcal P_B(A)$ 非空；$c_B(A)\le\theta_B(A)<\delta$ | FR-1,AC-1 | 2 | 1 | 否 | L42 用高处 $Q_i$ 固定枚举（经第14轮恢复）。 |
| RM-3 | RightMap §2 定理 O (L44–59) | $\theta_B(A)<c_B(\Phi[A])$ | RM-2,AC-1 | 2 | 1 | 否 | L49–59。 |
| RM-4 | RightMap §2 推论 (L61–65) | 不可能 $\Phi[A]\subseteq C_B(A)$；特别 $\Phi(x)\notin C_B(x)$；排除相应可定义输出 | RM-3 | 2 | — | 否 | L61–65。 |
| RM-5 | RightMap §3 定理 P (L69–88) | $y\in C_B(A)\Rightarrow\Phi(y)\in C_B(\Phi[A])$；$A=\{x\}$、$y<x$ 时 $\Phi(y)<\Phi(x)$ 且 $D_y\triangleleft D_x$ | RM-3,RM-2,MG-1 | 2 | 1 | 否 | L69–86；L88 明确未证 $\Phi$ 在整 $I_h$ 单调。 |
| RM-6 | RightMap §4 (L91–109) | 整列限制 $D_{u_i}\triangleleft D_{u_n}$、$w_i<w_n$、$w_i\in C(w_n)$、$\theta_B(u_n)<c_B(w_n)\le c_B(u_{n+1})$；整列避开每个短集 | RM-3,RM-5,MG-1,AC-1 | 2 | 1 | 否 | L105 用 $Q_i$ 固定 $u_0,h,\delta,A$ 逐点（经第14轮恢复）。 |
| RM-7 | RightMap §5 (L111–124) | $z_{i+1}=\Phi(z_i)$：$z_i<z_{i+1}$、$z_i\in C(z_{i+1})$；每条轨道最终避开短集，进入尾段步数对起点一致 | RM-5,RM-3,AC-1,TC-5 | 2 | 1 | 否 | L120 用同一张 $Q_i$（经第14轮恢复）；L124 未给统一枚举公式。 |
| OC-1 | OrbitCover §1–§2 (L9–17, L19–42) | 联合族 $\mathcal A$ 序数可定义；$\{u_n\}\equiv\{r_0,\dots,r_n\}$、$\{w_n\}\equiv\{r_1,\dots,r_{n+1}\}$；$r_{n+1}\notin C_B(A_n)$ | RM-5,MG-1,AC-1 | 2 | 1 | 否 | **I.2 明列 OrbitCover**；L9–42。 |
| OC-2 | OrbitCover §2 定理 R (L44–59) | 四种读写状态（$n,u_n$、$n,u_n\to w_n$、轨道前缀、$n,u_0,w_{n-1}$）可双向转换且保命中 | OC-1,FR-4,FR-3 | 2 | 1 | 否 | L44–59。 |
| OC-3 | OrbitCover §3 定理 S (L68–74) | 存在固定起点 $x\in I_h$，使每个序数可定义轨道规则都有一条真实轨道躲避 | OC-2,AC-5,MG-3,BR-1 | 2 | 1 | 否 | 首位代码是序数最小，不需 AC；L68–74。 |
| OC-4 | OrbitCover §4 推论 (L77–89) | 存在正子族，使每前缀每低标记类的下一项集序型至少 $(h^+)^{\mathrm{HOD}}$ | OC-3,BR-1,AC-5 | 2 | 1 | 否 | L77–89。 |
| OC-5 | OrbitCover §5 定理 T (L94–106) | 三种统一规则等价（值域、短集、短区间）；每步命中与每序列至少一次可转换 | OC-2,MG-5 | 2 | — | 否 | L96–104；L106 上界提醒。 |
| OC-6 | OrbitCover §6 (L110–124) | 判据：$Y_s$ 可覆盖 $\iff\exists(\tau,a)\ Y_s\subseteq K_{\tau,a}(s)$；量词不能从固定 $s$ 换到统一 | OC-5,RM-3,FR-1 | 2 | 3 | 否 | L120–122；L124 是明确的量词缺口（与 (CW_α) 同型）。 |

> 小计：`01_主线` 共 49 行（TC 8、AC 7、F 5、SG 4、FR 7、LO 5、RM 7、OC 6；其中 TC-8、AC-7 为历史/撤回行）。逐篇覆盖 8/8。

### 3.2　`03_辅助/`（8 篇）

| ID | 位置 | 结果（简写） | 上游依赖 | 主类 | 兼类 | 用选择？ | 分类理由 / 证据（行号） |
|---|---|---|---|---|---|---|---:|---|
| SB-1 | SeedBlocks §1 (L24–30) | 单图 $\kappa$ 的 $\mathscr U$、$K$、$\kappa$-完备超滤子与商良序事实；$\beta_n$ 共尾于 $K$ 的基础 | TC-1,NB | 1 | — | 否 | 单图 $\kappa$；不涉 $h$/$Q_i$。L5 声明“本篇不用于两图结论”。 |
| SB-2 | SeedBlocks §2 (L34–52) | $B_\eta$、初段性质、对角排除 $U_\eta\notin B_\eta$、$\operatorname{push}(D,\zeta)$ 读取公式 | SB-1 | 1 | — | 否 | L34–52。 |
| SB-3 | SeedBlocks §3 (L56–78) | $f(\eta)$ 严增、$[f]$ 的商关系、$\beta_n\to K$、$\operatorname{push}(D_n,\eta)=U_\eta$ 的反向读取 | SB-2,SB-1 | 1 | — | 否 | L56–78。 |
| SB-4 | SeedBlocks §4 (L82–87) | 精确不动条件：$r(f(\eta))=f(\eta)\iff r(U_\eta)=U_\eta\iff r(\eta)=\eta\land r(\beta_{n+1})=\beta_{n+1}$ | SB-3 | 1 | — | 否 | L82–85；L87 的“尚缺条件”是范围限定。 |
| SB-5 | SeedBlocks §5 (L91–101) | 不要求高图来自 $j(t)$ 的版本：$\operatorname{crit}(p)<\kappa$ 时不动点在 $K$ 有界；值域限制 | SB-4 | 1 | — | 否 | L91–101。 |
| BR-1 | Branching 定理 B (L5–13) | 非空序数可定义族 $\mathcal C_*$：对每个真实前缀 $v$，$S(v)$ 不可由 $v$＋序数参数部分满射；$\operatorname{otp}S(v)\ge(h^+)^{\mathrm{HOD}}$ | AC-5,AC-1 | 2 | 1 | 否 | 删除递归用 AC-5；L5–13。 |
| BR-2 | Branching §4 (L45–49) | 最小延伸序列 $b$ 的每个有限前缀可实现，但非任何真实秩列；真实秩列稠密 | BR-1,AC-4 | 2 | 1 | 否 | L45–49。 |
| BR-3 | Branching §5 (L53) | 下一步两充分条件（非空类有可覆盖后继；最小分支整体实现）均未证 | — | — | — | — | 缺口登记（见 §4）。 |
| PR-1 | Projection 定理 C (L21–27) | 可把分支族选得：对每个保留前缀 $v$ 及 $\xi\in I(v)$，$\rho_h(\operatorname{push}(E_i,\xi))\ne u_m$；特别可恢复的商位置不在 $I(v)$ | BR-1,AC-5 | 2 | 1 | 否 | L21–27。 |
| PR-2 | Projection §2 (L31–41) | 相邻项三条件等价（$g_*D=W$ ↔ 截面单射 ↔ 恢复函数）；恢复函数模 $D$ 唯一；恢复代价 $\alpha=\operatorname{pos}_D(g)$ 唯一 | NB | 1 | — | 否 | 纯超滤子/染色论证；L31–41；L48 范围提醒。 |
| PR-3 | Projection §3 (L52–56) | 可恢复时 $o(W)=o(D)$，$\alpha=\operatorname{pos}_W(\mathrm{id}_h)$ | PR-2 | 1 | — | 否 | L52–56。 |
| LW-1 | LocalWindow §1 定理 F (L20–39) | 实际右坐标位置 $I(v)\subseteq[A(v),B(v))\subset o(D)$；高起点时 $B(v)<\iota(D)$ | SG-1,SG-2,NB | 1 | — | 否 | 纯局部计算；L20–39。 |
| LW-2 | LocalWindow §2 (L43–59) | 候选位置 $P(v)$：$I(v)\subseteq P(v)\subseteq[A(v),B(v))$；不假设恢复也可得 $\{i:Y_i\ne\varnothing\}\in D$ | F-1,LW-1 | 1 | — | 否 | L43–59。 |
| LW-3 | LocalWindow §3 (L63–80) | $\lambda=(h^+)^{\mathrm{HOD}}<\operatorname{otp}P(v)\le B(v)<o(D)$ | F-1,LW-2 | 1 | — | 否 | L63–80。 |
| LW-4 | LocalWindow §4 (L84–86) | 未证 $I(v)$ 自身很大/非空；跨图等式仍需控制 | — | — | — | — | 缺口登记。 |
| MG-1 | Marginal §1 引理 G (L9–29) | $p(W)=W\iff p(D)=D\land p(P)=P$（$D=l_*W,P=r_*W$）；秩式 (G) | TC-1 | 1 | — | 否 | 对角论证；L9–29。 |
| MG-2 | Marginal §2 (L39–41) | 逐步覆盖加强：同一真实序列每步同时漏掉 $u_{n+1}$ 与 $w_n$ | AC-5,AC-2,RM-3 | 2 | 1 | 否 | L39–41。 |
| MG-3 | Marginal §3 定理 H (L45–62) | 删除后同一非空子族中，每前缀每类的右投影秩集、完整后继秩集序型 $\ge(h^+)^{\mathrm{HOD}}$；可恢复类落在 $[h,\rho_h(D))$ | AC-5,BR-1,MG-2,F-1 | 2 | 1 | 否 | L45–62。 |
| MG-4 | Marginal §4 (L66–74) | 若从 $m$ 起总可恢复：$\forall i\ge m\ P_i\triangleleft E_m$、$h\le w_i<u_m$ | SG-2,F-1 | 1 | — | 否 | 明确未同时 pick $q$（L74）。 |
| MG-5 | Marginal §5 (L83–101) | 父项本身够小：$\lambda<u_0\le u_n$；共同区间 $Z\triangleleft P_n\triangleleft E_m$ 仍很宽 | F-1,LW-1,AC-1 | 2 | 1 | 否 | L93 用沿 $e$ 搬运及提高 $R$（AC-1 的 $h$）。 |
| MG-6 | Marginal §6 (L105–111) | 共同区间仍有序型 $\ge\lambda+1$ 的不同秩；还需递归相容条件 | F-1,AC-1 | 2 | 1 | 否 | L105–111；L111 缺口说明。 |
| RG-1 | RegularGaps §1 引理 U (L30–42) | 运算表 $M(a)$；漏点上端点 $\gamma_M(y)$ 是极限且 $\operatorname{cf}^{\mathrm{HOD}}\gamma>h$ | RM-1,AC-1 | 2 | 1 | 否 | L30–42。 |
| RG-2 | RegularGaps §3 定理 V (L45–71) | 给定 $a,y$ 可统一算出有限串 $(\kappa_i,\xi_i)$；每 $\kappa_i$ 是 HOD 正则 $>h$；闭包回到 $M(a,y)$ | RG-1,RM-1 | 2 | 1 | 否 | L45–71；良基递归，无选择。 |
| RG-3 | RegularGaps §4 定理 W (L77–86) | 两种统一预测（输出序数 vs 有限串坐标）可双向转换且保命中 | RG-2,RM-1 | 2 | 1 | 否 | L77–86。 |
| RG-4 | RegularGaps §5 (L88–98) | 条件简化（$I$ 的 HOD 大小 $\le\lambda$ 时单坐标）；未证候选集 HOD 上界 | RG-1 | 2 | — | 否 | L88–98；L98 缺口。 |
| TCT-1 | TailCuts §1 (L7–16) | 运算表 $M_n=M(n,u_n)$；$M_{n+1}=M(u_n,w_n)$、$w_n\in M_{n+1}$；全程避开时 $M_n\subsetneq M_{n+1}$ | FR-3,RG-2 | 2 | 1 | 否 | L7–16。 |
| TCT-2 | TailCuts §2 定理 X (L20–51) | 上端点二分：(1) 无穷多跨块，$\gamma_n$ 严增共尾 $\sigma$、HOD 共尾度 $\ge\lambda$；(2) 最终恒定 $\gamma$，交错不等式 (1) | TCT-1,RG-1 | 2 | 1 | 否 | L20–51。 |
| TCT-3 | TailCuts §3–4 (L55–79) | 共尾度低于 $\lambda$ 的 $\sigma$ 只能落在 $\lambda$ 块的端点；余数可被统一提高；未证留在同一块 | TCT-2,RG-2 | 2 | 3 | 否 | L55–79；L81–82 缺口。 |
| TCT-4 | TailCuts §5 (L85–92) | 最终恢复时 $w_i<\lambda\lfloor u_m/\lambda\rfloor$；块号若有限则归入单块情形 | TCT-2,MG-4 | 2 | 3 | 否 | L85–92；L92 未覆盖跨块情形。 |
| CC-1 | ClubCover §1–2 定理 Y (L9–52) | 给定 HOD 闭无界 $K\subseteq\lambda$，存在统一预测器命中 $\mathcal B$ 中满足（无穷多 $s_n\in D$、$a_\infty<\lambda$、$a_\infty\notin K$）的每条序列至少一次 | RG-2,TCT-1,RM-1 | 2 | 3 | 否 | L32–52。 |
| CC-2 | ClubCover §3 (L54–69) | 三分：某序列 $\lvert Y_{s_n}\rvert^{\mathrm{HOD}}>\lambda$；或 $a_\infty=\lambda$（得 $\operatorname{cf}^V\lambda=\omega$）；或 $S$ 在 HOD 平稳 | CC-1 | 2 | 3,4 | 否 | L54–69。 |
| CC-3 | ClubCover §4 (L73–77) | 区间版本；对每个 $K$ 有不同漏网序列与“同时通过所有 $K$”不可交换 | CC-1 | 2 | 3 | 否 | L73–77。 |

> 小计：`03_辅助` 共 32 行（SB 5、BR 3、PR 3、LW 4、MG 6、RG 4、TCT 4、CC 3；其中 BR-3、LW-4 为注/缺口行，主类 `—`）。逐篇覆盖 8/8。

### 3.3　`02_覆盖与正规理想分支/`（15 篇）

| ID | 位置 | 结果（简写） | 上游依赖 | 主类 | 兼类 | 用选择？ | 分类理由 / 证据（行号） |
|---|---|---|---|---|---|---|---:|---|
| LWD-1 | LeastWidth §1 (L9–17) | 小族/正族定义；全族正性来自 AC-5 与 MG-3；小族对一致可定义并封闭 | AC-5,MG-3 | 2 | 1 | 否 | L15 明确未把单次命中升级为无穷次命中；L9–17（第 8 轮）。 |
| LWD-2 | LeastWidth §2 引理 1 (L23) | 最终可读标签：同一标签 $t$ 从某步起在每个 $L(s_n)$ 中出现 ⇒ 类并仍小 | LWD-1 | 2 | — | 否 | L23。 |
| LWD-3 | LeastWidth §2 引理 2 (L27) | 任意部分 $g(s)$ 的过去值可由统一 $h$-列表从 $n$ 步读出（用 $C(u_n)$） | RM-6 | 2 | — | 否 | L27。 |
| LWD-4 | LeastWidth §2 推论 (L29) | 可先固定有限长度真实前缀而保留正性 | LWD-2,LWD-3 | 2 | — | 否 | L29。 |
| LWD-5 | LeastWidth §3 (L33–47) | 最小 HOD 基数 $\chi$：$\lambda\le\chi\le\lvert H\rvert^{\mathrm{HOD}}$；$B_t$ 小 | LWD-1 | 2 | — | 否 | L33–47。 |
| LWD-6 | LeastWidth §4 定理 Z (L51–63) | 对统一 $h$-标签列表 $L(s)\subseteq\chi$，删去小族后 $\forall m\forall t\in L(s_m)\exists N\forall n\ge N(p_n\downarrow\Rightarrow p_n>t)$ | LWD-5,LWD-2 | 2 | — | 否 | L51–63。 |
| TL-1 | TraceLimits §1 (L20–30) | 若 $\mu=\operatorname{cf}^{\mathrm{HOD}}\chi\le h$，删去小族后 $\operatorname{cf}^V\chi=\operatorname{cf}^V\mu=\omega$ | LWD-6 | 2 | — | 否 | L20–30。 |
| TL-2 | TraceLimits §2 定理 AA (L45–57) | 存在正子族 $\mathcal B^*$：每条 $a_n$ 非减不最终恒定，$A=\sup_{p_n\downarrow}j_n$，$\operatorname{cf}^V A=\omega$ | TL-1,LWD-6 | 2 | — | 否 | L45–57。 |
| TL-3 | TraceLimits §3 定理 AB (L61–73) | $\mu>h$ 时给定 HOD 闭无界 $K$，$\{v\in\mathcal B^*:A<\mu,\ A\notin K\}$ 是小族 | TL-2,LWD-6 | 2 | — | 否 | L61–73。 |
| TL-4 | TraceLimits §4 (L77–88) | 8 轮两情形（见 §2.5）：$\mu\le h$ 或 $\mu>h$ 的两种正子族 | TL-2 | 2 | 4 | 否 | L77–88；L88 “第一种情形出现时不能仅靠 HOD 正则性排除”。 |
| TL-5 | TraceLimits §5 (L90–97) | 极限 $A$ 不由较早状态点名；未完成部分登记 | TL-4 | 4 | 2 | 否 | L90–97（第八轮剩余问题登记）。 |
| TI-1 | TraceIdeal §1 引理 AC (L9–17) | $\eta<\chi$ 的一致可定义小族列之并仍小 | LWD-1 | 2 | — | 否 | L9–17。 |
| TI-2 | TraceIdeal §2 (L21–34) | $\mu<\chi$ 奇异时删去小族后 $p_n$ 最终超过每个 $t<\chi$；正则时要么同上、要么有界情形 $\mathcal D$ | TI-1,TL-2 | 2 | 4 | 否 | L21–34。 |
| TI-3 | TraceIdeal §3 定理 AD (L38–48) | 若正族 $\mathcal E\subseteq\mathcal D$ 上有序数可定义 $r(v)<A(v)$，则某 $\xi<\chi$ 使 $\{v:r(v)=\xi\}$ 仍正 | TI-1,TI-2 | 2 | 4 | 否 | L38–48；L48 未做可数多值固定。 |
| TI-4 | TraceIdeal §4 (L52–63) | HOD 中 $\chi$ 上的真正规 $\chi$-完备理想 $\mathcal J$（含非平稳理想） | TI-1,TI-3,LWD-5 | 2 | 4 | 否 | L52–63。 |
| TI-5 | TraceIdeal §5 引理 AE (L69–73) | 短枚举集合只含有限多个真实命中二元组 $(s_n,p_n)$；由 $\beta<\delta$ 参数定义亦然 | RM-6,LWD-1,TC-5 | 2 | 1,4 | 否 | L71 直接 $Q_i$ 固定 $\beta$、反射高度与全部参数（第14轮恢复）；L69–73。 |
| TI-6 | TraceIdeal §7 定理 AF (L89–101) | 对 $\mathcal U$ 与一致定义小族列（$\chi$ 个）之并仍小；共尾序列应用 | TI-1,TI-4 | 2 | 4 | 否 | L89–101。 |
| TI-7 | TraceIdeal §6 (L77–82) | 精确剩余：$\operatorname{cf}^V\chi=\omega$ 或 $\chi$ 正则且带定理 AD 回退的极限与充分正规理想 | TI-4 | 4 | 2 | 否 | L77–82（剩余问题登记）。 |
| IS-1 | IdealSplit §1 定理 AG (L19–27) | 对任意序数可定义正子族，存在同一 $m$ 使 $T_m=\{\xi:\{v:b_m(v)=\xi\}\text{ 正}\}$ 在 $\chi$ 无界 | TI-1,TI-3,TI-4 | 2 | 4 | 否 | L19–27；L29 说明不分割 $\chi$ 正集。 |
| IS-2 | IdealSplit §2 定理 AH (L40–48) | 若 $X_{\rm sing}$ 正，则 HOD 中内有 $\chi$ 个互不相交的 $\mathcal J$ 正集；若 $\chi$ 为后继基数则每个正集可如此分割 | TI-1,TI-4 | 2 | 4 | 否 | L40–48（HOD 内一致选择共尾映射是规范定义）。 |
| IS-3 | IdealSplit §3–4 (L52–83) | 不可分割 ⇒ $\chi$ 正则极限、$X$ 集中 $R$；引理（回退有界）；定理 AI（固定 $m$ 使内层候选集无界）；路径树有无限分叉节点 | IS-2,TI-4 | 2 | 4 | 否 | L52–83；L73 “没有据此选出一整列同时相容的见证”。 |
| MC-1 | MovingCells §1 引理 AJ (L11–21) | 若 $\vec S$ 有 $\delta$ 个不交正集，$\mathcal P$ 非空（用 $Q_i$ 固定 $R,\vec S,K$ 等）；对 $p\in\mathcal P$、$\alpha\in S_c$，$p(\alpha)>\alpha$ | TC-5,AC-1,TI-4 | 2 | 1,4 | 否 | L13 直接 $Q_i$（第14轮恢复）；L21 “固定 $\vec S$ 不等于每个分量固定”。 |
| MC-2 | MovingCells §2 定理 AK (L31–37) | 对任意 $p\in\mathcal P$ 与 HOD 的 $g:\chi\to\chi$，$\{\xi:p(\xi)>g(\xi)\}$ 在 $\chi$ 无界 | MC-1,TI-3 | 2 | 4 | 否 | L31–37。 |
| MC-3 | MovingCells §3 定理 AL (L49–66) | 任意非空序数可定义 $\mathcal Q\subseteq\mathcal P$ 有 $\eta<\chi$ 使 $\sup_{p\in\mathcal Q}p(\eta)=\chi$；$\mathcal P_c$ 的最小见证满足 (3) | MC-2 | 2 | 4 | 否 | L49–66。 |
| MC-4 | MovingCells §4 定理 AM + 推论 (L70–85) | $\eta$ 属于任意给定 HOD 闭无界 $K$；这种 $\eta$ 集在 HOD 平稳；$\eta\notin S_c$ | MC-3 | 2 | 4 | 否 | L70–85；L83 未声称 $\mathcal J$ 正。 |
| MC-5 | MovingCells §5 定理 AP (L96–104) | 对任意 $g:\mathcal E\to\omega$（可读整序列），存在正子族 $\mathcal E'$ 使 $\forall v\in\mathcal E'\ N_p(v)>g(v)$；有限批图同时 | TI-3,TI-5 | 2 | 4 | 否 | L96–104。 |
| MC-6 | MovingCells §7 定理 AQ (L117–136) | 存在 HOD 子集 $Y\subseteq S_c$（差 $\mathcal J$ 零）使每 $\alpha\in Y$、每充分晚 $m$、每 $\alpha\le z<\chi$ 有两图 $p,q$ 分别早/晚越过；$N_q\le m<N_p$ | MC-3,MC-4,MC-5 | 2 | 4 | 否 | L117–136；L136 范围限定。 |
| TA-1 | TraceAtoms §1 (L9–11) | 对 $\nu<\delta$ 取 $\kappa_i>\nu$：$\delta$ 为 $V$ 中极限基数、HOD 中强极限（$2^{\lvert\nu\rvert}<\delta$）；$\lvert\mathcal P(\delta)\rvert^{\mathrm{HOD}}<\chi$ | TC-5,AC-1 | 2 | 1 | 否 | L9 用 $q=j^i(j\restriction V_\Gamma)$、$\operatorname{crit}q=\kappa_i$（第14轮恢复），此部分为纯 ZF；但 L11 的 $\lvert\mathcal P(\delta)\rvert^{\mathrm{HOD}}<\chi$ 用 $h$ 封闭（AC-1），故主类 2、兼 1。 |
| TA-2 | TraceAtoms §2 定理 AN (L17–32) | 若正集 $X$ 不含 $\delta$ 个不交正集，则 $\lvert\mathcal P(X)/(\mathcal J\restriction X)\rvert<\delta$；存在 $\nu<\delta$ 个原子与 HOD 正规测度 $U_i$；$\chi$ HOD-可测 | TI-4,TI-5,IS | 2 | 4 | 否 | L17–32。 |
| TA-3 | TraceAtoms §3 定理 AO (L40–47) | 对 $\chi$ 个一致定义正子族，$\{\alpha\in T:\forall\xi<\alpha\ \exists v\in\mathcal E_\xi\ A(v)=\alpha\}\in U$ | TA-2,TI-1 | 2 | 4 | 否 | L40–47。 |
| TA-4 | TraceAtoms §4 (L51–60) | 对每个有限串 $s$ 有正族 $\mathcal E_s$；$U$ 几乎处处 $\forall s\in\alpha^{<\omega}\exists v\in\mathcal E_s\ A(v)=\alpha$；无共同无穷枝 | TA-3,TI-4 | 2 | 3,4 | 否 | L51–60；L60 明确“没有证明同一无穷枝见证能合并”。 |
| TA-5 | TraceAtoms §5 (L64–65) | 上述二分仍未推出矛盾；不能把 HOD 正规测度当 $V$ 测度 | — | 4 | — | — | 缺口/范围登记。 |
| AO-1 | AtomOracle §1 引理 AR (L13–17) | 若 $t\mapsto B_t\in U$ 一致可定义，删去小族后每条序列对每个曾出现的 $t$ 有 $A(v)\in B_t$ | LWD-1,LWD-2 | 2 | 4 | 否 | L13–17。 |
| AO-2 | AtomOracle §2 定理 AS (L21–33) | 可读 $\alpha=A(v)$ 的 $G(s,\alpha,i)$ 可在删去小族后换成不读 $\alpha$ 的 $G^*(s,i)$（逐命中等价） | AO-1 | 2 | 4 | 否 | L21–33；L33 直接后果。 |
| AO-3 | AtomOracle §3 引理 AT (L41–51) | 对固定 $u$，存在同一 $c<\delta$ 使 $\forall k<\omega\ \Theta(Z_k)\le c+1<\delta$（$Z_0=X_u$，$Z_{k+1}=\mathcal P(Z_k)$）；有限积/可数序列集同 | FR-7,AC-1,TC-5 | 2 | 1,4 | 否 | L47 用固定 $h,u$ 的 $Q_i$ 及比较秩保护逐点固定（第14轮恢复）；L51 明确不能用于无穷多不同秩。 |
| AO-4 | AtomOracle §4 定理 AU (L55–71) | 对 $P_s(\alpha)=\{D\in X_u:\psi(s,\alpha,D)\}$ 存在唯一 $P_s^*$ 使 $B_s=\{\alpha:P_s(\alpha)=P_s^*\}\in U$；由 $s,u$ 统一定义 | AO-3 | 2 | 4 | 否 | L55–71。 |
| AO-5 | AtomOracle §5 (L75–79) | 允许额外读取 $D\in X_{u_n}$、$x\in V_h$ 或有限元组时，可用 K 的分层枚举＋AS 合并 | AO-2,AO-4 | 2 | 4 | 否 | L75–79；L79 局限。 |
| AB-1 | AtomBranches §1 引理 AV (L15–23) | 对 HOD 正则 $\theta>h$，若每 $D\in X_u$ 给短集 $Y_D$（$\operatorname{otp}Y_D<\theta$），则并的序型 $<\theta$ | AO-3,LWD-1 | 2 | 4 | 否 | L15–23。 |
| AB-2 | AtomBranches §2 定理 AW (L34–50) | 每条 $v$（$A(v)=\alpha$ 不可数正则）有无穷多 $n$ 使 $w_n\notin B(s_n,\alpha)$；此时每个见证的 $Y_D(s_n,\alpha)$ 序型 $\ge\alpha$ | AB-1,FR-3 | 2 | 4 | 否 | L34–50。 |
| AB-3 | AtomBranches §3 引理 AX (L64–77) | 每状态 $s$ 有 $K_s\in U$：$\alpha\in K_s$ 时对每 $D$、$\xi<\alpha$，$Y_D^*(s)[\xi]\in Y_D(s,\alpha)$ | AO-4,AB-1 | 2 | 4 | 否 | L64–77。 |
| AB-4 | AtomBranches §4 定理 AY (L82–111) | 删去小族后有无穷多步 $n$ 使每实现 $v$ 的见证父项 $D$ 满足 $w_n\in Y_D^*(s)$、$\operatorname{otp}Y_D^*(s)\ge\chi$、$\{Y_D^*(s)[\xi]:\xi<\alpha\}\subseteq Y_D(s,\alpha)$ | AB-2,AB-3,AO-1,TA-2 | 2 | 4 | 否 | L82–111；L115–119 边界。 |
| AB-5 | AtomBranches §5 (L115–119) | 未排除测度原子；未同时选取见证；$U$ 正规性不给外部共尾列一致选择 | — | 4 | — | — | 缺口/范围登记。 |
| BP1-1 | BoundedProfiles §1 (L9–23) | 固定 $s=(n,u)$，一致定义表 $P_z\subseteq X_u\times V_h$ 的不同截段代表数 $\le(2^h)^{\mathrm{HOD}}$（并 $(2^h)^{\mathrm{HOD}}<\chi$） | AO-3,AC-1,TC-5 | 2 | 1,4 | 否 | L11 直接 $Q_i$ 固定 $h,u,\xi$（第14轮恢复）；L11 明确不能假设逐点固定 $V_\xi$；L9–23。 |
| BP1-2 | BoundedProfiles §2–§3 (L27–50) | 表 $P_{s,y}(\alpha)$、共同表 $P^*_{s,y}$、$K_{s,y}\in U$；类 $L_s(y)$、$B_s$ 短表与 $K_s\in U$ | BP1-1,AO-1,AO-4 | 2 | 4 | 否 | L27–50。 |
| BP1-3 | BoundedProfiles §3 定理 AZ (L52–63) | 删去小族后无穷多 $n$ 有 $\operatorname{otp}L_s(y)\ge\chi$ 且 $\forall\xi<\alpha\ P_{s,L_s(y)[\xi]}(\alpha)=P_{s,y}(\alpha)$ | BP1-2,AB-2 | 2 | 4 | 否 | L52–63。 |
| BP1-4 | BoundedProfiles §4 (L67–81) | 截段延伸检验：已得 $\forall\nu<\alpha\forall\xi<h\exists\mathfrak w'$；**未得** $\forall\nu<\alpha\exists\mathfrak w'\forall\xi<h$ | BP1-3 | 3 | 2,4 | 否 | L69–79 的精确量词；L81 明确“不能交换”；这就是 $(\mathrm{CW}_\alpha)$ 型缺口。 |
| BP1-5 | BoundedProfiles §5 (L84–93) | 固定 $\alpha>\tau=(2^h)^{\mathrm{HOD}}$ 且 HOD 正则时无需测度与删族，即有无穷多步同表；$U$ 几乎处处也满足 | BP1-1,AB-2 | 2 | 4 | 否 | L84–93。 |
| BP1-6 | BoundedProfiles §6 (L97–103) | 条件：若每张低限制可由统一 $G(s,E_n,t)$ 用 $t\in V_h$ 编码，则第 4 节可保留整张限制；若某低参数检验唯一决定右秩则第 4 节位置不能通过 | BP1-3 | 3 | 2,4 | 否 | L97–103；L103 仍需对每条真实序列证明。 |
| BP1-7 | BoundedProfiles §7 (L110–124) | 充分条件 $\Theta(X_z)\le\operatorname{cf}^V h$ 可得同一 $P'$ 固定右投影；若 $\operatorname{cf}^Vh\ge\delta$ 自动（因 $\Theta(X_z)<\delta$） | BP1-1,FR-7,AO-3 | 3 | 2,4 | 否 | L110–124；L123 “尚未证明 $\operatorname{cf}^Vh\ge\delta$”。 |
| CM-1 | CofinalityMerge §1 定理 BA (L9–15) | $\nu=\operatorname{cf}^Vh<\kappa$ 或 $\nu\ge\delta$（$\delta$ 是 $j$-不动点；原文由 $\delta$-可定义性断言 $j(h)=h\Rightarrow j(\nu)=\nu$） | AC-1 | 2 | — | 否 | L9 的 $j(h)=h$ 属 I.1/AC-1 可定义性复核范围；$h$ 的 $Q_i$ 固定性已由第14轮给出，但 $j(h)=h$ 需该句（见附录 B P4）。L9–15。 |
| CM-2 | CofinalityMerge §2 (L21–33) | 计数对象 $W_z$、$X_u$；假设：对任意 $b<\delta$ 有 $Q_i$ 临界点 $(b,\delta)$ 固定 $W_z,X_u$ 并逐点固定成员；$\Theta(W_z)<\delta$ 及 (1) | FR-7,AO-3,AC-1 | 2 | — | 否 | L27–33；这是显式假设，待上游 FR-7/AT。 |
| CM-3 | CofinalityMerge §4 定理 BB (L69–71) | 在 §2 假设下，不同完整表的最小代表指标集在 HOD 中大小至多 $\tau=(2^h)^{\mathrm{HOD}}$，对 $\nu$ 无额外假设 | CM-2,BP1-1 | 2 | — | 否 | L69–71；L75 明确不能改写成“同层表同 ⇒ 完整表同”。 |
| CM-4 | CofinalityMerge §5 (L75–77) | 合并目标修正：新候选从一开始同完整表；未必是上轮列表 | — | — | — | — | 说明。 |
| MS-1 | MatchedSuccessors §1 (L9–25) | $W_{u,y}$；记录 $T_{s,y,\alpha}(W)$ 与 $\mathcal R_{s,y,\alpha}$；比较整行而非并 | CM-3,BP1-1 | 2 | — | 否 | L9–25。 |
| MS-2 | MatchedSuccessors §2 (L29–42) | 对固定 $s,y$，$P_{s,y}(\alpha)$ 分组（$\le\tau$ 类），唯一共同表 $P^*_{s,y}$、$K_{s,y}\in U$、$T^*_{s,y}(W)$ | MS-1 | 2 | — | 否 | L29–42。 |
| MS-3 | MatchedSuccessors §3 (L46–53) | 按 $\mathcal R^*_{s,y}$ 划 $L_s(y)$（$\le\tau$ 类）；$B_s$ 短表($<\chi$)；$K_s\in U$ 与 $K_{s,z}$ 对角交 | MS-2,CM-3 | 2 | — | 否 | L46–53。 |
| MS-4 | MatchedSuccessors §4 定理 BC (L57–72) | 删去小族后无穷多步：$\operatorname{otp}L_s(y)\ge\chi$，对每 $z\in L_s(y)$ 有 $W'\in W_{u,z}$ 满足 $l_*W'=D$ 且 $\forall\beta\in K_{s,z}\ T_{s,z,\beta}(W')=T_{s,y,\alpha}(W)$ | MS-3 | 2 | 3 | 否 | L57–72。 |
| MS-5 | MatchedSuccessors §5 (L76–88) | 量词：$\forall\beta\in K_{s,z}\forall\xi<h\exists\mathfrak w'$ 成立；**不能**把 $\exists\mathfrak w'$ 移到 $\forall\xi<h$ 前 | MS-4 | 3 | 2 | 否 | L78–88 精确量词与“尚不能”句。 |
| MS-6 | MatchedSuccessors §6 (L92) | 无需测度的局部版本：固定 $\alpha>\tau$ HOD 正则时重复短表树得到同长度类与固定 $W'$（依赖 $\alpha$） | MS-1 | 2 | 4 | 否 | L92。 |
| PT-1 | ParentTrace §1 引理 BD (L9–15) | 把记录底集由 $V_h$ 换成 $\theta\times V_h$（$\theta<\chi$），不同完整表最小代表在 HOD 中仍 $<\chi$ | CM-3 | 2 | — | 否 | L9–15（HOD 基数归纳）。 |
| PT-2 | ParentTrace §2 引理 BE (L25–36) | $\mathcal B_D$ 是集合代数；存在由 $u,h$ 统一确定的 $\le\tau$ 个关系 $R_i$ 枚举所有 $D$ 的 $\mathcal B_D$ 子集 | BP1-1,BP1-2 | 2 | — | 否 | L25–36。 |
| PT-3 | ParentTrace §3 定理 BF (L47–55) | 对正族 $\mathcal E$ 删小族后无穷多步：$\operatorname{otp}\ge\alpha$ 的不同右秩 $z$ 有固定 $W'$ 满足 $l_*W'=D$、$\rho_h(r_*W')=z$、$W'\cap\mathcal B_D=W\cap\mathcal B_D$、$(r_*W')\cap\mathcal B_D=(r_*W)\cap\mathcal B_D$，并可在 $\alpha$ 匹配有界截段 | MS-4,PT-1,PT-2 | 2 | 3 | 否 | L47–55。 |
| PT-4 | ParentTrace §4 (L61–67) | 好位置的原 $W$ 与候选都不能有可定义恢复函数 $q$；$G_q\in\mathcal B_D$ | PT-3,F-1 | 2 | 3 | 否 | L61–67；L69 缺口：未证明不同右秩必由 $\mathcal B_D$ 集合分开。 |
| PT-5 | ParentTrace §5 定理 BG (L74–84) | 可缩为序型 $\alpha$ 的子表，不同表项完整后继秩必不同；不同表项间不存在由 $D$、有限序数、$V_h$ 参数定义的函数投影 | PT-3,FR-3,PR-2 | 2 | 3 | 否 | L74–84；L84 未排除任意函数投影/任意求和比较。 |
| FT-1 | FixedTests §1 引理 BH (L13–21) | FixPar：每序数与序数可定义集有 FixPar；对有限并/定义封闭；每 $D\in\mathcal W_h$ 有 FixPar；可用 $D$、两候选、两投影等作参数 | AC-1,TC-5,NB | 2 | 1 | 否 | L11 直接 $Q_i$ 固定 $R,a,\delta,h$（第14轮恢复）；**I.3 明列 BH/BI**；L13–21。 |
| FT-2 | FixedTests §2 (L35–43) | $C_b$（固定 $R_0$ 的图集）；$\mathcal B_*$ 是集合代数；任一足够高 $\Gamma$ 上充分晚 $Q_i$ 固定 $C_b$ 并逐点固定成员；计数事实 $\Theta(Z)<\delta$ | FT-1,AO-3 | 2 | 1 | 否 | L39 直接 $Q_i$（第14轮恢复）；L35–43。 |
| FT-3 | FixedTests §3 定理 BI (L47–57) | 所有不同 $C_b$ 可由至多 $\tau$ 个序数指标一致列出：$\mathcal B_*=\{R_0[t]:i<\theta,R_0\in C_i,t\in V_h\}$ | FT-2,CM-3 | 2 | — | 否 | L47–57。 |
| FT-4 | FixedTests §4 (L61–63) | $C_b$ 的任意子集、有限幂集、与已知秩层乘积仍 FixPar；不自动及于无穷多不同秩超滤子列 | FT-2 | 2 | — | 否 | L61–63。 |
| UT-1 | UniversalTrace §1 引理 BJ (L9–46) | 框架内 $\theta<\chi$ 一致定义列 $C_i$，任意有限多个 $C_i,W_z,X_u$ 有共同逐点固定图时，记录底集 $\Omega=\{(i,R,t)\}$ 的不同完整表最小代表 $<\chi$（有限列 $\le\tau$） | CM-3,FT-3,FT-2 | 2 | — | 否 | L9–46；含无限列按 HOD 基数归纳。 |
| UT-2 | UniversalTrace §2 (L50–61) | 把 $M(W)=\{(i,R,t)\in\Omega:R[t]\in W\}$ 并入 BC 记录；固定 $s,y$ 或 $s$ 时表数界均 $<\chi$ | UT-1,FT-3,MS-4 | 2 | — | 否 | L50–61。 |
| UT-3 | UniversalTrace §3 定理 BK (L65–82) | 原子情形删小族后无穷多步有长类 $L_s(y)$；每 $z\in L_s(y)$ 存在 $W'\in W_{u,z}$ 满足 $l_*W'=D$、$\forall\beta\in K_{s,z}\ B_{s,z,\beta}(W')=B_{s,y,\alpha}(W)$、$W'\cap\mathcal B_*=W\cap\mathcal B_*$、$(r_*W')\cap\mathcal B_*=(r_*W)\cap\mathcal B_*$ | UT-1,UT-2,MS-4 | 2 | 3 | 否 | L65–82；L82 量词注。 |
| SL-1 | SeparatorLimits §1 引理 BL (L9–36) | 若 $x:h\to V_h$ 在 $D$-几乎所有 $\xi$ 有 FixPar，则存在统一标记使每合格 $p$ 满足 $p(D)=D$ 且 $\{\xi:p(x)(\xi)=x(\xi)\}\in D$ | FT-1,FT-3,AC-1 | 2 | — | 否 | L9–36。 |
| SL-2 | SeparatorLimits §2 引理 BM (L42–56) | 若 $\forall\xi<h\ A\cap\xi\in\mathcal B(t)$，则 $A\in\mathcal B(t)$（共尾多处亦足够） | FT-1,FT-2,SL-1 | 2 | — | 否 | L42–56。 |
| SL-3 | SeparatorLimits §3 定理 BN (L62–78) | $\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h)$；更精确秩界 $\max(\eta,\delta)+\omega$ | SL-2,FT-2 | 2 | — | 否 | L62–78。 |
| SL-4 | SeparatorLimits §4 定理 BO (L91–112) | $A\in\mathcal B_*\iff\sup_{\xi<h}m_A(\xi)<h$；等价于共尾多处 $A\cap\xi\in\mathcal B(t_\xi)$（$t_\xi\in V_\eta$） | SL-2,SL-3 | 2 | — | 否 | L91–112；**I.3 明列 BL–BP**。 |
| SL-5 | SeparatorLimits §5 推论 BP (L118–126) | $A\notin\mathcal B_*\iff\{\xi:m_A(\xi)=\xi\}\in N$（$N$ 弱正规、含尾段）；$N$ 存在由 $D\in\mathcal W_h$ 的良序 $h^h/D$ 最小无界类给出 | SL-4,TC-5 | 2 | 1 | 否 | L116 当前已写 $D\in\mathcal W_h$（补丁已落实）；「退缩/无界」严格公式见 ds_C §4.2 与附录 B P3；L118–126。 |
| SL-6 | SeparatorLimits §6 (L130–138) | 若 $P\triangleleft_h Q$ 有表示 $w$，递归 $A_w$ 分离 $P,Q$；BP 给 $\{m_{A_w}=\xi\}\in N$ 对每个弱正规 $N$ | SL-5,PR-2 | 2 | 1 | 否 | 递归部分纯 ZF（同 ds_A A1）；L130–138。 |
| SL-7 | SeparatorLimits §6 末句 (L140) | “若能对 BK 候选给出任意分离集合使 $m_A$ 在某弱正规 $N$ 大集上严格退缩，就能排除该原子情形” | SL-4,SL-5 | 5 | 3 | — | **已由 ds_B 定理 5.1 + 推论 5.2 与 ds_A 命题 A5 证明为假**（对 BK 匹配对的分离集合）；原文仍保留旧措辞，见附录 B P8。 |

> 小计：`02_覆盖与正规理想分支` 共 78 行（按篇：LeastWidth 6、TraceLimits 5、TraceIdeal 7、IdealSplit 3、MovingCells 6、TraceAtoms 5、AtomOracle 5、AtomBranches 5、BoundedProfiles 7、CofinalityMerge 4、MatchedSuccessors 6、ParentTrace 5、FixedTests 4、UniversalTrace 3、SeparatorLimits 7）。其中 CM-4 为说明行（主类 `—`），其余已按 1–5 归类（含若干缺口/范围登记行，如 TA-5、AB-5）。逐篇覆盖 15/15。

### 3.4　三目录合计与逐篇覆盖检查

| 目录 | 文件数 | 主表行数 | 主类 1 | 主类 2 | 主类 3 | 主类 4 | 主类 5 | 注/缺口（`—`） |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `01_主线/` | 8 | 49 | 15 | 32 | 0 | 0 | 2 | 0 |
| `03_辅助/` | 8 | 32 | 12 | 18 | 0 | 0 | 0 | 2 |
| `02_覆盖与正规理想分支/` | 15 | 78 | 0 | 68 | 4 | 4 | 1 | 1 |
| 合计 | 31 | 159 | 27 | 118 | 4 | 4 | 3 | 3 |

> 上表由脚本按各表第 5 个单元（`主类`）统计（复算口径见 §3.7）。`01_主线` 无主类 3/4 的具体原因是：I 清单的 $h$/FixedRanks/RightMap/OrbitCover 条目多标主类 2（兼 1）；$(\mathrm{CW}_\alpha)$ 型量词缺口集中在 `02_.../BoundedProfiles`、`MatchedSuccessors`。`03_辅助` 无主类 4 的具体原因是：其无界/分割相关条目都归主类 2 并兼 4（如 CC-2、CC-3）。`02_...` 主类 1=0 的具体原因是：原先唯一主类 1 的 `TraceAtoms §1`（TA-1）因 $\lvert\mathcal P(\delta)\rvert^{\mathrm{HOD}}<\chi$ 半句引用 $h$ 封闭（AC-1）改归主类 2（兼 1）。类间有交叠，逐篇有兼类；这是主类操作定义的结果，不表示那些文件没有阻塞。

### 3.5　第 14 轮后工作稿裁决（外部证据；不属 31 篇 canonical）

| ID | 位置 | 结论 | 上游依赖 | 主类 | 兼类 | 用选择？ | 说明 |
|---|---|---|---|---|---|---:|---|
| X14 | `work/01_Qi_audit.md` §3.2；TestChain L116–122 | 尾列最小反例固定性定理（§2.1 的 P14） | ZF(j),NB | 1 | — | 否 | 第14轮勘误来源；`work/ds_E_machine_audit.md` §6 未见未标注的错公式残留。 |
| X14b | `work/ds_E_machine_audit.md` | 12 个 Lean 文件全部通过，120 条 `#print axioms` 一致；但只验证抽象条件命题 | Lean 4 | — | — | — | 不验证 $j,Q_i,h,\mathrm{HOD}$ 或超滤子；不能当集合论主线的验证。 |
| XB1 | `work/ds_B_rank_descent.md` 定理 5.1 (L211) | $A\in\mathcal B_*\iff\{m_A<\xi\}\in N\iff\{m_A=\xi\}\notin N$ | BP,BO | 2 | — | 否 | 模 BO/BP；两向证明只用 $m_A\le\xi$ 与单调性。 |
| XB2 | `ds_B` 推论 5.2 (L230) | BK 匹配对任意分离集合 $A\notin\mathcal B_*$；每弱正规 $N$ 有 $\{m_A=\xi\}\in N$ | XB1,BK | 2 | 5 判定依据 | 否 | 这把 SL-7 证否（对 BK 分离集合）。 |
| XB3 | `ds_B` 推论 5.3 (L239) | 若 $A_w\notin\mathcal B_*$，则 $w\restriction\xi$ 在 $N$-大集上不是低秩可定义 | XB1 | 2 | — | 否 | 注 5.4：严格退缩 $\iff A_w\in\mathcal B_*$。 |
| XA1 | `work/ds_A_sum_representation.md` 引理 A1 (L222–252) | 若 $P\triangleleft_h Q$ 有表示 $w$，则唯一 $A_w$：$i\in A_w\iff A_w\cap i\notin w_i$，且 $A_w\in P\iff h\setminus A_w\in Q$，故分离 $P,Q$ | NB | 1 | — | 否 | 纯 ZF，条件于存在 $w$。 |
| XA2 | `ds_A` 命题 A2 (L278–287) | 若 $w$ 由 $D$、有限序数、有限 $V_h$ 参数定义，则 $A_w\in\mathcal B_D$，与 BF 的 $\mathcal B_D$ 一致冲突；故 $A_w\notin\mathcal B_D$、$w\notin\mathrm{HOD}$ | XA1,BG | 2 | 3 | 否 | 说明“低秩表示”先验被排除。 |
| XA3 | `ds_A` 命题 A4 (L289–306) | 若再有 $A_w\in\mathcal B_*$（或较弱 $A_w\in\mathcal B_D$），立即矛盾 | XA1,XB2 | 2 | 3 | 否 | 条件闭合接口。 |
| XA4 | `ds_A` 命题 A5 (L308–317) | BK 候选任意分离集合 $A$：每个弱正规 $N$ 有 $\{m_A=\xi\}\in N$，故 $\{m_A<\xi\}\notin N$ | XB1,BP | 2 | 5 判定依据 | 否 | 与 XB2 同源。 |
| XA5 | `ds_A` §6.2 (L374–395) | $L1$：BK 候选对存在 $\triangleleft_h$ 求和表示（未证未否）；$A_w\in\mathcal B_*$ 为收尾命题 | NB,BK/BF | 3 | — | 否 | 当前备选（求和）路线的精确缺口。 |
| XC1 | `work/ds_C_weak_normal_audit.md` 命题 C1 (L81–175) | 由 $D\in\mathcal W_h$（含尾段）构造 $N=f_*D$：真超滤子、含尾段、属于 $\mathcal W_h$、弱正规 | BP,BO | 2 | — | 否 | 只在单个非空类取一个 $f$；无 AC/DC、无 HOD 良序。 |
| XC2 | `ds_C` 命题 C2、C4、引理 Tb、推论 BP (L203–284) | $m_A$ 单调且 $\le\xi$；尾段论证；BP 两向 | XC1,BO | 2 | — | 否 | 条件于 BO；口径：严格退缩 $g(\xi)<\xi$、强无界（每 $\gamma$，超出集 $\in N$）。 |
| XD1 | `work/ds_D_common_witness.md` 引理 D1/D2、反例 D2′ (L116–160) | 纯 ZF 判据：$\Theta(W)\le\nu\Rightarrow$ 长度 $\theta$ 的递减非空族交非空；锐性；D2′ 显式反例 $S$ 有限支撑 $0/1$ 函数 | ZF | 1 | — | 否 | 只用替换/分离/序数算术。 |
| XD2 | `ds_D` 定理 D3、命题 D4 (L164–183) | 若 $\Theta(S_\beta)\le\operatorname{cf}^Vh$，或某 $\xi_0<h$ 使 $h$-轮廓由 $V_{\xi_0}$-截断唯一决定，则 $(\mathrm{CW}_\alpha)$ | XD1 | 1 | 3 | 否 | **条件成立型充分条件**；当前项目没有它们的来源。 |
| XD3 | `ds_D` §4.1 (L214–236) | 当前实质缺口就是 $\Theta(S_\beta)\le\nu$ 无来源；不是“选择公理缺失”，而是“可定义挑选”缺失 | — | 3 | — | — | 与 `work/17` §3 的三条尝试一致。 |
| XI | `work/13_weak_normal_BP_audit.md` | BP 的 $N$ 存在需要 $D\in\mathcal W_h$（$h^h/D$ 良序）；原 §5 缺失，当前 L116 已补；仍建议写严格口径 | SL-5 | 2 | — | 否 | 不影响推导本身；只补前提。 |
| X12 | `work/12_BK_BC_BP_audit.md` | BK/BC→BP 只到条件闭合；逐截段见证不能合并（§3.3）；三条最小待证选一（§5） | BK,BP | 3 | 2 | 否 | 与 §2.2/§2.3 一致。 |
| X17 | `work/17_gpt_independent_cw_alpha.md` §2–§4 | $(\mathrm{CW}_\alpha)$ 的轮廓形式；三条尝试（整表参数、递减交、尾嵌入固定）均不够；障碍 $X=\{j^n(\kappa)\}\in V_h$ | — | 3 | — | — | 当前主线阻塞项的精确来源。 |

### 3.6　变化点（v1 → v2）

以 `work/04_dependency.md`（第十三轮固定性视角）为 v1；v2 完全废弃 (a)–(e) 分类，改按 §3.0 的 1–5 主类。

1. **v1 的 D1–D19（全部“直接依赖 $Q_i$ 固定 $h$”的重证清单）作废**：D1 TestChain §5 → v2 TC-5 (1)；D2 AdaptiveCover §3 → AC-2 (2，固定性位相已恢复)；D3 FixedRanks 引理 1 → FR-1 (2)；D4 定理 K → FR-4 (2)；D5 §6 → FR-7 (2)；D6 LimitOrder 定理 M/N → LO-3/LO-5 (2)；D7 RightMap §2 → RM-2/3 (2)；D8 RightMap §4 → RM-6 (2)；D9 TestChain §6 → TC-6 (1)；D10 TraceIdeal AE → TI-5 (2)；D11 MovingCells §1 → MC-1 (2)；D12 FixedTests BH → FT-1 (2)；D13 AtomOracle AT → AO-3 (2)；D14 BoundedProfiles §1 → BP1-1 (2)；D15 CofinalityMerge §1 → CM-1 (2，仍看 AC-1 的 $j(h)=h$ 句)；D16 CofinalityMerge §2 → CM-2 (2)；D17 UniversalTrace §2 → UT-2 (2)；D18 FixedTests §2 → FT-2 (2)；D19 尾交 → TC-2/TC-5 (1)。**从 (c) 类变 (1) 类的**是 TC-5、TC-6、LO-3–LO-5 的固定性部分、SG-3 的固定性部分、TA-1、XA1、XD1；其余变 (2) 是因为上游 I 清单，而不是固定性缺口。
2. **v1 的 (b) 类（待核 $j(h)=h$）不再单列**：$Q_i(h)=h$ 已由第14轮定理对每个 $h<\Gamma$ 自动给出；CofinalityMerge §1 的 $j(h)=h$ 只作为 AC-1 的 $\delta$-可定义性核对项留在 CM-1 (2)。v1 的 (d)（弱化路线）与 (e)（其他缺口）并入 (3)/(4) 或 §4 缺口表。
3. **新进 (5) 类**：(a) 第十二轮 §6 末句“严格退缩充分条件”（SL-7）——ds_B 定理 5.1 + 推论 5.2、ds_A A5 证明对 BK 匹配对的任意分离集合为假；(b) 第十三轮 FixedHeightAudit/ReinhardtBridge 的“高度固定性缺口/只固定 $\delta$ 以下”判断及错误公式（TC-8、AC-7，以及 04_审计 顶部的撤回说明）；(c) v1 §1.2 的“$Q_i(\alpha)=j^{i+1}(\alpha)$”读法。
4. **新进/新明确的 (3) 类**：BP1-4（§4 量词：$\forall\nu<\alpha\exists\mathfrak w'\forall\xi<h$ 未得）、BP1-6（整张低限制编码充分条件）、BP1-7（$\Theta(W)\le\operatorname{cf}^Vh$ 合并充分条件）、MS-5（量词交换缺口）、XA5（L1）、XD3（$\Theta(S_\beta)$ 无来源）。同时，v1 中“固定性缺口”不再列为缺口，改列 $(\mathrm{CW}_\alpha)$ 与 $\mathcal B_*$ 分离。
5. **新明确的 (4) 类**：第八轮无界情形（TL-5、TI-7、CC-2 兼 4）；第九轮可分割情形（IS-3、MC-1..6、TA-2..5、AB-1..5 的兼 4；TA-4、BP1-4 兼 3/4）。这些在 v1 中散落于 (e) 与“另账”，v2 统一标为独立分支。
6. **v1 的“不受影响 (a) 类”中若干条目移至 (2)**：如 AC-1（原 v1 的 T5，归 a）现在正是 I.1 审计对象，v2 主类 2；FR/RM/OC/FT/UT/SL 同理进入 I.2/I.3。v1 的纯 ZF 核心（TestChain §1–4、Fibre、SeedGap、SeedBlocks、LocalWindow、Marginal §1/§4–§6、Projection §2–3、TraceAtoms §1）仍在 (1)。
7. **v1 的 M3（Lean）口径不变**：12 文件/120 条抽象命题通过 = 确定性资产，但不代表对 $j,h,Q_i$ 的验证。
8. **新增**：文献边界对齐（附录 A）与纯排版/记号补丁清单（附录 B）；v1 没有这两项。

### 3.7　主类计数器（机器可复算）

- 计数规则：对 §3.1–§3.3 的主表，读取每行第 5 个单元（`主类`）的值；`—` 不计为有效主类，单独统计。用任意 Markdown 表解析即可复算（本次脚本：按 `|` 切分去掉首尾空单元；跳过表头与分隔行；`主类` = 索引 4）。
- 本次脚本核对结果：**`(1)=27, (2)=118, (3)=4, (4)=4, (5)=3`**，有效主类条目合计 **156**；另有 **3** 行注/缺口（主类 `—`：BR-3、LW-4、CM-4）；表行合计 **159**（`01_主线` 49、`03_辅助` 32、`02_...` 78）。若某行格式改动，以重跑计数为准；分类的实质理由仍见每行末列。

### 3.8　全库依赖主链（v2 示意；以 §3.1–§3.3 的逐条表为准）

```text
ZF(j) 基础：κ, κ_i, δ, j(δ)=δ；NB（比较秩/引理 2、3）

TC-1..4 (TestChain §1–§4)                         [1]
  └─ TC-5,6 (TestChain §5–§6)                     [1]  ← 第 14 轮 TC-7 [1] 恢复 Q_i 固定性
       ├─ AC-2..6 (AdaptiveCover §3–§6)           [2 via AC-1]
       ├─ FR-1..7 (FixedRanks)                    [2 via AC-1, TC-5]
       │    ├─ LO-3..5 (LimitOrder)               [2]
       │    ├─ RM-2..7 (RightMap)                 [2]
       │    └─ OC-1..6 (OrbitCover)               [2]
       └─ MG-2,3,5,6 (Marginal)                   [2]

F-1..5 (Fibre)                                    [1，局部 h 封闭]
SG-1..4 (SeedGap; SG-3 例外)                      [1；SG-3=2 via AC-2]
SB-1..5 (SeedBlocks)                              [1]
LW-1..3 (LocalWindow)                             [1]
PR-2..3 (Projection §2–§3)                        [1]
PR-1 (Projection §1)                              [2 via AC-5/BR-1]

AC-1 (AdaptiveCover §2: h, 封闭性, d,e)           [2]  ← I.1
  └─ 所有引用 h 封闭/最小性的下游（FR/RM/OC/MG/RG/TCT/CC …）[2]

LWD-1..6 → TL-1..5 → TI-1..7                     [2]
   └─ 第 8 轮证明分支（无界情形）TL-4,5 / TI-7    [2 兼 4]

IS-1..3 → MC-1..6 → TA-1..5                      [2；TA-1 另兼 1]
   └─ 第 9 轮证明分支（可分割情形）                [2 兼 4]

AO-1..5 → AB-1..5 → BP1-1..3,5                 [2]
BP1-4（延伸量词缺口，即 (CW_α) 型）               [3]
BP1-6,7（整张限制编码 / Θ 合并充分条件）          [3]
                                                   
CM-1..3 → MS-1..4,6 → PT-1..5                    [2]
MS-5（BC 的量词次序未证）                         [3]
PT-4,5（恢复函数不可定义 / 无可定义投影）          [2 兼 3]

FT-1..4 → UT-1..3 → SL-1..6                      [2]
SL-7（第 12 轮 §6 末句的“严格退缩充分条件”）        [5，已证假]
XA5（L1：BK 候选的 ◁_h 求和表示）                 [3，未证未否]
G-5（直接 B_* 分离集合：存在 BK 候选与 A∈P△Q∩B_*） [3，未证]

主类 4 的剩余命题：第 8 轮无界情形、第 9 轮可分割情形（详见 §2.5、§4.1）
主类 5：TC-8、AC-7（第 13 轮旧公式/旧高度缺口）、SL-7（第 12 轮旧充分条件）
```

> 图例：`[n]` 为 §3.0 主类；`via X` 表示不把 X 当局部假设、而在证明中引用其结论。图上只画主链，不代表全部边；每条完整的上游列见 §3.2–§3.4 的表格。

---

## 4　精确缺口或反例

### 4.1　缺口登记（按阻塞类型）

| 编号 | 精确命题 / 缺口 | 状态 | 阻塞对象 | 位置 |
|---|---|---|---|---|
| G-1（主类 2） | `AdaptiveCover §2` $h$ 的一阶归谬与封闭性/Hartogs 论证：$\exists$ 最小 $h>\delta$、$h$ 封闭、$\Theta(V_\xi)<h$、d,e 存在 | 待 I.1 独立复核；`work/02_repair_direction1.md` 评“无缺口” | AC-1 及所有传 $h$ 的下游 | AdaptiveCover L28–38 |
| G-2（主类 2） | `FixedRanks` 引理 1/定理 I,J,K/§6、`RightMap` §2–§5、`OrbitCover` §1–§6 的量词、保序、集合反射余量 | 待 I.2 | 第 5–12 轮主线 | 各文件；I.2 清单 |
| G-3（主类 2） | BO 上游链：BH/BI → BJ/BK → BL–BP；$(D\in\mathcal W_h\Rightarrow h^h/D\text{ 良序})$、弱正规 $N$ 的存在 | 待 I.3；原 §5 缺 $D\in\mathcal W_h$ 已补（L116） | BN/BO/BP、BK→BP | FixedTests L13–57、UniversalTrace、SeparatorLimits L9–126 |
| G-4（主类 3） | $(\mathrm{CW}_\alpha)$：$\exists\mathfrak w'\forall\xi<h$（固定格：$\beta=\alpha$、$z=L_s(y)[\xi]$、$D,W'$、原 $d,e$） | 未决；两条充分条件无来源（D3/D4） | 第 12 轮原子分支闭合、`BoundedProfiles` §4 | work/17 §1–§2；BoundedProfiles L67–81；ds_D |
| G-5（主类 3） | $\mathcal B_*$ 分离：$\exists$ BK/BF 候选对 $(P,Q)$、$\exists A\in P\triangle Q\cap\mathcal B_*$ | 未决；等价于严格退缩（ds_B 5.1）且对 BK 分离集合为假 | 排除测度原子分支、整条主线 | §2.3；ds_B 5.1/5.2；work/12 §5 |
| G-6（主类 3） | $L1$：BK 候选对之间存在 $\triangleleft_h$ 求和表示 | 未决；No-Berkeley 引理 2 无全序；ZFC 中 Mitchell/RK 序已知有不可比 | 求和表示路线（备选） | ds_A §6.2、§7 |
| G-7（主类 4） | 第八轮无界情形（TL-4/TL-5 两情形） | 未决；不能只靠 HOD 正则性排除 | 覆盖问题分支 | TraceLimits §4–§5；TraceIdeal §6–§7 |
| G-8（主类 4） | 第九轮可分割情形（IS-3、MC-*、TA-4/5、AB-*） | 未决；不能把 HOD 测度当 $V$ 测度；同一极限的见证不能选成一列 | 理想/原子分支 | IdealSplit、MovingCells、TraceAtoms、AtomBranches |
| G-9（主类 3） | $\Theta(S_\beta)\le\operatorname{cf}^Vh$ 或“轮廓由有界截断唯一决定” | 无来源；现有 $\Theta$ 界不覆盖 $S_\beta$ | G-4 的两条充分条件 | ds_D §4.1；FixedRanks §6；AtomOracle AT |
| G-10（主类 2） | $j(h)=h$：`CofinalityMerge` §1 L9 的 $\delta$-可定义性句 | 待与 AC-1 一同复核；$Q_i(h)=h$ 已由第14轮给出，但 $j(h)=h$ 是另一句 | BA、$\nu$ 的 $j$-固定 | CofinalityMerge L9 |

### 4.2　反例与已证假清单（必须与“未证”分开）

1. **对“任意分离集合可在某弱正规 $N$ 大集上严格退缩（作为排除原子的充分条件）”**：对 BK 匹配对的任意分离集合 $A$，该条件为假（XB2/XA4）。证明用 BP+BO 与 $P\cap\mathcal B_*=Q\cap\mathcal B_*$；不是反例于项目，而是反例于旧措辞。
2. **D2′（抽象反例，非 ZF(j) 模型反例）**：$S=\{f\in{}^h2:\operatorname{supp}(f)\ne\varnothing\text{ 有限}\}$、$s_0\equiv0$。每层截断都有实现，$s_0\notin S$；$\Theta(S)\ge h^+> \operatorname{cf}^V h$（`ds_D` L155–160）。它说明“逐层非空 $\Rightarrow$ 交非空”在 ZF（甚至 ZFC）中普遍为假，但不满足“见证由两图递归生成”的相容性，故不是 $\mathsf{ZF}(j)$ 内反例。
3. **`work/17` §3.3 的障碍**：$X=\{j^n(\kappa):n<\omega\}\in V_h$。对 $Q_i=j^i(j\restriction V_\Gamma)$，当 $n<i$ 时 $j^n(\kappa)$ 被固定，而 $n\ge i$ 时相应项后移；因此没有一个尾段的 $Q_i$ 逐点固定 $X$ 的所有元素。这排除了“用 $Q_i$ 尾固定直接压小 $\Theta(S)$”的捷径；不是反例于 $(\mathrm{CW}_\alpha)$ 本身。
4. **$L1$ 的非线性警示**：No-Berkeley 引理 2 只给良基+传递；$L1$ 的否定在 ZFC 的 RK/Mitchell 序里有已知不可比（ds_A §7.2 的引证/说明），但**不是**本项目 $\triangleleft_h$ 的定理。当前 $L1$ 未证未否。
5. **错误公式**：$Q_i(\alpha)=j^{i+1}(\alpha)$ 一般不成立；例如 $Q_1(\kappa)=j(F)(\kappa)$ 而不是 $j^2(\kappa)$（见 work/05 §3.4.3）。已撤回（TC-8）。
6. **已撤回的高度缺口结论**：`04_审计/FixedHeightAudit.md`、`ReinhardtBridge.md` 的“$Q_i$ 只保证 $\alpha<\delta$，$h>\delta$ 未被固定”等——已被第十四轮取代（`STATUS` L5–11、`HANDOFF` L11–19）；其审计文件顶部也已标撤回。它们不能作为当前缺口引用。
7. **McCallum v2 的“$\Sigma_1$ 初等 $j:V_{\lambda+3}\prec V_{\lambda+3}$ 不一致”**：v3 已撤回（Skolem 连续性错误），README §4 给出直接反例；不能引用为文献已证。

### 4.3　哪些不是缺口（防止重复劳动）

- $(\mathrm{CW}_\alpha)$ 不是“缺少逆极限/缺少选择公理”的技术细节：D2′ 表明是判据被违反的必然现象；**仅靠**“每层有见证”无法推出共同见证，必须加小性（D3）或有界决定（D4）。
- “不同右秩 $\Rightarrow$ 自动有求和表示”：没有；见 G-6。
- “两个不同超滤子 $\Rightarrow$ 自动有 $\mathcal B_*$ 分离”：没有；BF 只给 $\mathcal B_D$ 一致（在 $\mathcal B_*$ 上一致），且 $\mathcal B_*=\mathcal B_D$ 的精确等式只对第 12 轮扩参后代数成立（BN 后的说明）。
- “$\mathcal W_h$ 归一化为所有超滤子”：不是；$\mathcal W_h$ 依 No-Berkeley §3 要求 $h^h/D$ 良序（SL-5 已声明）。
- “$h$ 换成更高 $j$-固定点即可自动修复”：`FixedHeightAudit` §6 指出会失去最小性，需要新的共同限制引理；第 14 轮并没有证明这件事。
- “Lean 通过 = 集合论主线已验证”：不是；Lean 只检查 120 条抽象条件命题（X14b、E 报告）。

### 4.4　本轮没有重证的东西

- 本报告没有重证 31 篇的任何证明；只做了依赖/行号/口径核对。
- 没有重跑 Lean（E 报告已复跑 12/12；本任务范围不要求）。没有重新解析 McCallum PDF。
- 没有审阅 `05_Lean形式化/` 的 Lean 源码；只引用其边界结论。

---

## 5　建议：是否需要向 Gemini 申请升级汇报给 GPT

**建议：需要向 Gemini 提交复核，并按“确定性资产 + 正文修正待办”上报；不需要作为红灯立即打断 GPT 主线。** 理由与建议动作如下：

1. **确定性资产**：本报告的 v2 全库依赖表（31 篇 / 159 行条目 = 156 个有效主类 + 3 个注/缺口行）+ 文献边界对齐 + 排版补丁清单，属于 `work/18_deepseek_side_tasks.md` §2 的“确定性资产”，应由 Gemini 复核后并入 `work/19_deepseek_side_summary.md`，供后续统一清理；不建议 DeepSeek 直接改 canonical。
2. **正文修正待办（优先）**：`SeparatorLimits.md` §6 末句仍把“严格退缩”写成可攻的充分条件，而 ds_B 定理 5.1+推论 5.2 已证它对 BK 匹配对的分离集合为假。**这是最可能误导下一轮主线的单点**，建议 Gemini 促成 GPT 在下一轮把它改成：“严格退缩 $\iff A\in\mathcal B_*$；BK 分离集合 $A\notin\mathcal B_*$，故该条件为假；真正缺口是直接构造 $\mathcal B_*$ 分离集或 $(\mathrm{CW}_\alpha)$”。其次：TestChain L109/L121 的排版补丁；SeparatorLimits §5 补“退缩/无界”的严格公式；CofinalityMerge L9 的 $j(h)=h$ 出处注明。
3. **交接防误读**：`work/04_dependency.md` 已过期（v1，固定性视角），应明确由本文件替代；`PROJECT_MAP.md` 已到第 14 轮，但 v1 的“D1–D19 重证清单”不要再用。若 GPT 或后续代理继续按 v1 派活，会重复劳动。
4. **没有新红灯**：本轮没有发现新的具体反例或新的上游实质漏洞。若子任务 I 报出 `AdaptiveCover §2` 或 BO 上游链的实质漏洞，则应由 Gemini 另发红灯通知 GPT；那与本报告独立。
5. **不要越界**：本报告不是 $\mathsf{ZF}(j)$ 不一致性的任何进展；不得把它汇总成“主线已闭合”。建议在 `work/19` 的“未决与失败记录”栏保留 G-4 至 G-10 与 (2)/(3)/(4) 的完整清单。
6. **若 Gemini 只能选一个动作**：请先在 canonical `SeparatorLimits.md` §6 加入“旧充分条件已证假”的勘误横幅/替换句，并在 `STATUS.md`/`HANDOFF.md` 的“当前主攻方向”里把“严格退缩”从可攻目标中删除（这些都已散见于 `work/11`/`work/15`，但 canonical 文本尚未同步）。

---

## 附录 A　文献边界对齐（对照 `work/05_literature.md`）

### A.1　可以直接引用的文献（按用途）

| # | 文献结果 | 级别 | 在本项目中的正确用法 | 不能用来做什么 |
|---|---|---|---|---|
| A-1 | **ZF 中 Reinhardt 基数一致性仍开放**（Goldberg 2107.13119；Goldberg 2106.05916；BKW 2019；PNAS 2026 综述；Jeon–Matthews 2024） | 文献已证/综述 | 作为项目背景/现状陈述；支持“尚未证明不一致”的边界 | 不能写成“文献已证明不一致”，也不能用“2020 年代有进展”暗示已解决 |
| A-2 | **Goldberg–Schlutzenberg Theorem 6.1**（JEMS 2024；arXiv:2006.01103 §6）：$\lambda=\kappa_\omega(j)$，$\forall\alpha\ge\lambda\ \forall\eta<\lambda\ \exists k:V_\alpha\to V_\alpha$ 初等，$\operatorname{crit}(k)>\eta$，$\kappa_\omega(k)=\lambda$ | 文献已证（标 Folklore） | 唯一直接可用的“临界点任意接近 $\delta$”工具；支持路线 R1（把测试压缩到 $<\delta$）；说明 $\operatorname{crit}(Q_i)=\kappa_i\to\delta$ 符合文献 | **不能**给出 $\operatorname{crit}(k)\ge\delta$ 或 $>h$ 的嵌入；不能推出 $Q_i(h)=h$ 之外的 $[\delta,h)$ 固定；不能替代参数压缩 |
| A-3 | **Goldberg 2106.05916 Thm 2.20/2.24/3.13**：真类多个可测基数、正则基数、wellordered collection lemma、可测后继 | 文献已证 | 可作“Reinhardt 的结构后果”与未来弱选择原则（路线 R5）的引用 | 不能把“$h$ 之上有可测基数”当成 $V_\alpha\to V_\alpha$ 的高临界点嵌入；不能把 wellordered collection 当成 AC |
| A-4 | **Goldberg 2107.13119**：weakly Reinhardt 与 Reinhardt 在二阶无选择下等一致；内模型 $N_\nu(V_{\nu+1})$ 中的 Reinhardt；Theorem 2.6 证明略 | 文献宣称/已证（部分未核） | 作为“内模型中的 Reinhardt ≠ $V$ 中高临界点嵌入”的边界说明 | 不能用于当前 $V$ 上的 $h$ 或 $Q_i$；Theorem 2.6 原文证明省略，不宜直接引 |
| A-5 | **Schlutzenberg 2002.01215**：$(V,j)$ 的线性迭代 $N_\alpha$、$N_\omega$ 不是 set-ground、$\mathrm{HOD}\subseteq N_\omega$ 等 | 文献已证 | 说明“内模型迭代产生新嵌入”的路线需要额外转换引理（路线 R4） | 不能把 $N_\alpha$ 中的嵌入当成 $V$ 上或 $V_\alpha$ 上的集合大小自嵌入 |
| A-6 | **Suzuki 1999；Goldberg–Schlutzenberg Thm 1.1/5.7/5.9；Schlutzenberg 2002.01215**：$j$ 不可由参数定义；偶层 $j$ 不可由 $V_\alpha$ 参数定义；$V\neq\mathrm{HOD}(X)$ | 文献已证 | 作为“不能把 $j$ 当参数可定义/不能声称 $j\in\mathrm{OD}$”的禁令；检查项目定义未越界 | 不能用来推出矛盾；项目在 $\mathsf{ZF}(j)$ 中把 $Q_i$ 用类符号 $j$ 定义，不等于纯 ZF 可定义 |
| A-7 | **BKW 2019**：Berkeley / super Reinhardt / total Reinhardt / club Berkeley；HOD 二分；HOD 猜想 + 真类 extendible ⇒ 无 $j:V\to V$ | 文献已证（具体编号部分未核实） | 作为文献地图与“为什么 $V=\mathrm{HOD}$/HOD 猜想路线不能直接用”的说明 | 不能把更强原则（Berkeley 等）当作 ZF(j) 的定理；HOD 猜想未证，不能无条件引用排除 $j$ |
| A-8 | **Cutolo 2019**：最小 Berkeley 的共尾度 $\gamma$ 导致 $\gamma$-DC 失败；对 $\gamma=\omega,\omega_1$ 最优 | 文献已证（摘要转述） | 澄清“ZF+DC 已排除 Berkeley”是过强说法 | 不能写成“ZF+DC 已排除 Berkeley/Reinhardt”；项目也不假设 DC |
| A-9 | **McCallum 2601.10231 v3 已撤回**（2026-08-23）；README §4 的直接反例（Skolem 连续性） | 已撤回/项目自证 | 只能作为“错误路线/撤回案例”引用；其反例与撤回理由一致 | 不能引用 v2 为“文献已证不一致”；不能把 v2 的 $\Sigma_1$-嵌入结论当已知定理 |
| A-10 | **hzyhhzy/large-cardinal-research（2026-12-26）**：“ZF proves no proto-Berkeley”，含 Lean；rank Berkeley 仍列为 open | 预印本/未同行评审 | 只能标“预印本/未审”；作为第一轮审计对象的历史记录 | 不能作为文献已证；且单个 Reinhardt 只推出 $\kappa_\omega(j)$ 是 rank Berkeley（Goldberg Prop. 2.1），不推出 Berkeley/rank-Berkeley 被排除 |
| A-11 | **标准 ZF Hartogs/$\Theta$ 事实**：对任意集合 $X$，$\Theta(X)$ 是最小不能被 $X$ 的子集满射的序数；$\Theta$ 单调；$h^+\le\Theta(V_h)$（因 $\mathcal P(h)\subseteq V_h$） | ZF 定理 | 用于核对项目 $\Theta(V_\xi)<h$（$\xi<h$）与 $\Theta(X_\alpha)<\delta$ 这类**内部**界 | 不能把 $\Theta(V_h)<h$ 或 $\Theta(S_\beta)\le\operatorname{cf}^Vh$ 当作 ZF 事实；后者是无来源的强附加条件 |

### A.2　无选择下的 Ketonen/Mitchell 序（本项目 $\triangleleft_h$）

- `work/05_literature.md` 只在 L101 把“Ketonen 序”列为 Reinhardt 的结构后果之一，**没有**给出无选择下的一般定理；检索结果中没有可直接引用的 ZF 版 Ketonen/Mitchell 序线性化或可比性定理。
- 项目用的 $\triangleleft_h$ 来自上游 No-Berkeley §3：由求和表示定义，随附良基、传递与秩函数 $\rho_h$（引理 2/3），**没有全序性**。这与经典 ZFC Mitchell 序也不线性一致：ZFC 中正规测度的 Mitchell 序可以不可比（`ds_A` §7.2 的引证/说明）。
- ZFC 的 Mitchell 序/迭代超幂理论大量使用 Łoś 定理与选择；在 ZF(j) 中没有超幂/Łoś 的现成替代。**不要**把 ZFC 的“Mitchell 序良基、秩函数、可迭代性”当作 $V$ 中 $\triangleleft_h$ 的定理引用。
- 结论：文献（现有 05 清单）**既不能证明 $L1$，也不能否证 $L1$**。项目只能依赖 No-Berkeley 的 $\triangleleft_h$ 事实；$L1$ 是真正的内部缺口（G-6）。

### A.3　弱正规超滤子

- 05_literature 未涉及“弱正规”定义。项目用的是标准 ZFC 构造的 ZF 版本：由 $D\in\mathcal W_h$（含全部尾段、$h^h/D$ 良序）取最小模 $D$ 无界函数类中的 $f$，令 $N=f_*D$。`ds_C` 已逐行复核：在 $D\in\mathcal W_h$ 与 BO 下，$N$ 是真超滤子、含全部尾段、属于 $\mathcal W_h$、弱正规；不需要 AC/DC/HOD 良序。此构造可视为“标准且自足的引理”，引用时按 `ds_C` 的精确口径，而不是按文献的黑箱。
- 需明确写成公式（当前 L116 只给了口语版）：**严格退缩** $\{\xi<h:g(\xi)<\xi\}\in N$；**强无界** $\forall\gamma<h\ \{\xi:g(\xi)>\gamma\}\in N$；**弱正规** = 每个退缩 $g$ 都模 $N$ 有界。（`ds_C` §4.2 的反例 R2/R3 说明弱读法会让定义空泛或使证明失效。）
- 与文献的潜在冲突：没有任何已证文献说“弱正规超滤子不存在于 ZF”；相反，若没有 $h^h/D$ 良序，ZFC 式的最小类构造失效——这是项目必须写明 $D\in\mathcal W_h$ 的原因。当前 L116 已写；建议补公式。

### A.4　$\Theta(V_h)$ 与 Hartogs 界

- 项目已证（内部）：$\Theta(V_\xi)<h$（$\xi<h$，由 $h$ 封闭/Hartogs）；$\Theta(X_\alpha)<\delta$（$X_\alpha=\{D\in\mathcal W_h:\rho_h(D)=\alpha\}$）；$\Theta(Z_k)\le c+1<\delta$（$Z_k$ 是 $X_u$ 的迭代幂集）。
- 项目**没有**、文献也**没有**：$\Theta(S_\beta)\le\operatorname{cf}^Vh$（$S_\beta$ 为见证轮廓族）。事实上 $\Theta(V_h)\ge h^+>h$（因 $\mathcal P(h)\subseteq V_h$），所以任何“$\Theta(V_h)\le h$ 型”说法都与 ZF 矛盾；项目文本并未声称这一点，但下一轮若有人把 $\Theta(V_h)$ 与 $\Theta(S_\beta)$ 混同，需要立刻指出。D 的判据 D1 只在 $W=S_\beta$ 上要 $\Theta(S_\beta)\le\nu$，不适用任何现成的 $X_\alpha$ 界（$S_\beta$ 不是 $X_\alpha$，也不是其幂集）。
- 文献（BKW/Goldberg/ZFC 测度论）没有为 $S_\beta$ 提供 Hartogs 上界；这是项目内部的新命题（G-9），属于“可尝试证明/构造反例”的真缺口。

### A.5　与本项目假设的潜在冲突（清单）

| 项目若这样用 | 冲突/风险 | 处理建议 |
|---|---|---|
| 把 $j$ 或 $Q_i$ 当成纯 ZF 可定义对象/参数 | 与 Suzuki 1999、Goldberg–Schlutzenberg Thm 1.1 冲突 | 始终在 $\mathsf{ZF}(j)$ 内用类符号；不要写“$j$ 可由参数定义” |
| 用 $V=\mathrm{HOD}$ 或 HOD 猜想排除 $j$ | HOD 猜想未证；若真成立（加真类 extendible）反而排除 Reinhardt | 只能作为“额外假设下的条件结论”，不能用于当前 ZF(j) |
| 把 Berkeley/super Reinhardt/total Reinhardt 的性质用于单个 $j$ | 这些是更强假设，不由单个 $j$ 推出 | 只用 Goldberg–Schlutzenberg Thm 6.1 的 rank-Berkeley 后果（且 $\operatorname{crit}<\delta$） |
| 引用 McCallum v2 或 hzyhhzy 仓库作为已证 | v3 已撤回；后者未经同行评审且 rank Berkeley 仍 open | 只作撤回/预印本记录，不作定理 |
| 假设 DC 或使用 AC 证明“ZF(j) 矛盾” | 项目不假设选择；DC 下也未知 Reinhardt 不存在 | 每步标注是否使用选择；全部表显示未用 |
| 把 ZFC Mitchell 序定理搬到 $\triangleleft_h$ | ZF 无 Łoś/超幂；即使 ZFC 也非线性 | 只用 No-Berkeley 引理 2/3；$L1$ 保持未决 |
| 声称 $\Theta(V_h)\le h$ 或直接用 $\Theta(V_h)$ 估 $S_\beta$ | ZF 中 $\Theta(V_h)\ge h^+$；$S_\beta$ 无现成界 | 只用已证的 $\Theta(V_\xi)<h$（$\xi<h$）与 $\Theta(X_\alpha)<\delta$；把 $\Theta(S_\beta)$ 列为 G-9 |
| 把 $Q_i$ 的高处固定性当作“$j(h)=h$” | $Q_i(\alpha)=\alpha$ 对 $\alpha<\Gamma$ 成立不等于 $j(\alpha)=\alpha$ | 区分 $Q_i(h)=h$（已证）与 $j(h)=h$（CM-1 待 AC-1 复核） |
| 引用“ZF 已排除 Berkeley”类未审结论 | 预印本/新闻稿，非同行评审 | 只能在“预印本声称”栏列出，并注明 rank Berkeley open |

---

## 附录 B　纯排版与记号瑕疵补丁清单（本次不直接改原文）

> 以下“位置”均指本轮读取时的当前磁盘版本（`TestChain.md` mtime 21:30；`SeparatorLimits.md` mtime 21:41）。**本清单只提出，不改原文**。标“纯排版”的条目可低风险直接修；标“措辞/记号”的请 GPT 或 Gemini 复核后改；标“内容修正”的需先定稿。

| # | 位置 | 现状（引用） | 建议补丁 | 性质 |
|---|---|---|---|---|
| P1 | `01_主线/TestChain.md:109` | 行尾字面 `\n`（字节 5C 6E）：“## 固定性审计注记（第十四轮已撤回，保留历史）\n” | 删去行尾字面 `\n` | 纯排版 |
| P2 | `01_主线/TestChain.md:121` | `$$\\forall\alpha<\Gamma\ \exists N\ \\forall i\ge N\quad Q_i(\alpha)=\alpha.$$`（双反斜杠） | 改 `\forall`、`\exists`、`\forall` 为单反斜杠 | 纯排版（LaTeX） |
| P3 | `02_覆盖与正规理想分支/SeparatorLimits.md` §5 (L116) | 当前已写“对包含全部尾段的 $D\in\mathcal W_h$，在良序 $h^h/D$ 中……”且说明 $\mathcal W_h$ 采 No-Berkeley 定义（**work/13 指出的缺 $D\in\mathcal W_h$ 已落实**） | 不必再补 $D\in\mathcal W_h$；建议把弱正规/退缩/无界写成公式：$\{\xi:g(\xi)<\xi\}\in N$、$\forall\gamma<h\ \{\xi:g(\xi)>\gamma\}\in N$、$\exists\gamma<h\ \{\xi:g(\xi)<\gamma\}\in N$ | 定义补全 |
| P4 | `02_覆盖与正规理想分支/CofinalityMerge.md:9` | “第一处无界外移的定义只用 $\delta$ 及纯集合语言，所以 $j(h)=h$，从而 $j(\nu)=\nu$。” | 加注“（见 AdaptiveCover §2 一阶可定义性；待子任务 I 复核）”或改成引用式；区分 $Q_i(h)=h$（第14轮）与 $j(h)=h$ | 措辞/出处 |
| P5 | `01_主线/AdaptiveCover.md:30` | “显然 $h>\delta$。” | 换成一句证明（若 $h\le\delta$ 则与合格图临界点 $<\delta$ 的 $q(h)$ 无界矛盾）；项目 §0 禁“显然” | 措辞 |
| P6 | 全局 | $\triangleleft_h$ 与 `\lhd_h` 混用（canonical 多处 `\lhd`；work/ 用 `\triangleleft_h`） | 统一采用上游符号（建议 `\triangleleft_h`），或在记号表声明二者同义 | 记号统一（低优先） |
| P7 | 全局 | $\operatorname{cf}^Vh$、$\operatorname{cf}^{V}\chi$、$\operatorname{cf}^{V}(h)$、$\operatorname{cf}^{\mathrm{HOD}}$ 排版混用 | 统一为 $\operatorname{cf}^{V}(h)$ 形式或统一省括号，并在记号表注明 | 记号统一（低优先） |
| P8 | `02_覆盖与正规理想分支/SeparatorLimits.md:140` | 末句仍写“若能对 BK 中某一对候选给出任意分离集合，使其 $m_A$ 在一个弱正规超滤子的大集上严格退缩，就能排除该原子情形。当前没有把这一充分条件当成已证结论。” | **已证假（对 BK 匹配对的分离集合）**：改为“由 ds_B 定理 5.1，严格退缩 $\iff A\in\mathcal B_*$；BK 匹配对分离集合 $A\notin\mathcal B_*$（推论 5.2），故该条件为假；真正缺口是直接构造 $\mathcal B_*$ 分离集或 $(\mathrm{CW}_\alpha)$” | 内容修正（需 GPT 授权） |
| P9 | `02_覆盖与正规理想分支/FixedTests.md:5` | “仍在 $\mathsf{ZF}(j)$ 中，$h,\delta,\kappa$ 如[第三轮]。”未重述 $\delta$ | 可在首段补 $\delta=\sup_n j^n(\kappa)$（便于单独阅读）；非必要 | 记号补全（可选） |
| P10 | `01_主线/AdaptiveCover.md:28–38` | “合格图”“$q(h)$”等定义只在文中出现 | 可在 §2 开头加一行记号表：$q$ 为合格图的集合、$q(h)$ 为值域上界；非必要 | 记号补全（可选） |
| P11 | `01_主线/LimitOrder.md:61–65` | 使用“对任意更高的 $\Gamma'$，相应序列限制到 $V_\Gamma$ 就得到原序列，因为 $j^i(\Gamma)=\Gamma$” | 可加“由 $j(\Gamma)=\Gamma$ 归纳得 $j^i(\Gamma)=\Gamma$”；非必要 | 记号补全（可选） |
| P12 | `work/04_dependency.md` 全篇 | 已过期（第十三轮视角） | 在文件顶部加“已被 `work/ds_J_dependency_v2.md` 取代”的指针；本报告不改它 | 导航（建议） |

---

## 附录 C　核验方式、文件与限制

- 核验方式：逐篇读取 31 篇 canonical 文档（`01_主线/` 8 篇、`02_覆盖与正规理想分支/` 15 篇、`03_辅助/` 8 篇），逐条抽取定理/引理/节与行号，按 §3.0 口径赋主类/兼类；读取 `STATUS.md`、`HANDOFF.md`、`README.md`、`PROJECT_MAP.md`、`work/04_dependency.md`、`work/05_literature.md`、`work/11_deepseek_summary.md`、`work/12_BK_BC_BP_audit.md`、`work/13_weak_normal_BP_audit.md`、`work/14_fibre_projection_boundary.md`、`work/15_deepseek_merge.md`、`work/16_new_conversation_handoff.md`、`work/17_gpt_independent_cw_alpha.md`、`work/18_deepseek_side_tasks.md`，以及 ds_A/B/C/D/E 报告的定理/结论段。
- 本报告未重证任何集合论结论，未改任何 canonical 文档，未重跑 Lean，未解析 PDF。
- 本报告的唯一写入文件：`work/ds_J_dependency_v2.md`。
- 若发现本表行号/分类有误，以 canonical 原文为准，并请 Gemini 复核后统一修订；不要把本表当作证明本身。

（完）
