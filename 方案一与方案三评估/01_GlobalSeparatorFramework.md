# 全局分离集合与 $j$-导出正规/弱正规理想框架

[方向三索引](README.md) · [HOD 可接近性检验](02_HOD_Amenability_Barrier.md) · [局部链桥接分析](03_LocalChain_To_Separator_Bridge.md)

本篇建立方向三的数学框架：说明如何从“构造 $H_B=I$”以及“为 BK 候选对寻找 $\mathcal B_*$ 局部截段分离集”转向“在 $j$-导出正规或弱正规理想中构造全局分离集合 $S$”，给出四条精确的矛盾判据（定理 S1–S4），并标明每条判据对参数与理想结构的最低要求。

---

## 1. 为什么切换目标：从局部 $H_B=I$ / $\mathcal B_*$ 到全局分离集 $S$

回顾项目此前两条受阻路线：

1. **主线外壳路线（第 16–27 轮）**：试图找到单条实际行 $B$ 使 $H_B = I$，从而给每条 OD 规则统一最后时限。第二十七轮表明，否定 $H_B = I$ 只产生严格增长的外壳链 $H_B \subsetneq H_C$，目前缺乏迫使该链稳定的全局反射或理想工具。
2. **旧正规理想与测度原子路线（第 8–12 轮）**：在第 8 轮构造了 HOD 中的正规理想 $\mathcal J$ 后，第 10–12 轮把目标缩窄到测度原子分支的局部超滤子代数 $\mathcal B_* = \mathcal P(h)\cap\mathrm{OD}(V_h)$，试图分离一对 BK 候选超滤子 $(P,Q)$。但 `work/15_deepseek_merge.md` 与 `work/ds_B_rank_descent.md` 表明：
   - 对弱正规超滤子 $N$，“$m_A$ 在 $N$-大集上严格退缩”与 $A\in\mathcal B_*$ 完全等价；
   - 由于 $P\cap\mathcal B_* = Q\cap\mathcal B_*$，任何能区分 $(P,Q)$ 的 $A$ 都落在 $\mathcal B_*$ 之外，且 $(\mathrm{CW}_\alpha)$ 与 $L1$ 求和表示均无现成来源。

**方向三的转向**：不再要求在 $h$ 上用固定低参数分离两个不同的局部超滤子，而是直接把**非平凡嵌入 $j$（或尾迭代 $Q_i$、移动图族 $\mathcal P_c$）本身作为分离器**。具体而言，设 $\mathcal I$ 是由 $j$ 或其诱导结构在某基数/集合 $X$ 上定义的真理想（正规、弱正规或 $j$-相容理想），目标是构造一个全局集合 $S \subseteq X$，使其在“原像侧”与“嵌入像/投影侧”落入理想的正负两侧。

---

## 2. 四条全局分离矛盾判据（纯 $\mathsf{ZF}(j)$ 抽象层）

以下设 $j: V \to V$ 为非平凡类初等嵌入，$\kappa = \operatorname{crit}(j)$，$\delta = \sup_{n<\omega} j^n(\kappa)$。凡使用尾列 $Q_i = j^i(j\restriction V_\Gamma)$ 时，均按第十四轮勘误口径取 $j(\Gamma) = \Gamma$ 且 $\Gamma$ 充分高，满足 $Q_i(j^i(x)) = j^{i+1}(x)$ 以及 $\forall \alpha < \Gamma\;\exists N\;\forall i \ge N\; Q_i(\alpha) = \alpha$。

### 判据 S1（$j$-不变理想上的直接正负分离）

设 $X$ 与真理想 $\mathcal I \subseteq \mathcal P(X)$（或 $\mathcal I \subseteq \mathcal A \subseteq \mathcal P(X)$，其中 $\mathcal A$ 为 $j$-闭子代数）满足 $j(X) = X$ 且 $j(\mathcal I) = \mathcal I$（从而 $j(\mathcal A) = \mathcal A$）。

> **定理 S1.** 若存在 $S \in \mathcal A$ 使得
> $$S \in \mathcal I^+ \quad\text{且}\quad j(S) \in \mathcal I,$$
> 则直接推出矛盾。

**证明。** 由 $j$ 的初等性，$S \in \mathcal I^+ \iff S \in \mathcal A \setminus \mathcal I \iff j(S) \in j(\mathcal A) \setminus j(\mathcal I) = \mathcal A \setminus \mathcal I = \mathcal I^+$，与 $j(S) \in \mathcal I$ 矛盾。$\square$

**关键说明（与 $Q_i$ 尾列的区别）**：
- 若改用局部自嵌入 $p: V_R \to V_R$ 满足 $p(X)=X$ 与 $p(\mathcal I)=\mathcal I$，只要 $S \in V_R \cap \mathcal A$，同一证明给出 $S \in \mathcal I^+ \land p(S) \in \mathcal I \implies \bot$。
- **重要边界**：如果 $\mathcal A = \mathcal P(X)^{\mathrm{HOD}}$，那么任何固定的 $S \in \mathcal A$ 都由有限个序数参数定义，因此对充分晚的尾列图 $Q_i$ 必有 $Q_i(S) = S$，不可能同时出现 $S \in \mathcal I^+$ 与 $Q_i(S) \in \mathcal I$。因此，判据 S1 要发挥威力，只有两种非平凡途径：
  1. **直接用全局 $j$**（此时即使 $S \in \mathrm{HOD}$，只要 $S$ 的定义序数参数不被 $j$ 固定，$j(S)$ 可以不同于 $S$，前提是 $\mathcal I$ 本身仅由 $j$-不动参数定义，使 $j(\mathcal I)=\mathcal I$）；
  2. **让 $S$ 处于 $\mathrm{HOD}$ 之外**（$S \in V \setminus \mathrm{HOD}$，故即使 $Q_i$ 固定了 $\mathcal I$ 的全部序数参数，$Q_i(S)$ 仍可与 $S$ 不同；此时 $\mathcal I$ 必须是定义在 $V$ 或某个扩充代数 $\mathcal A \supsetneq \mathcal P(X)^{\mathrm{HOD}}$ 上的理想）。

---

### 判据 S2（前推/投影相容理想上的分离）

很多情况下，$j$ 并不把 $X$ 映回自身，或者我们只能比较 $S$ 与其像在某个投影 $\pi: j(X) \to X$（或限制 $j(S)\cap X$）下的位置。

> **定理 S2.** 设 $\mathcal I \subseteq \mathcal A \subseteq \mathcal P(X)$ 为真理想，给定映射（或像操作）$\Pi: \mathcal A \to \mathcal A$，若满足**正性保持条件**：
> $$\forall A \in \mathcal A,\quad A \in \mathcal I^+ \implies \Pi(A) \in \mathcal I^+,$$
> 则不存在 $S \in \mathcal A$ 使 $S \in \mathcal I^+$ 且 $\Pi(S) \in \mathcal I$。特别地，若 $\Pi(S) = \pi^{-1}[j(S)]$ 或 $\Pi(S) = j(S) \cap X$，且已知其保持 $\mathcal I$-正性，则任何满足 $S \in \mathcal I^+$ 与 $\Pi(S) \in \mathcal I$ 的集合 $S$ 立即导致矛盾。

**典型应用场景**：
- 在 $j$-导出的正规超滤子 $U_j = \{A \subseteq \kappa : \kappa \in j(A)\}$ 或高阶推广 $\mathcal U = \{A \subseteq \mathcal P_\kappa(\lambda) : j[\lambda] \in j(A)\}$ 中，正性由单个点（如 $\kappa$ 或 $j[\lambda]$）是否落入 $j(S)$ 决定。
- 若能构造 $S \subseteq \mathcal P(X)$ 使得 $S$ 在某弱正规理想 $\mathcal I$ 下为正，且该理想的扩张包含对偶滤子 $\mathcal F_j$（从而正集必与某类 $j$-点相交），而同时由局部预测链迫使 $j(S)$ 避开对应的 $j$-点，便触发 S2。

---

### 判据 S3（弱正规理想上的无界退缩分离）

设 $\lambda$ 为正则（或 $\mathcal I$-正则）序数，$\mathcal I$ 是 $\lambda$ 上的真理想。称 $\mathcal I$ 为**弱正规理想**，是指：对任何正集 $S \in \mathcal I^+$ 及任意在 $S$ 上退缩的函数 $f: S \to \lambda$（即 $\forall \alpha \in S,\; f(\alpha) < \alpha$），存在界 $\gamma < \lambda$ 使得
$$\{\alpha \in S : f(\alpha) < \gamma\} \in \mathcal I^+.$$
（注意：这比 Fodor 正规性更弱，不要求某单点纤维 $f^{-1}\{\xi\}$ 为正，只要求某个初段原像 $f^{-1}[\gamma]$ 为正；若 $\mathcal I$ 还是 $\lambda$-完备的，则弱正规等价于正规。）

> **定理 S3.** 设 $\mathcal I$ 为 $\lambda$ 上的弱正规理想（范围覆盖 $\mathcal A$）。若存在 $S \in \mathcal I^+$ 与函数 $f: S \to \lambda$（满足所有初段原像 $f^{-1}[\gamma] \in \mathcal A$），使得：
> 1. 对所有 $\alpha \in S$，$f(\alpha) < \alpha$（或除去一个 $\mathcal I$-零集外退缩）；
> 2. 对每个 $\gamma < \lambda$，$\{\alpha \in S : f(\alpha) < \gamma\} \in \mathcal I$；
>
> 则直接推出矛盾。

**与第 9 轮 `MovingCells.md` 的精确对照**：
- 在 `MovingCells.md §2` 中，对任意 $p \in \mathcal P_c$ 与 $\alpha \in S_c$，外部回退函数
  $$r_p(\alpha) = \min\{\xi < \alpha : p(\xi) > \alpha\}$$
  满足对每个 $\gamma < \chi$，$r_p^{-1}[\gamma] \subseteq p(\gamma) < \chi$（有界集！）。
- 有界集在任何非主正规理想中均为零集。因此 $r_p$ 满足条件 (1) 与 (2)。
- 它之所以没有立刻矛盾，**唯一原因**是 $r_p$ 的定义依赖外部图 $p$，因此其初段原像 $r_p^{-1}[\gamma]$ 虽然有界（故属于 HOD！），但 $r_p$ 本身不在 HOD 中，所以不能对 $\mathcal J \subseteq \mathcal P(\chi)^{\mathrm{HOD}}$ 应用 HOD 内的弱正规性！
- **这指明了 S3 的精确发力点**：要么把理想 $\mathcal J$ 扩张到包含 $r_p$（或局部预测链导出退缩函数）的 $V$-侧弱正规理想 $\widetilde{\mathcal J}$；要么把 $r_p$ 替换为某个在 $S$ 上可由 HOD/允许代数统一逼近的退缩函数。

---

### 判据 S4（跨模型正负错位归约：HOD 正集 vs. $V$ 负集）

将上述观察一般化，我们得到“理想桥接”的精确诊断定理：

> **定理 S4.** 设 $\mathcal J_{\mathrm{HOD}} \subseteq \mathcal P(\chi)^{\mathrm{HOD}}$ 为 HOD 中的真理想，$\mathcal I_V \subseteq \mathcal P(\chi)^V$ 为 $V$ 中的真理想。若存在 $S \in \mathcal P(\chi)^{\mathrm{HOD}}$ 满足
> $$S \in \mathcal J_{\mathrm{HOD}}^+ \quad\text{且}\quad S \in \mathcal I_V,$$
> 则必然发生以下二者之一：
> 1. $\mathcal I_V \cap \mathrm{HOD} \not\subseteq \mathcal J_{\mathrm{HOD}}$（特别地，若 $\mathcal I_V = \mathrm{NS}_\chi^V$ 而 $\mathcal J_{\mathrm{HOD}} \supseteq \mathrm{NS}_\chi^{\mathrm{HOD}}$，则存在 $V$-club $C \subseteq \chi$ 不包含任何 HOD-club）；
> 2. 否则，若能证明存在与 $S$ 相关的 $\mathcal I_V$-见证（例如 $C \subseteq \chi \setminus S$）可被某 HOD 闭无界集或 $\mathcal J_{\mathrm{HOD}}$-对偶滤子成员包含，则立即矛盾。

**诊断意义**：在 `MovingCells.md §2`（假设 $\operatorname{cf}^V \chi > \omega$）中，我们已经无条件拥有这样一个集合 $S = S_c$：它在 $\mathcal J_{\mathrm{HOD}}$ 中为正，却避开 $V$-club $C_p = \{\alpha < \chi : p[\alpha] \subseteq \alpha\}$。这并不直接矛盾，但它把问题精确刻画为：**$C_p$（从而 $p \restriction \chi$）与 HOD 的不可接近性**。这自然引出下一篇对 $j\restriction\mathrm{HOD}$ 可接近性与可和性的系统检验。

---

## 3. 本篇结论与未决边界

1. 判据 S1–S4 在纯 $\mathsf{ZF}(j)$ 中完全成立，其抽象逻辑形式已在 [Direction3_Separator.lean](Direction3_Separator.lean) 中形式化验证。
2. 判据 S1–S4 本身**不**自动产出 $\mathsf{ZF}(j)$ 矛盾；要实例化它们，必须跨过“HOD 侧理想 $\mathcal J$ 与 $V$ 侧嵌入 $j, p$ 之间的可定义性/可接近性鸿沟”，详见 [02_HOD_Amenability_Barrier.md](02_HOD_Amenability_Barrier.md) 与 [03_LocalChain_To_Separator_Bridge.md](03_LocalChain_To_Separator_Bridge.md)。
