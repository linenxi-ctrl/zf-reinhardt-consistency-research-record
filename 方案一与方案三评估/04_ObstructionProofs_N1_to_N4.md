# 方向三的核心障碍定理（定理 N1–N4）

[方向三索引](README.md) · [最终裁决书](05_FinalVerdict_Direction3.md) · [全局分离框架](01_GlobalSeparatorFramework.md) · [HOD 可接近性检验](02_HOD_Amenability_Barrier.md)

本篇对第一轮遗留的四项未决桥接（`D3-B1`–`D3-B4`）进行深度数学检验，证明四条纯 $\mathsf{ZF}(j)$ 障碍定理（定理 N1–N4），从而从内部彻底判定方向三的可行性。全文不使用外部选择公理。

---

## 1. 定理 N1（HOD 包络塌缩定理：关闭 `D3-B1` 的 HOD 内部替代路线）

在第一轮 `03_LocalChain_To_Separator_Bridge.md §5` 中，曾设想把单张外部图 $p \in \mathcal P_c$ 替换为整族同临界点图 $\mathcal P_c$ 在 HOD 中的极值/包络关系，从而让分离集留在 HOD 内部并直接接入判据 S1/S3。下面证明这一设想在数学上严格不可能。

沿用 `MovingCells.md` 的背景：在可分割分支中，$\chi > h > \delta$ 为 HOD 正则基数，$\mathcal J \subseteq \mathcal P(\chi)^{\mathrm{HOD}}$ 为含 $\mathrm{NS}_\chi^{\mathrm{HOD}}$ 的正规理想，$S_c \in \mathcal J^+$ 为临界点 $c$ 对应的正集，$\mathcal P_c$ 为固定 $\delta, h, \chi, \vec S$ 且临界点恰为 $c$ 的非空 OD 局部嵌入族。记
$$g_{\min}(\xi) := \min\{p(\xi) : p \in \mathcal P_c\} \in \mathrm{HOD},\qquad \eta := \min\bigl\{\xi < \chi : \sup_{p\in\mathcal P_c} p(\xi) = \chi\bigr\} < \chi.$$

> **定理 N1（HOD 包络塌缩定理）.**
> 1. **全称包络为空**：设 $Y = \{\alpha \in S_c : \alpha > \eta \land \forall \xi < \alpha\;(g_{\min}(\xi) < \alpha)\}$。则 $S_c \setminus Y \in \mathcal J$（故 $Y \in \mathcal J^+$），且对每个 $\alpha \in Y$，集合
>    $$\{\xi < \alpha : \forall p \in \mathcal P_c,\; p(\xi) > \alpha\} = \varnothing.$$
>    特别地，不可能用 $\forall p \in \mathcal P_c$ 量化在 $S_c$ 的任何正子集上构造出退缩越界函数。
> 2. **存在包络塌缩**：设 $\Phi(\xi, \alpha)$ 是任意属于 $\mathrm{HOD}$ 的二元关系（$\Phi \subseteq \chi \times \chi$），满足对某正子集 $Z \subseteq S_c$（$Z \in \mathcal J^+$）上的每个 $\alpha \in Z$，存在 $\xi < \alpha$ 使 $\Phi(\xi, \alpha)$ 成立，且 $\Phi(\xi, \alpha) \implies \exists p \in \mathcal P_c,\; p(\xi) > \alpha$。则退缩函数
>    $$r_\Phi(\alpha) := \min\{\xi < \alpha : \Phi(\xi, \alpha)\}$$
>    属于 $\mathrm{HOD}$，必在某正子集 $Z' \subseteq Z$ 上取常数 $\xi_0 \ge \eta$，从而**绝不可能**满足判据 S3 的无界退缩条件（初段原像全为零集）。

**证明。**
1. 因 $g_{\min} : \chi \to \chi$ 属于 $\mathrm{HOD}$ 且 $\chi$ 在 $\mathrm{HOD}$ 中正则，$g_{\min}$ 的闭点集 $C(g_{\min}) = \{\alpha < \chi : g_{\min}[\alpha] \subseteq \alpha\}$ 是 $\mathrm{HOD}$ 中的闭无界集。故 $S_c \setminus Y \subseteq (\eta + 1) \cup (\chi \setminus C(g_{\min})) \in \mathrm{NS}_\chi^{\mathrm{HOD}} \subseteq \mathcal J$。对任意 $\alpha \in Y$ 和任意 $\xi < \alpha$，由 $g_{\min}(\xi) < \alpha$ 及最小值定义，必存在 $p \in \mathcal P_c$ 满足 $p(\xi) = g_{\min}(\xi) < \alpha$，故 $\neg(\forall p \in \mathcal P_c,\; p(\xi) > \alpha)$。
2. 因 $\Phi \in \mathrm{HOD}$，函数 $r_\Phi : Z \to \chi$ 属于 $\mathrm{HOD}$ 且在 $Z \in \mathcal J^+$ 上严格退缩。由 $\mathcal J$ 在 $\mathrm{HOD}$ 中的正规性，存在 $\xi_0 < \chi$ 使 $Z' := \{\alpha \in Z : r_\Phi(\alpha) = \xi_0\} \in \mathcal J^+$。于是对所有 $\alpha \in Z'$，均存在 $p \in \mathcal P_c$ 使 $p(\xi_0) > \alpha$。因为 $Z'$ 在 $\chi$ 中无界，故 $\sup_{p \in \mathcal P_c} p(\xi_0) = \chi$，由 $\eta$ 的最小性得 $\xi_0 \ge \eta$。同时，初段原像 $\{\alpha \in Z : r_\Phi(\alpha) < \xi_0 + 1\} \supseteq Z' \in \mathcal J^+$，直接破坏 S3 的前提。$\square$

**本质解释**：单图 $p$ 之所以产生初段原像有界的退缩函数 $r_p$，完全依赖单图在 $\operatorname{cf}^V(\alpha) = \omega$ 处的连续性 $p(\alpha) = \sup_{\xi < \alpha} p(\xi)$；对整族 $\mathcal P_c$ 取 $\min$ 会破坏连续性（$\min_p \sup_\xi > \sup_\xi \min_p$），而取 $\sup$ 则在 $\eta$ 处一次性发散到 $\chi$。因此 HOD 内的包络不可能保留 $r_p$ 的退缩分离威力。

---

## 2. 定理 N2（$V$-侧弱正规理想排斥定理：彻底证否 `D3-B1`）

既然无法留在 HOD 内，第一轮曾把 `D3-B1` 归结为：能否把 $\mathcal J$ 扩张为一个 $V$-侧的弱正规理想 $\widetilde{\mathcal I}$（至少覆盖 $r_p$ 的初段原像或 $\mathcal E_k(p)$），同时保持 $S_c \in \widetilde{\mathcal I}^+$？下面证明这**绝对不可能**——甚至不需要 $\operatorname{cf}^V(\chi) > \omega$。

> **定理 N2（$V$-侧弱正规理想排斥定理）.** 设 $\widetilde{\mathcal I}$ 是 $\chi$ 上任意一个 $V$-侧理想，满足以下两条极弱的条件：
> 1. **含所有有界集**：对任意 $\beta < \chi$，任何满足 $A \subseteq \beta$ 的集合 $A \subseteq \chi$ 均属于 $\widetilde{\mathcal I}$；
> 2. **对 $r_p$ 弱正规**：若 $S_c \in \widetilde{\mathcal I}^+$，则对 $V$ 中的退缩函数 $r_p : S_c \to \chi$（$r_p(\alpha) = \min\{\xi < \alpha : p(\xi) > \alpha\}$），存在 $\gamma < \chi$ 使 $\{\alpha \in S_c : r_p(\alpha) < \gamma\} \in \widetilde{\mathcal I}^+$。
>
> 则**必然有 $S_c \in \widetilde{\mathcal I}$**。换言之，不存在任何对 $r_p$ 弱正规的非主 $V$-侧理想能把 $S_c$ 保持在正侧。

**证明。** 反设 $S_c \in \widetilde{\mathcal I}^+$。由 `MovingCells.md §2`，对每个 $\alpha \in S_c$，因 $p(\alpha) > \alpha$ 且 $\operatorname{cf}^V(\alpha) = \omega$，集合 $\{\xi < \alpha : p(\xi) > \alpha\}$ 非空，故 $r_p(\alpha)$ 在 $V$ 中良定义（无需选择公理）且满足 $r_p(\alpha) < \alpha$。

由条件 (2)，存在 $\gamma < \chi$ 使得
$$B_\gamma := \{\alpha \in S_c : r_p(\alpha) < \gamma\} \in \widetilde{\mathcal I}^+.$$
但对任意 $\alpha \in B_\gamma$，取 $\xi = r_p(\alpha) < \gamma$，由 $p$ 的保序性有
$$\alpha < p(\xi) < p(\gamma) < \chi.$$
因此 $B_\gamma \subseteq p(\gamma) < \chi$ 是 $\chi$ 中的有界集。由条件 (1) 得 $B_\gamma \in \widetilde{\mathcal I}$，与 $B_\gamma \in \widetilde{\mathcal I}^+$ 矛盾！故必有 $S_c \in \widetilde{\mathcal I}$。$\square$

**推论（关闭 `D3-B1`）**：
- 若想借判据 S3 从 $S_c$ 与 $r_p$（或等价地从 $\mathcal E_k(p)$ 与 $b_k(v)$）推出矛盾，前提是先有一个使 $S_c \in \widetilde{\mathcal I}^+$ 的 $V$-侧弱正规理想 $\widetilde{\mathcal I}$；但定理 N2 表明，任何 $V$-侧弱正规理想都**直接把 $S_c$ 判为零集**，根本不存在满足前提的 $\widetilde{\mathcal I}$！
- 这就不是“尚未找到扩张构造”，而是**逻辑上无解**：`D3-B1` 被彻底证否。

---

## 3. 定理 N3（初等性同步障碍：揭示 `D3-B2` 与 S1/S2 的循环本质）

现在检验判据 S1/S2 以及 `D3-B2`：能否从 $j$（或尾列 $Q_i$）导出的理想 $\mathcal I$ 中构造一个 $j$-相容集合 $S$，使 $S \in \mathcal I^+$ 而 $j(S) \in \mathcal I$（或 $Q_i(S) \in \mathcal I$）？

> **定理 N3（初等性同步与 HOD 冻结障碍）.**
> 1. **全局 $j$ 同步**：若 $\mathcal I$ 是 $j$-不变理想（$j(\mathcal I) = \mathcal I$），则对**一切**集合 $S \in \operatorname{dom}(\mathcal I)$，在 $\mathsf{ZF}(j)$ 中恒有
>    $$S \in \mathcal I^+ \iff j(S) \in \mathcal I^+.$$
>    因此，“构造 $S$ 使 $S \in \mathcal I^+ \land j(S) \in \mathcal I$”不能由任何与 $\mathsf{ZF}(j)$ 相容的局部构造独立给出，它在逻辑上**等价于**直接反证 $\mathsf{ZF}(j)$。
> 2. **尾列 $Q_i$ 对 HOD 冻结**：设 $j(\Gamma) = \Gamma > \chi + \omega$，$Q_i = j^i(j\restriction V_\Gamma)$。对**任意**固定集合 $S \in \mathrm{HOD} \cap V_\Gamma$（包括 `TraceAtoms.md` 中测度原子分支的任意 HOD 集合 $S \subseteq \chi$），存在 $N < \omega$ 使得
>    $$\forall i \ge N,\quad Q_i(S) = S.$$
>    因而不存在任何 $S \in \mathrm{HOD} \cap V_\Gamma$ 能在充分晚的 $Q_i$ 下落入与自身相反的理想侧。

**证明。** (1) 直接由 $j$ 的初等性。(2) 因 $S \in \mathrm{HOD} \cap V_\Gamma$，存在公式 $\varphi$、反射高度 $\beta < \Gamma$ 与有限个序数参数 $\vec\alpha < \Gamma$，使 $S$ 是 $V_\beta$ 中唯一满足 $\varphi(x, \vec\alpha)$ 的集合。由第十四轮尾列最小反例引理（`TestChain.md` L116–122），存在 $N < \omega$ 使对所有 $i \ge N$，$Q_i$ 同时固定 $\beta$ 与 $\vec\alpha$ 中的每个序数。由 $Q_i$ 的初等性，$Q_i(S)$ 也是 $V_\beta$ 中唯一满足 $\varphi(x, \vec\alpha)$ 的集合，故 $Q_i(S) = S$。$\square$

**对 `D3-B2` 的裁决**：
- 在测度原子分支中，HOD 正规测度 $U$ 只决定 $\mathcal P(\chi)^{\mathrm{HOD}}$ 中的集合。由定理 N3(2)，任何固定 $S \in \mathrm{HOD}$ 在尾列 $Q_i$ 下都被冻结，不可能出现正负错位；而要让 $S \notin \mathrm{HOD}$ 参与 $U$ 的正负判定，必须先把 $U$ 扩张为 $V$-侧理想/滤子，这就直接退回与 `D3-B1` 完全相同的无选择扩张障碍（以及第 12 轮已证实的 $\mathcal B_*$ / $(\mathrm{CW}_\alpha)$ 阻塞）。

---

## 4. 定理 N4（尾列固定性对 $\omega$-可和性的反噬：关闭 `D3-B3` 的局部链路径）

第一轮定理 K1 与 K3 已经证明：如果存在 $C \in \mathrm{HOD}$ 使 $C \subseteq j[\lambda]$ 且 $|C|^{\mathrm{HOD}} = \lambda$（其中 $j(\lambda) = \lambda \ge \delta$），则 $\mathrm{HOD} \models \mathsf{ZFC}$ 中的 $\omega$-Jónsson 函数直接给出 $\mathsf{ZF}(j)$ 矛盾。

现在检验：能否用局部预测链或任何 HOD/OD 构造来产生这样的 $C$（即闭合 `D3-B3`）？

> **定理 N4（局部尾列对 HOD 大集的统一排斥定理）.** 设 $\lambda \ge \delta$ 满足 $j(\lambda) = \lambda$，取 $j(\Gamma) = \Gamma > \lambda + \omega$ 及尾列 $Q_i = j^i(j\restriction V_\Gamma)$。则对**每一个**满足 $|C|^{\mathrm{HOD}} = \lambda$ 的集合 $C \in \mathrm{HOD} \cap \mathcal P(\lambda)$，存在 $N < \omega$ 使得
> $$\forall i \ge N,\quad Q_i(C) = C \quad\text{且}\quad C \not\subseteq Q_i[\lambda].$$

**证明。** 在 $\mathrm{HOD} \models \mathsf{ZFC}$ 中取 $\lambda$ 上的 $\omega$-Jónsson 函数 $F : [\lambda]^\omega_{\mathrm{HOD}} \to \lambda$（引理 K0）。因 $C, F \in \mathrm{HOD} \cap V_\Gamma$ 且 $\lambda < \Gamma$，由定理 N3(2)（尾列最小反例引理），存在 $N < \omega$ 使所有 $i \ge N$ 同时满足
$$Q_i(\lambda) = \lambda,\qquad Q_i(C) = C,\qquad Q_i(F) = F.$$
固定任意 $i \ge N$，令 $\kappa_i = \operatorname{crit}(Q_i) = j^i(\kappa) < \delta \le \lambda$。反设 $C \subseteq Q_i[\lambda]$。
- 因为 $|C|^{\mathrm{HOD}} = \lambda$ 且 $F$ 是 $\mathrm{HOD}$ 中的 $\omega$-Jónsson 函数，存在 $s \in [C]^\omega_{\mathrm{HOD}}$ 使得 $F(s) = \kappa_i$。
- 因 $s \subseteq C \subseteq Q_i[\lambda]$ 且 $s$ 可数，在 $V$ 中取点态原像 $x = Q_i^{-1}[s] \subseteq \lambda$（由分离公理无选择构造），于是 $x$ 可数且 $Q_i(x) = Q_i[x] = s$。
- 因为 $s \in \mathrm{HOD} \cap V_\Gamma$ 且 $Q_i(\mathrm{HOD} \cap V_\Gamma) = \mathrm{HOD} \cap V_\Gamma$，由 $Q_i$ 的初等性得 $x \in \mathrm{HOD} \cap V_\Gamma$，即 $x \in [\lambda]^\omega_{\mathrm{HOD}}$。
- 从而 $\kappa_i = F(s) = Q_i(F)(Q_i(x)) = Q_i(F(x)) \in Q_i[\lambda]$，与 $\kappa_i = \operatorname{crit}(Q_i) \notin Q_i[\lambda]$ 矛盾！故必有 $C \not\subseteq Q_i[\lambda]$。$\square$

**对 `D3-B3` 的深刻含义**：
1. 任何由局部预测链或 OD 规则在 HOD 中构造出的大集 $C$（无论多精巧），在所有充分晚的局部自嵌入 $Q_i$ 眼里都**必然漏出 $Q_i[\lambda]$ 之外**。
2. 这说明局部预测链（以及一切依赖 $Q_i$ 尾列和有限序数参数的 HOD 构造）**结构性地无法区分 $j[\lambda]$ 与 $Q_i[\lambda]$ 的 HOD 覆盖度**：它们在局部自嵌入层面永远无法提供“$C \subseteq j[\lambda]$”的正向证据。
3. 要证明 $j \restriction \mathrm{HOD}$ 在 $\delta$（或更大初段）上具有 $\omega$-可和性，必须引入**超越局部预测链、能直接打破 Suzuki (1999) / BKW (2019) / Schlutzenberg (2020) 不可定义性边界的新全局公理或 HOD 反射定理**；在纯 $\mathsf{ZF}(j)$ 下，这与直接证明 $\mathsf{ZF}(j)$ 不一致完全等价，没有任何降维优势。

---

## 5. 小结

定理 N1–N4 的抽象核心已在 [Direction3_Separator.lean](Direction3_Separator.lean) 中完成 Lean 4.33.1 零警告形式化验证（见 [direction3-separator.log](direction3-separator.log)）。基于这四条障碍定理，我们在 [05_FinalVerdict_Direction3.md](05_FinalVerdict_Direction3.md) 中给出方向三的最终裁决。
