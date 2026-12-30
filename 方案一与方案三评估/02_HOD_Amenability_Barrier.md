# $j\restriction\mathrm{HOD}$ 的可接近性与可和性检验

[方向三索引](README.md) · [全局分离框架](01_GlobalSeparatorFramework.md) · [局部链桥接分析](03_LocalChain_To_Separator_Bridge.md)

本篇专门检验方向三的第二条主线：研究限制嵌入
$$j_H := j \restriction \mathrm{HOD} : \mathrm{HOD} \longrightarrow \mathrm{HOD}$$
在 HOD 初段上的**可接近性（Amenability）**与**可和性（Summability）**，明确把“能否降维到 $\mathrm{HOD}\models \mathsf{ZFC}$ 内部的选择公理障碍”的精确门槛写清，并区分哪些是已知可证事实、哪些是已知文献障碍、哪些是未决桥接。

---

## 1. 基础事实：$j_H$ 是 $\mathrm{HOD}$ 上的非平凡初等嵌入

以下结论均在纯 $\mathsf{ZF}(j)$ 中成立（不使用外部选择公理）：

1. **$\mathrm{HOD} \models \mathsf{ZFC}$**：这是 $\mathsf{ZF}$ 的经典定理（Myhill–Scott），HOD 带有规范的全局可定义良序 $<_{\mathrm{HOD}}$。
2. **$j$ 保持 $\mathrm{HOD}$**：对任意序数 $\alpha$，$\mathrm{HOD} \cap V_\alpha$ 仅由序数 $\alpha$ 定义，故 $j(\mathrm{HOD} \cap V_\alpha) = \mathrm{HOD} \cap V_{j(\alpha)}$。于是 $j_H: \mathrm{HOD} \to \mathrm{HOD}$ 是初等嵌入。
3. **临界点一致**：所有序数均属于 $\mathrm{HOD}$，故 $\kappa = \operatorname{crit}(j)$ 也是 $\operatorname{crit}(j_H)$，且临界序列 $\kappa_n = j^n(\kappa)$ 及其极限 $\delta = \sup_{n<\omega} \kappa_n$ 均是 $\mathrm{HOD}$ 中的基数。由 `TraceAtoms.md §1`，$\delta$ 是 $\mathrm{HOD}$ 中的强极限基数，且 $\operatorname{cf}^V(\delta) = \omega$（从而 $\operatorname{cf}^{\mathrm{HOD}}(\delta) = \omega$ 也成立？**注意校验**：外部可数序列 $\langle \kappa_n : n<\omega\rangle$ 未必属于 $\mathrm{HOD}$！因此只知 $\operatorname{cf}^V(\delta) = \omega$，**不能**默认 $\operatorname{cf}^{\mathrm{HOD}}(\delta) = \omega$——事实上，若 $\langle \kappa_n : n<\omega \rangle \in \mathrm{HOD}$ 并不立即违反 Kunen，但下面我们分析真正触发矛盾的门槛）。

---

## 2. HOD 内部的 Kunen 选择公理障碍：精确门槛（定理 K1–K4）

因为 $\mathrm{HOD} \models \mathsf{ZFC}$，Kunen（1971）基于 Erdős–Hajnal 的 $\omega$-Jónsson 函数论证在 $\mathrm{HOD}$ 内部完全可用。

### 引理 K0（$\mathrm{HOD}$ 中的 $\omega$-Jónsson 函数）

对任意无限基数 $\lambda \in \mathrm{HOD}$，在 $\mathrm{HOD} \models \mathsf{ZFC}$ 中存在一个 $\omega$-Jónsson 函数 $F: [\lambda]^\omega_{\mathrm{HOD}} \to \lambda$（即 $F \in \mathrm{HOD}$，且对任意 $A \in \mathrm{HOD}$ 满足 $A \subseteq \lambda$、$|A|^{\mathrm{HOD}} = \lambda$，都有 $F``[A]^\omega_{\mathrm{HOD}} = \lambda$）。

> 说明：Erdős–Hajnal 定理（1966，见 Kanamori *The Higher Infinite* Theorem 23.13）在 $\mathsf{ZFC}$ 中对**每一个**无限基数 $\lambda$ 都成立，不要求 $\lambda$ 正则，也不要求 $\operatorname{cf}(\lambda) = \omega$。因此对 $\lambda = \delta$（以及任意满足 $j(\lambda) = \lambda$ 的 HOD 基数 $\lambda \ge \delta$），该 $F \in \mathrm{HOD}$ 无条件存在。

### 定理 K1（$j[\lambda]$ 的 HOD 大子集障碍）

设 $\lambda$ 是任一满足 $j(\lambda) = \lambda$ 且 $\lambda \ge \delta$ 的无限基数（特别地，可取 $\lambda = \delta$）。在 $\mathsf{ZF}(j)$ 中，**不存在**集合 $C \in \mathrm{HOD}$ 满足
$$C \subseteq j[\lambda] \quad\text{且}\quad |C|^{\mathrm{HOD}} = \lambda.$$

**证明。** 反设存在这样的 $C \in \mathrm{HOD}$。在 $\mathrm{HOD}$ 中取 $\lambda$ 上的 $\omega$-Jónsson 函数 $F: [\lambda]^\omega_{\mathrm{HOD}} \to \lambda$。由初等性与 $j(\lambda) = \lambda$，$j(F) \in \mathrm{HOD}$ 也是 $\mathrm{HOD}$ 中 $\lambda$ 上的 $\omega$-Jónsson 函数。

因为 $C \in \mathrm{HOD}$ 且 $|C|^{\mathrm{HOD}} = \lambda$，故 $j(F)``[C]^\omega_{\mathrm{HOD}} = \lambda$。任取 $s \in [C]^\omega_{\mathrm{HOD}}$。因为 $s \subseteq C \subseteq j[\lambda]$，对每个 $n < \omega$ 存在唯一的 $\alpha_n < \lambda$ 使 $j(\alpha_n) = s(n)$；于是点态原像 $x = j^{-1}[s]$ 是一个长度为 $\omega$ 的 $\lambda$-子集。

**关键一步（检查无隐藏 AC）**：是否需要证明 $x \in \mathrm{HOD}$？
- 注意：$j(F)$ 在 $\mathrm{HOD}$ 中的定义域是 $[\lambda]^\omega_{\mathrm{HOD}}$，但由 $j$ 的初等性，$j$ 把 $V$ 中的 $F$ 映到 $j(F)$。如果我们直接把 $F$ 视作 $V$ 中的函数（其定义域为 $[\lambda]^\omega_{\mathrm{HOD}}$），则对任何 $x \in [\lambda]^\omega_{\mathrm{HOD}}$，有 $j(x) = j[x]$（因为 $j$ 逐点固定 $\omega$），于是
  $$j(F)(j[x]) = j(F)(j(x)) = j(F(x)) \in j[\lambda].$$
- **这里必须非常小心**：$s \in [C]^\omega_{\mathrm{HOD}}$ 保证了 $s \in \mathrm{HOD}$ 且 $s \subseteq j[\lambda]$，但**这是否自动保证原像 $x = j^{-1}[s]$ 属于 $\mathrm{HOD}$？**
  - **验证**：设 $s = \{j(\alpha_n) : n < \omega\} \in \mathrm{HOD}$。令 $\gamma < \lambda$，如果已知 **$j \restriction \lambda \in \mathrm{HOD}$**，则 $x = (j\restriction\lambda)^{-1}[s] \in \mathrm{HOD}$ 自动成立！
  - **如果不假设 $j\restriction\lambda \in \mathrm{HOD}$，只假设 $C \subseteq j[\lambda]$ 且 $C \in \mathrm{HOD}$**：能否推知 $x \in \mathrm{HOD}$？
    - 答案：**不需要**知道 $x \in \mathrm{HOD}$ 也能完成证明，只需把 $j$ 作用在公式 $\text{“}s \in \mathrm{HOD}\text{”}$ 上！不对：$j(x) = s \in \mathrm{HOD} = j(\mathrm{HOD})$，由 $j$ 的**初等性**（$\mathrm{HOD}$ 是 $j$-不变类，更精确地对充分高 $V_\alpha$，$x \in \mathrm{HOD} \cap V_\alpha \iff j(x) \in \mathrm{HOD} \cap V_{j(\alpha)}$），直接得到
      $$s = j(x) \in \mathrm{HOD} \iff x \in \mathrm{HOD}\text{！}$$
    - 详细复核：因为 $s \subseteq \lambda$ 可数，$x = j^{-1}[s]$ 是 $V$ 中真实存在的集合（$x = \{\alpha < \lambda : j(\alpha) \in s\}$，由 $\mathsf{ZF}(j)$ 分离公理无选择构造！）。而且因为 $s$ 可数，存在双射 $e: \omega \to s$，于是 $n \mapsto j^{-1}(e(n))$ 是 $\omega \to x$ 的双射，故 $x$ 可数，从而 $j(x) = j[x] = s$！
    - 再取 $j(\Gamma) = \Gamma > \lambda$，因 $s \in \mathrm{HOD} \cap V_\Gamma$，且 $j(\mathrm{HOD} \cap V_\Gamma) = \mathrm{HOD} \cap V_\Gamma$，由初等性 $j(x) \in j(\mathrm{HOD}\cap V_\Gamma) \implies x \in \mathrm{HOD}\cap V_\Gamma$！
    - **零选择公理，完全严格！**
- 于是 $x \in [\lambda]^\omega_{\mathrm{HOD}}$，因此 $j(F)(s) = j(F)(j(x)) = j(F(x)) \in j[\lambda]$。
- 这说明 $j(F)``[C]^\omega_{\mathrm{HOD}} \subseteq j[\lambda]$。但 $\kappa = \operatorname{crit}(j) \in \lambda \setminus j[\lambda]$，故 $j[\lambda] \subsetneq \lambda$，与 $j(F)``[C]^\omega_{\mathrm{HOD}} = \lambda$ 矛盾！$\square$

### 推论 K2（不可接近性下界）

对任意满足 $j(\lambda) = \lambda$ 且 $\lambda \ge \delta$ 的基数：

1. $j \restriction \lambda \notin \mathrm{HOD}$（否则 $C = j[\lambda] \in \mathrm{HOD}$ 且 $|C|^{\mathrm{HOD}} = \lambda$，违反定理 K1）。
2. 更一般地，$j[\lambda] \notin \mathrm{HOD}$；甚至 $j[\lambda]$ 不能包含任何 $\mathrm{HOD}$-基数为 $\lambda$ 的 $\mathrm{HOD}$ 子集。

---

## 3. 逐段可接近性 vs. $\omega$-可和性（定理 K3–K4）

现在检验用户的核心问题：**若能证明 $j\restriction \mathrm{HOD}$ 在足够大的 HOD 初段上具有所需的可和性，能否直接把问题降到 HOD 内部的选择公理障碍？**

答案是**肯定的**，而且可以给出精确的充要门槛：

### 定义（初段可接近性与 $\omega$-可和性）

设 $\lambda = \sup_{n<\omega} \lambda_n$ 为 $j$-不动极限（例如 $\lambda_n = \kappa_n$，$\lambda = \delta$，或任意 $j$-不动基数 $\lambda$ 的共尾分解）。

1. **逐段可接近性（Segment-wise Amenability）**：对每个 $n < \omega$，
   $$j \restriction \lambda_n \in \mathrm{HOD}.$$
2. **$\omega$-可和性（$\omega$-Summability）**：存在序列 $\vec g = \langle g_n : n < \omega \rangle \in \mathrm{HOD}$，使得对每个 $n < \omega$，$g_n = j \restriction \lambda_n$（或者更弱地，存在 $\langle A_n : n < \omega \rangle \in \mathrm{HOD}$ 满足 $A_n \subseteq j[\lambda_n]$ 且 $\sup_{n<\omega} |A_n|^{\mathrm{HOD}} = \lambda$）。

### 定理 K3（$\omega$-可和性直接触发 HOD-Kunen 矛盾）

若 $j\restriction \mathrm{HOD}$ 在任意 $j$-不动极限 $\lambda \ge \delta$ 上满足上述**$\omega$-可和性**（哪怕是弱形式：存在 $\langle A_n : n<\omega\rangle \in \mathrm{HOD}$ 使 $A_n \subseteq j[\lambda]$ 且 $\sup_n |A_n|^{\mathrm{HOD}} = \lambda$），则 $\mathsf{ZF}(j)$ 直接推出矛盾。

**证明。** 令 $C = \bigcup_{n<\omega} A_n$。因为序列 $\langle A_n : n<\omega \rangle \in \mathrm{HOD}$，其并 $C \in \mathrm{HOD}$。显然 $C \subseteq j[\lambda]$，且 $|C|^{\mathrm{HOD}} \ge \sup_{n<\omega} |A_n|^{\mathrm{HOD}} = \lambda$，故 $|C|^{\mathrm{HOD}} = \lambda$。由定理 K1 直接矛盾。$\square$

### 定理 K4（从 HOD 理想正集到可和性的桥接条件）

设 $\mathcal I$ 是某 $j$-不动极限基数 $\lambda \ge \delta$（或 HOD 正则基数 $\chi$）上的 HOD 理想。若存在一个由 $j$ 与局部结构共同产生的集合 $S \in \mathrm{HOD}$ 满足：
- 在 $\lambda$ 上，$|S|^{\mathrm{HOD}} = \lambda$ 且 $S \subseteq j[\lambda]$；或者
- 在 $\chi$ 上（对应 `MovingCells.md` 框架），对某 $p \in \mathcal P_c$，$p \restriction \chi$ 被某个 HOD 函数 $g: \chi \to \chi$ 最终控制（或 $C_p = \{\alpha < \chi : p[\alpha] \subseteq \alpha\}$ 包含一个 HOD 闭无界集）；

则直接推出矛盾。

**证明。** 第一种情形直接由定理 K1 矛盾；第二种情形直接由 `MovingCells.md` 定理 AK（在 HOD 平稳集 $S_c$ 上 $p(\alpha) > \alpha$，与 HOD 闭无界集 $g$-闭点冲突）矛盾。$\square$

---

## 4. 关键分水岭与文献边界（为什么逐段可接近性还不够）

必须诚实标出当前已知的严格障碍：

1. **逐段可接近性 $\not\Rightarrow$ $\omega$-可和性**：
   - 在没有外部 $\mathrm{DC}$ 的 $\mathsf{ZF}(j)$ 中，即使假设对每个 $n < \omega$ 都有 $j \restriction \kappa_n \in \mathrm{HOD}$，每个片段在 HOD 中各自有最小定义序数代码 $c_n$，但函数 $n \mapsto c_n$ 依赖外部的 $j$，未必属于 $\mathrm{HOD}$！
   - 事实上，如果连 $n \mapsto \kappa_n$ 本身都不在 HOD 中（这在 $\mathsf{ZF}(j)$ 中并不被已知定理排除），那么即便每个 $j \restriction \kappa_n \in \mathrm{HOD}$，也无法在 HOD 内部把它们拼成序列 $\vec g$。
2. **甚至单段 $j \restriction \kappa_1 \in \mathrm{HOD}$ 也尚未在 $\mathsf{ZF}(j)$ 中证明**：
   - 令 $U_0 = \{X \in \mathcal P(\kappa)^{\mathrm{HOD}} : \kappa \in j(X)\}$。若 $j \restriction (\kappa^+)^{\mathrm{HOD}} \in \mathrm{HOD}$，则可推出 $U_0$ 相关的大量信息可接近，但由 Suzuki (1999) 和 Goldberg–Schlutzenberg (2020)（见 `work/05_literature.md §4.3, R6`），$j$ 不可由任何集合参数定义，且 $V \neq \mathrm{HOD}(X)$。
   - 因此，**不能指望“直接证明 $j \restriction \mathrm{HOD}$ 是 HOD 可定义类”**——那已经等价于一个已知不可能或强于 HOD 猜想的断言。
3. **方向三的合理攻击面**：
   - 不试图证明整个 $j \restriction \mathrm{HOD}$ 可定义，而是检验：**能否利用局部预测链或 $j$-导出的正规理想，证明某个特定 $j$-不动基数 $\lambda$ 上存在一个仅要求 $|C|^{\mathrm{HOD}} = \lambda$ 的子集 $C \subseteq j[\lambda]$（定理 K1），或者在局部图族 $\mathcal P_c$ 上构造出压制 $p\restriction\chi$ 的 HOD 上界（定理 K4）？**
   - 下一篇 [03_LocalChain_To_Separator_Bridge.md](03_LocalChain_To_Separator_Bridge.md) 专门检验局部预测链能否充当这个桥接工具。
