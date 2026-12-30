# 局部预测链作为构造全局分离集合的工具：三条候选路线与未决桥接

[方向三索引](README.md) · [全局分离框架](01_GlobalSeparatorFramework.md) · [HOD 可接近性检验](02_HOD_Amenability_Barrier.md)

本篇把项目已有的局部预测链工具（第 8–9 轮命中极限 $A(v)$ 与 HOD 正规理想 $\mathcal J$、第 9 轮移动分量 $S_c$、第 21–27 轮首次移动位置 $N(u_n)$ 与轨道步数差 $D(a,b)$）重新定位为**构造全局分离集合 $S$ 的工具**，逐一检验三条具体路线，并把每条路线的精确未决桥接（`D3-B1` 至 `D3-B4`）显式列出。

---

## 1. 路线 A：在可分割分支中把 $S_c$ 升级为真正的正负分离集

### 1.1 已有素材（来自 `TraceIdeal.md`、`MovingCells.md`）

在有界正则分支且正集可分成 $\delta$ 份（`SPLIT`）的情形：
- 存在 HOD 中的正规理想 $\mathcal J \subseteq \mathcal P(\chi)^{\mathrm{HOD}}$（含 $\mathrm{NS}_\chi^{\mathrm{HOD}}$），以及 $\delta$ 个两两不交的 $\mathcal J$-正集 $\vec S = \langle S_\xi : \xi < \delta \rangle \in \mathrm{HOD}$，每个点满足 $\operatorname{cf}^V(\alpha) = \omega$。
- 对任意固定临界点 $c \in (\gamma, \delta)$ 的合格局部嵌入 $p \in \mathcal P_c$（固定 $\delta, h, \chi, \vec S$），有：
  - $p(S_c) = S_{p(c)}$ 与 $S_c$ 不交；
  - $\forall \alpha \in S_c,\; p(\alpha) > \alpha$；
  - 外部回退函数 $r_p(\alpha) = \min\{\xi < \alpha : p(\xi) > \alpha\}$ 对任意 $\gamma < \chi$ 满足 $r_p^{-1}[\gamma] \subseteq p(\gamma) < \chi$。

### 1.2 为什么这里已经非常接近全局分离，却还差一步

1. 若把 $S = S_c$ 放到判据 S1 中：$S_c \in \mathcal J^+$，但 $p(S_c) = S_{p(c)}$ 同样属于 $\mathcal J^+$（没有落入负侧 $\mathcal J$）。
2. 若把 $S = S_c$ 放到判据 S3/S4 中：当 $\operatorname{cf}^V \chi > \omega$ 时，$p$ 的闭点集 $C_p$ 是 $V$-club 且与 $S_c$ 不交，即 $S_c \in \mathcal J_{\mathrm{HOD}}^+ \cap \mathrm{NS}_\chi^V$。但 $C_p \notin \mathrm{HOD}$。

### 1.3 用局部预测链尝试构造“自杀型”分离集 $S$

考虑用第 9 轮的命中下标列 $b_m(v)$（$v \in \mathcal D_{S_c}$，$A(v) = \sup_m b_m(v) \in S_c$）和 `MovingCells.md §5` 的首次越界时刻
$$N_p(v) = \min\{m < \omega : p(b_m(v)) > A(v)\}$$
来对 $\mathcal D_{S_c}$ 分层：
$$\mathcal E_k(p) := \{v \in \mathcal D_{S_c} : N_p(v) = k\}.$$
显然 $\mathcal D_{S_c} = \bigcup_{k<\omega} \mathcal E_k(p)$。如果存在一个扩充到 $V$（至少包含 $\mathcal E_k(p)$）的 $\sigma$-完备理想 $\widetilde{\mathcal I}$ 使得 $\mathcal D_{S_c} \notin \widetilde{\mathcal I}$，则必存在某个 $k < \omega$ 使得 $\mathcal E_k(p) \in \widetilde{\mathcal I}^+$。

**关键检验（与 `MovingCells.md` 定理 AP 的碰撞）**：
- 在 $\mathcal E_k(p)$ 上，函数 $r(v) = b_k(v) < A(v)$ 满足 $p(b_k(v)) > A(v)$！
- 如果 $\widetilde{\mathcal I}$ 还保持**弱正规性**（即像定理 AD 那样，退缩函数 $b_k(v) < A(v)$ 在某正子族上被某个 $\xi < \chi$ 界住），则在该正子族上 $A(v) < p(b_k(v)) \le p(\xi) < \chi$，即极限 $A(v)$ 有界，与正集无界直接矛盾！
- **精确未决桥接 `D3-B1`**：$\mathcal E_k(p)$ 的定义使用了外部图 $p$，因此不在 OD 族中。要完成这一步，需要以下二者之一：
  - **(a)** 把 HOD 内的正规理想 $\mathcal J$（或序列空间上的小族理想）扩张为包含 $\mathcal E_k(p)$ 的**$V$-侧弱正规 $\sigma$-完备理想** $\widetilde{\mathcal I}$（这不能无条件用 Zorn 引理，因无 AC）；或
  - **(b)** 证明存在一个与 $p$ 无关的 OD 正子族 $\mathcal E' \subseteq \mathcal D_{S_c}$ 落在某有界 $N_p$ 层中（这已被 `MovingCells.md` 定理 AP 否定：对任意给定 $p$ 与任意 OD 正族 $\mathcal E$，都没有统一 OD 界！）。
  - 因此路线 A 精确归结为 **`D3-B1`：是否存在由 $j$ 导出的、包含 $p$-层集的弱正规 $\sigma$-完备理想 $\widetilde{\mathcal I}$？**

---

## 2. 路线 B：在测度原子分支中用尾列 $Q_i$ 与 $j$-相容集绕开 $\mathcal B_*$

### 2.1 已有素材（来自 `TraceAtoms.md`、`UniversalTrace.md`、`SeparatorLimits.md`）

在不能分出 $\delta$ 份的测度原子分支：
- $\chi$ 是 HOD 中的可测基数，存在 HOD 中的正规测度 $U$ 集中在 $R = \{\alpha \in (h, \chi) : \operatorname{cf}^{\mathrm{HOD}}(\alpha) = \alpha,\; \operatorname{cf}^V(\alpha) = \omega\}$ 上。
- 此前第 12 轮卡在：BK 给出两个在 $\mathcal B_*$ 上完全一致的超滤子 $P, Q$，而任何区分它们的 $A \subseteq h$ 都不在 $\mathcal B_*$ 中。

### 2.2 方向三的新切入：在 $\chi$（而非 $h$）上考察 $j(U)$ 与外部可数共尾

注意 $U \in \mathrm{HOD}$ 是 $\chi$ 上的 HOD 正规测度，且集中在 $R$（外部共尾度为 $\omega$ 的 HOD 正则基数）上。
- 在 $\mathrm{HOD}$ 内部，$U$ 诱导内超幂嵌入 $j_U : \mathrm{HOD} \to M_U \subseteq \mathrm{HOD}$，临界点为 $\chi$。
- 但在 $V$ 中，每个 $\alpha \in R$ 都有 $\operatorname{cf}^V(\alpha) = \omega$。由局部预测链，每个 $\alpha \in R$ 都伴随一族真实命中下标列 $b_m(v) \to \alpha$，其有限前缀树 $T_\alpha \in \mathrm{HOD}$ 在每个分支上都有无穷多个无界分叉节点（`IdealSplit.md §4`）。
- 设 $\mathcal I_U = \mathcal P(\chi)^{\mathrm{HOD}} \setminus U$ 为 $U$ 的对偶极大理想。对全局嵌入 $j: V \to V$：
  - 若取 $h$（从而 $\chi$ 与首个原子测度 $U$）由 $j$-不动参数定义，使得 $j(\chi) = \chi$ 且 $j(U) = U$，则对任何 $S \in \mathcal P(\chi)^{\mathrm{HOD}}$，$S \in U \iff j(S) \in U$。
  - **能否构造一个 $S \subseteq \chi$（不必在 HOD 中，但属于由 $U$ 与 $j$ 生成的 $j$-相容理想 $\widetilde{\mathcal I}_U$）使 $S \in \widetilde{\mathcal I}_U^+$ 而 $j(S) \in \widetilde{\mathcal I}_U$？**
  - 一个自然候选是把 $j$ 在 $\chi$ 上的“不动点/移动点”分开：
    $$S_{\mathrm{fix}} := \{\alpha < \chi : j(\alpha) = \alpha\},\qquad S_{\mathrm{mov}} := \{\alpha < \chi : j(\alpha) > \alpha\}.$$
  - **严格检验**：
    - 在 $j(\chi) = \chi$ 的假设下，由 $j$ 的初等性：
      - 若 $\alpha \in S_{\mathrm{fix}}$，则 $j(\alpha) = \alpha$，故 $j(\alpha) \in j(S_{\mathrm{fix}})$，这只说明 $S_{\mathrm{fix}} \subseteq j(S_{\mathrm{fix}})$（且 $\alpha \in S_{\mathrm{fix}} \implies j(\alpha) = \alpha \in S_{\mathrm{fix}}$），并不产生 $S_{\mathrm{fix}}$ 与 $j(S_{\mathrm{fix}})$ 的不交！
      - 更关键的是：对任何 $A \in U$（$A \subseteq R$），因为 $A$ 含无穷多点且 $j$ 的临界点 $\kappa < \delta < h < \chi$，由 `TraceAtoms.md` 我们只知道 $U \in \mathrm{HOD}$，但不知道 $S_{\mathrm{fix}}$ 与 $U$ 的交是否非空（实际上若 $j(\chi) = \chi$ 且 $\operatorname{cf}^V(\chi) = \omega$，则 $j[\chi]$ 在 $\chi$ 中共尾；若 $\operatorname{cf}^V(\chi) > \omega$，则 $S_{\mathrm{fix}}$ 包含一个 $V$-club，但未必包含任何 HOD-club）。
  - **精确未决桥接 `D3-B2`**：要让 $U$（HOD 正规测度）与 $j$ 产生直接冲突，必须解决以下二者之一：
    1. 证明 $j(\chi) = \chi$ 且 $U$ 可以扩张为 $V$ 中某个对 $j$ 敏感的弱正规理想/滤子，同时构造一个被 $j$ 映入负侧的局部链特征集 $S$；或
    2. 证明 $j \restriction \chi$ 与 $j_U$ 之间存在某种交换/吸收关系，使 $j[\chi]$ 包含一个 $U$-正集（这将直接触发定理 K1 的变体——见路线 C）。

---

## 3. 路线 C：用局部预测链的覆盖/步数差去测试 $j \restriction \mathrm{HOD}$ 的可和性

这是方向三中最具结构性、也最能复用第 18–27 轮成果的路线。

### 3.1 已有素材（来自第 18、21、27 轮）

- 第 21 轮（`FirstMovement.md`）与第 27 轮（`OrbitHull.md`、`LagCancellation.md`）已经把局部预测链的命中关系改写为纯序数与自然数上的结构：
  - 首次移动位置 $N(u_n) = \min\{i < \omega : Q_i(u_n) = u_n\}$（精确来说是尾列 $Q_i$ 开始固定 $u_n$ 的时刻）；
  - 轨道步数差 $D(a, b) \subseteq \mathbb Z$ 与外壳 $H_B$。
- 注意：**$N(x)$ 的定义本身直接读取了尾列 $\langle Q_i : i < \omega \rangle$，也就是直接读取了 $j$ 在 $V_\Gamma$ 上的迭代作用！**

### 3.2 局部预测链与 $j \restriction \mathrm{HOD}$ 可和性的接口

考虑临界序列 $\kappa_n = j^n(\kappa)$ 与 $\delta = \sup_{n<\omega} \kappa_n$。
- 对任意 $\alpha < \delta$，设 $n(\alpha) = \min\{n < \omega : \alpha < \kappa_n\}$。
- 注意 $Q_i$ 的临界点是 $\kappa_i$（因 $Q_i = j^i(j\restriction V_\Gamma)$ 且 $\operatorname{crit}(Q_i) = j^i(\kappa) = \kappa_i$）。
- 因此对 $\alpha < \delta$，**首次固定时刻 $N(\alpha)$ 恰好等于 $n(\alpha)$**（即 $\alpha < \kappa_i \implies Q_i(\alpha) = \alpha$，而若 $\alpha \ge \kappa_i$ 则未必固定）！
- 这意味着：**如果局部预测链（或某个 OD 规则/表）能在某个 $j$-不动初段 $\lambda \ge \delta$ 上，把 $Q_i$ 的固定点层级或像集 $j[\lambda]$ 在 HOD 内部重构出一个大小为 $\lambda$ 的子集 $C \subseteq j[\lambda]$，则由定理 K1 立刻矛盾！**
- 反过来看，第 18–27 轮发现的“无论怎么加强 OD 表，都存在逃逸轨道（$H_B \subsetneq H_C$）”这一现象，从方向三的视角看有一个深刻的解释：
  > 如果某个固定 OD 表（连同有限参数）能够覆盖全部实际轨道（即 $H_B = I$），它本质上是在 HOD 中给出了一个极强的局部逼近；但只要这种逼近还没把 $j[\delta]$（或 $j[\lambda]$）的 HOD 覆盖度推到 $\lambda$，Kunen 障碍就不会在 HOD 内自动触发！

### 3.3 精确未决桥接 `D3-B3` 与 `D3-B4`

1. **`D3-B3`（可和性桥接）**：在 $\mathsf{ZF}(j)$ 中，是否存在一个 $j$-不动基数 $\lambda \ge \delta$，使得局部预测链（或某个由 $j$ 导出的正规理想）能构造出序列 $\langle A_n : n<\omega \rangle \in \mathrm{HOD}$ 满足 $A_n \subseteq j[\lambda]$ 且 $\sup_n |A_n|^{\mathrm{HOD}} = \lambda$？若存在，定理 K3 直接给出 $\mathsf{ZF}(j)$ 矛盾；目前尚无此类构造。
2. **`D3-B4`（无界情形 `(U-OPEN)` 的理想桥接）**：第 8 轮无界情形（`TraceIdeal.md §7` 与 `work/ds_L_branch8_attack.md`）已压缩为“正 OD 族是否对可数交封闭”。这与 `D3-B1` 中的“$\sigma$-完备理想扩张”本质同源：两者都在问，在没有外部 AC/DC 的条件下，能否在 $V$ 中保持可数交正性。

---

## 4. 未决桥接总表（方向三当前诚实账本）

| 编号 | 桥接内容 | 若闭合带来的直接后果 | 当前状态 |
|---|---|---|---|
| `D3-B1` | 把 HOD 正规理想 $\mathcal J$ 扩张为包含 $p$-层集 $\mathcal E_k(p)$ 的弱正规 $\sigma$-完备理想 $\widetilde{\mathcal I}$ | 经判据 S3 与 `MovingCells` 定理 AP 直接排除可分割分支 | **未决**（无 AC 下不能直接 Zorn 扩张） |
| `D3-B2` | 在测度原子分支的 HOD 正规测度 $U$ 上构造与 $j$ 冲突的 $j$-相容全局分离集 $S$ | 经判据 S1/S2 直接排除测度原子分支（绕开 $\mathcal B_*$ 与 $L1$） | **未决**（需把 $j$ 的非 HOD 作用与 $U$ 耦合） |
| `D3-B3` | 证明 $j\restriction\mathrm{HOD}$ 在某 $j$-不动基数 $\lambda \ge \delta$ 上具有弱 $\omega$-可和性（存在 $\langle A_n\rangle \in \mathrm{HOD}$ 覆盖 $j[\lambda]$ 到大小 $\lambda$） | 经定理 K1/K3 直接触发 HOD 内部 $\omega$-Jónsson 矛盾，全局推翻 $\mathsf{ZF}(j)$ | **未决**（受 Suzuki / Goldberg–Schlutzenberg 不可定义性边界制约） |
| `D3-B4` | 解决第 8 轮无界情形中正 OD 族的可数交封闭性（与 `D3-B1` 同源） | 消除第 8 轮无界分支 | **未决** |

---

## 5. 下一步可执行建议（方向三第二轮）

按“投入产出比与可验证性”排序，建议下一轮优先攻克以下两个具体技术点，而非泛泛寻找 $H_B = I$：

1. **优先检验 `D3-B3` 的局部障碍**：先不追问整个 $j\restriction\delta \in \mathrm{HOD}$，而是精确检验在 $\mathsf{ZF}(j)$ 中，给定 `TraceIdeal.md` 的最小宽度 $\chi$（或第 27 轮的轨道外壳族 $\{H_B\}$），能否用 $j$-不动参数定义出 $\chi$ 或 $\delta$ 上某个**严格小于满大小、但对 $\omega$-Jónsson 仍有约束力的部分可和族**；同时检查是否存在已知的反例模型（如对称子模型 / 仅含 $j\restriction V_\alpha$ 的截断结构）排除了弱可和性的某些版本。
2. **优先检验 `D3-B1` 的可定义替换**：既然 `MovingCells.md` 定理 AP 排除了单张固定图 $p$ 在 OD 正族上有统一 $N_p$ 上界，检验能否把单张图 $p$ 替换为**整族同临界点图 $\mathcal P_c$ 的序数可定义极值函数**（类似定理 AQ 的 $g(\xi) = \min\{p(\xi) : p \in \mathcal P_c\} \in \mathrm{HOD}$），从而让分离集合 $S$ 留在 HOD 内部并直接接入判据 S1/S3。
