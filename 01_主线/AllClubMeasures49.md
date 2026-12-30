# 第 49 轮　低共尾度也可统一编号，整个公共闭集的判准

2026-12-29　[方向 G、Q、R](../work/49_directions.md) · [见证](ClubWitness49.md) · [函数商上界](QuotientEdge49.md) · [尾固定引理](../work/01_Qi_audit.md)

## 1　公理与范围

**已证明。** 使用完整 $T_{\rm set}^j$ 中的 ZF、临界点、纯公式初等性、含 $j$ 的分离替代，及指定层、[高完备超滤子的良序](MeasureCodes48.md)、分量点判据和函数商上界。无 AC、DC、可数选择或商截面。不要求闭无界滤子的每个正集有原子，也不要求这些超滤子全正规。用 $k_n$ 对集合结构的满足关系，每次固定充分高的极限秩段。没有将结果移到有限片段。

仍有 $\kappa<\beta<\kappa_1=j(\kappa)<\eta<\delta$，$C=r_\beta=|s|^+$ 为正则可测基数。令
$$
 \mathscr B=\{F:F\text{ 是 }C\text{ 上的 }C\text{ 完备超滤子，含每一个闭无界集}\}.
$$
该族包括所有满足条件的低共尾度层。对 $F\in\mathscr B$ 令 $\Lambda(F)=\operatorname{otp}({}^C C/F)$。令 $\lambda=\sup_n j^n(\kappa)$，$\lambda<\eta$。

## 2　单层的界

取一个足够高的固定极限高度 $L$，在其中考虑 $k_0=j\restriction V_L$ 及 $k_n=j^n(k_0)$，$\kappa_n=j^n(\kappa)$。$n\ge1$ 时 $k_n$ 固定 $\delta,C$。这是因为 $\delta$ 固定，$\beta<\kappa_1\le\kappa_n$。每个 $\tau<C$ 最终被 $k_n$ 固定。为便于逐项检查，若在 $L$ 内有序数不最终固定，取最小的 $\alpha$。因整条嵌入列取像是其尾列，删去首项不改变“最终固定”，同一最小值必须满足 $j(\alpha)=\alpha$。于是 $k_0(\alpha)=\alpha$，且对所有 $n$ 有 $k_n(j^n(\alpha))=j^{n+1}(\alpha)$，矛盾。这里只对以嵌入列为集合参数的公式取像。

非零极限点的共尾度只可能是小于 $\eta$ 的无限正则基数、$\delta$ 或 $r_a$（$a<\beta$）。$\eta$ 奇异不列入，$\eta$ 与 $\eta^+$ 之间没有初始序数。这些可能值按序数次序有至多 $\eta$ 项。任何 $F\in\mathscr B$ 集中于非零极限点，用 $C$ 完备性交所有层的补集可知它恰集中于一个共尾度 $\tau$。记该层的测度族为 $\mathscr B_\tau$。

取任何 $n\ge1$ 使 $k_n(\tau)=\tau$，无需同时选择所有 $n$。则 $k_n(\mathscr B_\tau)=\mathscr B_\tau$，并且每个 $F\in\mathscr B_\tau$ 被 $k_n$ 固定。确实，$k_n\restriction C$ 的极限闭合点集是闭无界集。在其中共尾度为 $\tau$ 的点处，由一张严格递增共尾列及 $k_n(\tau)=\tau$ 得 $k_n(x)=x$。于是 $F$ 和 $k_n(F)$ 都含同一个固定点集。对任何 $A\subseteq C$，$k_n(A)$ 与 $A$ 在该集合上一致，所以 $k_n(F)=F$。

任意给定的 $\mathscr B_\tau$ 良序的序型都小于 $\kappa_n$。若否，可取一个子集到 $\kappa_n$ 的满射。该子集由集合固定和逐元素固定推出自身固定。满射取像后仍在同一域上取原来的小序数值，却要覆盖 $k_n(\kappa_n)>\kappa_n$，矛盾。因此每个这样的良序序型都小于 $\lambda$。对 $\tau\ge\delta$ 可直接用 $n=1$，这与[第 48 轮高共尾度编号](MeasureCodes48.md)一致。

## 3　一份允许的完整枚举

先在源端良序 $M$ 上所有 $\delta$ 完备超滤子，这由[高完备超滤子的良序 §2](MeasureCodes48.md)及延长底集得到。将这一份良序取像，以集中在 $C$ 上的延长测度得到 $\mathscr B$ 的一个允许良序。按共尾度分层，同层按此序排列，得到一张允许的无重复枚举
$$
        e:t\longrightarrow\mathscr B,\qquad |t|\le\eta,\quad t<\delta<C.
        \tag{1}
$$
确实各层的序型小于 $\lambda$，每个测度以共尾度的位置和层内位置单射进 $\eta\times\lambda$。这使用同一个已给出的良序和唯一位置，未逐层选择良序。枚举不仅允许，而且有序数输入表示，因仅由像良序、$C,\delta$ 唯一形成。每个 $i<t$ 小于 $s$，也有序数输入。因此
$$
       \forall F\in\mathscr B\qquad
       F,\ \Lambda(F)\text{ 都有序数输入表示}. \tag{2}
$$
$y\mapsto E_y$ 全表仍未成为允许对象。式 (1) 只枚举含全部闭无界集的测度。

## 4　每个测度各自在大集上重现

**定理。** 记 $I_F=\{s\le y<C:E_y=F\}$。下列条件等价。
$$
\begin{array}{ll}
 \text{(a)}&D_0\text{ 在 } C\text{ 中无界},\\
 \text{(b)}&\forall F\in\mathscr B\quad I_F\in F,\\
 \text{(c)}&\forall F\in\mathscr B\quad\Lambda(F)<Q,\\
 \text{(d)}&\forall F\in\mathscr B\quad\Lambda(F)<\min(Q,j(M)).
\end{array}\tag{3}
$$

**(a) 推 (b)。** 固定 $F$。$D_0$ 闭无界，故 $D_0\in F$。对 $y\in D_0$，[遗漏闭无界集判据](ClubWitness49.md)给 $E_y\in\mathscr B$。按 (1) 与 $F$ 的 $C$ 完备性，有一个测度 $E$ 在某个 $F$ 大集上出现。对每个允许 $A\subseteq C$，在此大集上 $y\in A$ 正好等价于 $A\in E$，故 $A\in F\iff A\in E$。若 $E\ne F$，由 (2) 及单个允许见证必有允许的区别集合，矛盾。因而 $E=F$。此处没有应用 $F$ 的正规性。

**(b) 推 (a)。** $N=E_s$ 属于 $\mathscr B$，且 $I_N\subseteq D_0$，$N$ 均匀。

**(a)、(b) 推 (c)。** 取任一 $F\in\mathscr B$，用 (b) 取一个 $y\in I_F$，则由[完整商上界 §4](QuotientEdge49.md)，$\Lambda(F)=\Lambda_y<Q$。相反，若 $D_0$ 有界，最大点 $z$ 满足 $E_z\in\mathscr B$ 且 $\Lambda(E_z)=Q$，违反 (c)。

**(c) 推 (d)。** 取 $k=k_1$。因为 $k(C)=C$，$k(F)$ 仍在 $\mathscr B$。若 $\Lambda(F)\ge j(M)$，则
$$
 \Lambda(k(F))=k(\Lambda(F))\ge k(j(M))=j(j(M))>j(C)\ge Q ,
$$
与 (c) 冲突。反向立即成立。$\square$

因而有严格的有界判据
$$
 \boxed{\quad D_0\text{ 有界}
    \iff \exists F\in\mathscr B\ \Lambda(F)=Q
    \iff \exists F\in\mathscr B\ \Lambda(F)\ge Q.\quad} \tag{4}
$$
若 $Q=j(C)$，还能把最后一个下界改成 $j(M)$。若 $Q<j(M)$ 则不能依此更换下界。

## 5　高共尾度的整族上界及其限制

在 (a) 下，把 $\tau\ge\delta$ 的层放在一起。因 $\beta<\kappa_1$，它们合计有一份长度小于 $\kappa_1$ 的枚举。可直接引用[第 48 轮](MeasureCodes48.md)的整个高共尾度族，或用 $k_1$ 同时固定该族及所有成员证明。由 (d) 及 $\operatorname{cf}(j(M))=\kappa_1$，有
$$
 \sup\{\Lambda(F)+1:F\in\mathscr B,\ S_\tau^C\in F\text{ 对某个 }\tau\ge\delta\}<j(M).
$$
全部共尾度的编码界是 $\eta$，不能在此直接替换为 $\kappa_1$ 以下。可单独对 $Q$ 取上确界，因为 $Q$ 正则且 $Q>C>\eta$，故在 (a) 下 $\sup_{F\in\mathscr B}(\Lambda(F)+1)<Q$。

**界限。** (4) 把无界性归结到纯集合定义的超滤子族和一个由允许序数规定的外部位置 $Q$。未能确定这个族中是否出现 $Q$。特别是从每个 $E_y$ 都允许，不能推出任意有序数输入表示的超滤子都等于某个 $E_y$。本篇在 (a) 条件下仅对 $\mathscr B$ 证明了重现。
