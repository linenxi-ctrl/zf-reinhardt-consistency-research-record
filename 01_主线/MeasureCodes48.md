# 第 48 轮　高完备超滤子的良序与首个缺口的短投影

2026-12-29　[方向 V、W](../work/48_directions.md) · [指定层](WellorderedBounds.md) · [分解](SeedDisintegration.md) · [首次下降](SingularSeedRank.md)

## 1　公理、状态和结论

**已证的必要条件。** 第 2 节仅用 ZF 和指定层的秩段反射、低秩界。其余各节使用完整 $T_{\rm set}^j$ 的纯初等性、含 $j$ 的分离和替代、临界点、已证指定层事实及第 43 至 45 轮的分解。均不使用 AC、DC、可数选择或商截面。不把包含闭无界滤子称为正规性，也不要求闭无界滤子对任意给定长度的交封闭。

沿用 $\kappa_1=j(\kappa)<\eta$，$\delta=\eta^+$，$r_i$ 从零起列举严格高于 $\delta$ 的正则基数，$M=\sup_{i<\kappa}r_i$，$R=r_\kappa$。缺口为 $s$，右端点 $C=r_\beta$，$\kappa<\beta<\kappa_1$。$U^s=\{A\subseteq M:s\in j(A)\}$。记
$$
\mathcal A_i=\{E:E\text{ 是 }r_i\text{ 上 }\delta\text{ 完备的超滤子，包含所有闭无界集，且 }
\{x<r_i:\operatorname{cf}(x)\ge\delta\}\in E\}.
$$
完备性只量化长度严格小于所指序数的已给序数列。结论如下。

* 可以在一张表中同时良序各 $\mathcal A_i$。对 $i<\kappa$，任意这种良序的序型都小于 $\kappa$。对 $i<\kappa_1$，相应序型小于 $\kappa_1$。
* 对 $U^s$ 可把[分解](SeedDisintegration.md)中的投影域从某个 $\mu=\eta_n$ 缩到 $\kappa$。缩短后，投影到的超滤子是某个种子 $U_v$，$v<\kappa_1$，而 $\beta$ 及 $\gamma$ 都属于 $K_v$。这里 $\operatorname{cf}(s)=r_\gamma$。
* 第一项支持对正则共尾种子的压缩，详见[共尾种子](CofinalMeasures48.md)。第二项没有给出 $v=\beta$ 或 $\gamma\in K_\beta$。

## 2　不选择逐个超滤子代表的良序构造

使用 [Goldberg 对 almost supercompact 的定义](https://arxiv.org/pdf/2106.05916#page=6)，即对每个 $\nu>\eta$ 及 $a<\eta$，有 $\bar\nu<\eta$ 及初等嵌入 $e:V_{\bar\nu}\to V_\nu$，$e(a)=a$。指定的 $\eta=\sup_n\eta_n$ 满足此条件，因为可以取 $\eta_n>a$。此外对每个 $t<\eta$ 都有 $\Theta(V_t)<\eta$。可取 $\eta_n>t$ 后用指定层的间隔条件。以下给出直接证明，不以“不可比较的原子个数很少”代替良序的存在，也不需要引入一般超幂。比较 [Goldberg 引理 3.5–3.7](https://arxiv.org/pdf/2106.05916) 和[任意底集拼合 §2](SmallDomainReflection.md)。

**引理 1。** 任取无限初始序数 $B>\delta$。全体 $B$ 上 $\delta$ 完备的超滤子组成的集合可良序。

**证明。** 取 $\nu=B+\delta$。在 $V_\nu$ 中 $B$ 是最大的无限初始序数，$\delta$ 是第一个不能作为 $[B,t)$ 的序型出现的序数，其中 $t$ 遍历本段中不小于 $B$ 的序数。因为 $B\le t<B+\delta$ 时 $|t|=B$，对 $\xi<\delta$ 可取 $t=B+\xi$。基数双射和序同构只增加有限秩，故此无参数刻画正确。用上述反射取 $e:V_{\bar\nu}\to V_\nu$，$\bar\nu<\eta$，不必额外固定高参数。源段由相同公式读出 $\bar B,\bar\delta$，故 $e(\bar B)=B$，$e(\bar\delta)=\delta$。两段都没有最大序数，因而都是极限高度。

令 $\bar{\mathcal D}$ 为源段计算的 $\bar B$ 上 $\bar\delta$ 完备超滤子集。对每个 $\bar E\in\bar{\mathcal D}$，$e(\bar E)$ 是真正的 $B$ 上 $\delta$ 完备超滤子。极限高度留出的有限秩余量足以容纳全部相关子集、交列和检验图。令 $Y_{\bar E}=e\,''\bar E$。我们断言
$$
\bigcap Y_{\bar E}\in e(\bar E).
$$
对 $z<B$ 记录模式 $p_z=\{X\in\bar E:z\in e(X)\}$。各模式都属于 $V_{\bar\nu+1}$，且能以首次出现的 $z$ 良序。由 $\Theta(V_{\bar\nu+1})<\eta$，模式数的这份枚举的序型小于 $\eta$。对于每个不等于 $\bar E$ 的模式，整个纤维避开某个 $e(X)\in e(\bar E)$，故纤维的补集在该测度中。无需同时选择这些 $X$。直接交所有不完全模式的纤维补集，就得到断言。

定义 $z_{\bar E}=\min\bigcap Y_{\bar E}$。若 $\bar E\ne\bar F$，在两者中找到一个集合和它的补集，像仍互补，因此 $z_{\bar E}\ne z_{\bar F}$。由这些序数的比较得到 $\bar{\mathcal D}$ 上的一个良序关系。虽然 $z_{\bar E}$ 本身可以远高于 $\bar\nu$，**良序关系**只是 $\bar{\mathcal D}^2$ 的子集，属于 $V_{\bar\nu}$。源段承认它是良序。取像后得到目标段中相应集合的良序。该集合、全部子集及关系都在 $V_\nu$ 中，故良序对外部也正确。$\square$

给定 $B$ 上的这一个良序，对所有 $0<t\le B$，把 $t$ 上的 $E$ 送到 $\{X\subseteq B:X\cap t\in E\}$，是保完备性的单射。按其像限制良序即可同时处理所有 $t$。不需要选择一列彼此无关的良序。

## 3　从点态固定到小于临界点的编号

**引理 2。** 若 $i<\kappa$，则 $j(\mathcal A_i)=\mathcal A_i$ 且 $j$ 逐点固定 $\mathcal A_i$。

**证明。** $r_i,\delta$ 固定给出集合等式。给定 $E\in\mathcal A_i$，某个 $\tau\in\{\delta\}\cup\{r_h:h<i\}$ 使
$$
S_\tau=\{x<r_i:\operatorname{cf}(x)=\tau\}\in E.
$$
因为这些层覆盖 $E$ 大集，层数小于 $\delta$，可直接用补集交。$\tau$ 固定。$j\restriction r_i$ 的非零极限闭合点构成闭无界集 $D$。任一 $x\in D\cap S_\tau$ 都满足 $j(x)=x$，因为一条从 $\tau$ 到 $x$ 的严格递增共尾列取像后，$j\,''\tau$ 在 $j(\tau)=\tau$ 共尾，而 $\sup j\,''x=x$。$D\cap S_\tau$ 同时属于 $E$ 和 $j(E)$。对每个 $A\subseteq r_i$，$A$ 与 $j(A)$ 在此集上一致，故
$$
A\in E\iff j(A)\in j(E)\iff A\in j(E).
$$
这就证明点态固定。$\square$

如果某个良序的序型至少为 $\kappa$，则可取 $\mathcal A_i$ 的某个子集到 $\kappa$ 的满射。该子集也固定，因为它是逐点固定集合的子集。取像后的函数仍在同一个域上逐点取小于 $\kappa$ 的值，却要满射到 $\kappa_1$，不可能。于是
$$
\forall i<\kappa\quad \text{每个 }\mathcal A_i\text{ 的良序的序型均 }<\kappa . \tag{1}
$$
这里的量词是“每个给定的、良序整个 $\mathcal A_i$ 的关系”。空集的序型是 $0$。把 (1) 当作带 $\delta,\kappa$ 的**纯公式**取像，马上得到
$$
\forall b<\kappa_1\quad \text{每个 }\mathcal A_b\text{ 的良序的序型均 }<\kappa_1. \tag{2}
$$
不必假定 $j$ 固定 $r_b$。另一种核对是用足够高固定高度 $L$ 上的 $k=j(j\restriction V_L)$，它的临界点是 $\kappa_1$，并固定 $\delta$ 和所有下标小于 $\kappa_1$ 的 $r_b$，再用相同的闭合点论证。

取 $B>M$ 的一个无限初始序数，按引理 1 一次得到 $\vec e=\langle e_i:i<\kappa\rangle$，每个 $e_i$ 按所给良序无重复枚举 $\mathcal A_i$。由 (1) 定义域 $t_i<\kappa$。于是 $j(\vec e)$ 同时给出全部 $b<\kappa_1$ 的一份枚举，定义域均小于 $\kappa_1$。**整张像表**是[点判据](SeedHOD.md)允许的参数。此结论没有为测度中的集合、测度上的等价类或各商秩提供代表。

## 4　把首个缺口的投影缩短到 $\kappa$

取[第 43 轮分解](SeedDisintegration.md)的 $\pi:M\to\mu$、$W,\langle D_i:i<\mu\rangle$。取一个有效集 $I\in W$，对 $i\in I$，$D_i$ 集中于 $\pi^{-1}\{i\}$ 及 $c_i=r_{a(i)}<M$。限制 $E_i=D_i\restriction c_i$ 是 $c_i$ 上正规、非主、$c_i$ 完备的超滤子，集中于共尾度 $\tau_i>\eta$ 的点，详见[首个缺口](FirstUnsupportedSeed.md)及[第 45 轮 §4](SingularSeedRank.md)。正规性保证包含每个闭无界集，故 $E_i\in\mathcal A_{a(i)}$。

令 $m(i)<t_{a(i)}$ 是 $e_{a(i)}(m(i))=E_i$ 的唯一位置。映射
$$
i\longmapsto (a(i),m(i))
$$
在 $I$ 上单射。若两行有同一对编号，则它们有同一底集及同一限制测度，原 $D_i$ 也相同，因为都集中于这个底集。一个超滤子不能同时集中于两个不交的 $\pi$ 纤维。用固定的良序基数配对 $\kappa\times\kappa\to\kappa$ 得单射 $d:I\to\kappa$，在 $I$ 外补零。令
$$
p=d\circ\pi,\qquad v=j(p)(s)<\kappa_1,\qquad U_v=p_*U^s=d_*W.
$$
所有原投影分解可在 $d[I]$ 上沿唯一逆映射重编号，新位置补主超滤子。若保留的是原来某个见证函数，只需将它在 $I$ 上重编号，其余位置补一个可用值。$p$ 在 $U^s$ 的一个大集上与 $\pi$ 相互决定，故缩短保留此前每个已经给出的模 $U^s$ 的函数分解。

特别地，行宽下标 $a(i)$ 和共尾度下标 $h(i)$（$\tau_i=r_{h(i)}$）在有效大集上可沿 $d$ 反解。这里 $\theta=\operatorname{cf}(s)=r_\gamma>\delta$，故 $h$ 的例外行可舍去。得到
$$
\boxed{\quad \beta,\gamma\in K_v,\qquad \kappa<\beta\le v<\kappa_1\quad} 
$$
具体地有两张 $a',h':\kappa\to\kappa$ 满足 $j(a')(v)=\beta$，$j(h')(v)=\gamma$。在 $d[I]$ 上把 $a'$ 取为配对的第一投影，再选择配对使其值至少为两分量的最大值，便有 $\beta\le v$，从而 $v\ge\kappa$。用 $K_c=\{j(f)(c):f:\kappa\to\kappa\}$ 的复合封闭还得到 $K_\beta\cup K_\gamma\subseteq K_v$。

**界限。** 这里能恢复的是整对编号。给定宽度 $a(i)$ 后，剩余测度编号可能变化。即使 $a'_*U_v=U_\beta$，也不能直接把 $v$ 反读自 $\beta$。因此没有证明 $\gamma\in K_\beta$，更没有把 $\beta>\kappa$ 排除。

