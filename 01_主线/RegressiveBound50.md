# 第50轮　退缩代表给出的恒等秩上界

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [逐秩拉回](ProductPullback49.md) · [投影顺序](ProjectionOrder49.md) · [二分与下游复核](../04_审计/第48与49轮独立复核/04_下游逐篇复核.md)

## 1　范围和记号

用 $T_{\rm set}^j$ 的指定层。$j$ 仅对带集合参数的纯公式初等，$j$ 的限制图可用含 $j$ 的分离构造。使用指定层的小族命中、低秩大小界、商良序、含闭无界集的测度的短编号，以及
$$
M=\sup_{a<\kappa}r_a<s<C=r_\beta<j(M),\quad
\mathcal O\cap C=s,\quad p(\xi)=\operatorname{otp}(\mathcal O\cap\xi),\quad h(\xi)=p(j(\xi)).
$$
$r_a$ 是从零起第 $a$ 个严格大于 $\delta=\eta^+$ 的正则基数。以下 $B=r_a$、$a<\kappa$，$G$ 为 $B$ 上的 $B$ 完备超滤子，含每个闭无界集。记 $\Lambda=\Lambda_B(G)=\operatorname{otp}({}^BB/G)$，$A=a(G)=q_G(\mathrm{id}_B)$。闭无界尾段保证均匀性。$J_B=j\restriction B$，$j(B)=B$。全篇没有使用 AC、DC、可数选择、商截面或一般超幂初等性。特别[固定点闭性反证](../04_审计/Round50Correction.md)已经撤回。

## 2　一个对所有退缩秩成立的严格界

对 $t<\Lambda$ 定义 $\Phi_G(t)=q_G(J_B\circ f)$，其中 $q_G(f)=t$。同秩即模 $G$ 相等，故这是严格递增的集合函数，不取代表列。则
$$
\boxed{t<A\quad\Longrightarrow\quad h(t)\le\Phi_G(t)<A.}\tag{1}
$$

**左端。** 复核 [ProductPullback49 §2](ProductPullback49.md) 的逐秩论证。对允许 $X\subseteq B$，写作 $X=j(T)(v)$，$T:V_{\eta_n}\to\mathcal P(B)$。对 $x<B$ 比较两种模式
$$
d_x=\{u:x\in T(u)\},\qquad d_G=\{u:T(u)\in G\}.
$$
实际的 $d_x$ 按最小出现处良序，低秩大小界给出少于 $\eta$ 种。每个异于 $d_G$ 的模式块避开某一个 $G$ 成员，故这些块的补集按既有良序取交得到 $d_x=d_G$ 的大集。对其中的 $x$，$j(x)\in X\iff v\in j(d_x)=j(d_G)\iff X\in j(G)$。因此 $X\in j(G)\iff J_B^{-1}[X]\in G$。

对 $u\in\mathcal O\cap j(\Lambda)$，用 $B,j(G),u$ 的序数输入和[单个见证](../04_审计/第48与49轮独立复核/03_公共闭点与精确二分.md)得到一张允许 $g$ 使 $q_{j(G)}(g)=u$。令 $I(u)=q_G(g\circ J_B)$。允许比较集上的拉回保证这是单值严格保序关系。若 $q_G(f)=t$，则 $j(f)$ 可用于 $u=j(t)$，从而
$$
p(j(t))\le I(j(t))=q_G(j(f)\circ J_B)=q_G(J_B\circ f).
$$
左侧用 $I$ 在 $\mathcal O\cap j(t)$ 上严格保序。这里 $t$ 自身不必允许。

**右端。** 若 $t<A$，取一张秩为 $t$ 的 $f$。则 $f(x)<x$ 在 $G$ 大集上成立。$B$ 是不可数正则基数，$J_B:B\to B$ 的非零极限闭合点集闭无界，因而也属 $G$。在这两个大集的交上
$$
J_B(f(x))<x .
$$
这正是 $\Phi_G(t)<A$。此处只用 $J_B\,''x\subseteq x$，没有断言 $j(x)=x$。这完成 (1)。

## 3　对任意 P 见证的加强

**定理。** 只要 $A<s$，就有 $A\le M$。特别，若 $\Lambda=C$，则
$$
\boxed{a(G)\le M,\qquad j\,''a(G)\subseteq a(G).}\tag{2}
$$

的确，$C\in\mathcal O$ 且 $C<j(M)$，所以 $h(M)\ge p(C)+1=s+1$。若 $M<A<s$，把 $t=M$ 代入 (1) 即得矛盾。对 $\Lambda=C$，$G$ 有序数输入。具体地，$B$ 上含全部闭无界集的 $B$ 完备超滤子按共尾度分层，层数至多 $\eta$。每层由某个应用迭代 $k_n=j^n(J)$ 集合固定并逐项固定，因而层内良序长小于 $\kappa_n$。此处取足够大固定段 $J=j\restriction V_L$，用[分层编号的证明](../04_审计/第48与49轮独立复核/03_公共闭点与精确二分.md)第4节，把 $C$ 换成也被各 $k_n$ 固定的 $B$。按 $B$ 上高完备测度良序的一次像分层排列，整表有序数输入，总序型小于 $\delta<s$。故 $G$ 和由 $B,G$ 纯定义的 $A$ 都有序数输入。由 $A<C$ 得 $A<s$。对 $t<A\le M$，有 $j(t)<M<s$，所以 $h(t)=j(t)$，(1) 即给第二式。这里不需要 $S_\kappa^B\in G$。

另有一种不使用整个商长的检查。若 $A>M$，则存在退缩代表 $f$ 实现秩 $M$。允许的模 $j(G)$ 秩 $u<j(M)$ 用上节的 $I$ 注入 $\Phi_G(M)$ 以下，形成至少 $s+1$ 长的严格初段。该初段本身落在 $A$ 以下。这一严格性来自有指定秩 $M$ 的代表和受控比较集，不能由任意两个不同秩推出。

## 4　共尾度与投影序型的等价

现在 $G$ 见证 [P](../04_审计/第48与49轮独立复核/06_下一阶段建议.md)。记
$$
\mathcal B_G=\{t<\Lambda:P_G(t)\text{ 含全部闭无界集}\},\qquad
\rho_G=\operatorname{otp}(\mathcal B_G\cap A).
$$
则有以下两组等价。
$$
\begin{aligned}
A=M&\iff\operatorname{cf}(A)<\delta\iff\rho_G=\kappa,\\
A<M&\iff\operatorname{cf}(A)\ge\delta\iff\rho_G<\kappa\iff j(A)=A.
\end{aligned}\tag{3}
$$
其中第一行还给 $\operatorname{cf}(A)=\kappa$。结论对每个见证成立，无须先从 $z$ 的分解取得它。

**共尾度。** $A$ 为非零极限，因为 $G$ 集中于共尾度 $\kappa$ 的点，在每个严格较小代表上可逐点取后继仍模 $G$ 严格小于恒等。按[低共尾判据的复核](../04_审计/第48与49轮独立复核/04_下游逐篇复核.md)第8节，若 $\operatorname{cf}(A)<\delta$，则在 $G$ 大集上有以此共尾度为长度、终止于 $x$ 的严格递增共尾表，故该共尾度为 $\kappa$。$A=M$ 时它当然为 $\kappa$。若 $A<M$ 且共尾度至少 $\delta$，则 $\operatorname{cf}(A)$ 为 $\delta$ 或某个 $r_i$（$i<\kappa$），均固定。由 (2) 和一条共尾列得 $j(A)=A$。

**严格投影。** $t<A$ 时，$\Lambda_B(P_G(t))\le A\le M$，这是逐个后接函数同其闭合点比较的结果。该商长不能等于 $M$，因为在固定底集上对常宽度用上节的序嵌入得 $h(\Lambda_B(P_G(t)))=\Lambda_B(P_G(t))$ 而 $h(M)>M$。对 $t\in\mathcal B_G\cap A$，$H=P_G(t)$ 有商长 $<M$，其集中层被 $j$ 固定。否则 $q_H(J_B)\ge s$，见 [ProductPullback49 §4](ProductPullback49.md)，超出该商。于是 $H$ 含 $J_B$ 的固定点集，$j(H)=H$。故 $\Phi_G(t)=t$，(1) 给 $j(t)=t$。

**极限位置。** $\mathcal B_G$ 闭，最大元为 $A$，有前驱的下一点共尾度至少 $\delta$，第一点也如此，见[投影顺序 §2–3](ProjectionOrder49.md)。若 $\rho_G>\kappa$，第 $\kappa$ 个严格投影闭点在 $A$ 以下，连续枚举使其共尾度为 $\kappa$，与其固定冲突。若 $\rho_G=\kappa$，同样的第 $\kappa$ 点是 $A$，故 $\operatorname{cf}(A)=\kappa$。若 $\operatorname{cf}(A)<\delta$，则 $A$ 不能是首点或后继位置，故严格投影闭点共尾于 $A$，从而 $\rho_G=\kappa$。

**还需排除 $A<M$ 且 $\operatorname{cf}(A)=\kappa$。** 此时由上述连续枚举 $t_i$（$i<\kappa$）和固定性，$j(\vec t)(\kappa)=A$，这里对完整的 $\kappa+1$ 项枚举先取像。$\mathcal B_{j(G)}$ 的第 $\kappa$ 项因而为 $A$，且 $A<j(A)$。下节给出对这一点的独立排除。

## 5　临界位置的新投影

延续反设，置 $H=P_{j(G)}(A)$。$j(G)$ 仍是 $B$ 上含全部闭无界集的 $B$ 完备超滤子。上节已知 $H$ 含所有闭无界集，且其投影秩严格小于 $a(j(G))=j(A)$。因而
$$
\Lambda_B(H)\le j(A)<M .
$$
另一方面，取 $q_{j(G)}(g)=A$。该秩是共尾度 $\kappa<\delta$ 的非零极限，在 $j(G)$ 上用低共尾判据给出 $\operatorname{cf}(g(x))=\kappa$ 几乎处处，故 $S_\kappa^B\in H$。也可把 $\langle P_G(t_i):i\le\kappa\rangle$ 取像，在第 $\kappa$ 个位置直接核对。为避免使用不存在的一致性，后一读法需先说明在每个非零极限 $i\le\kappa$ 处，$\operatorname{cf}(t_i)=\operatorname{cf}(i)<\delta$，从而该处推前集中在共尾度 $\operatorname{cf}(i)$ 的层，然后转移这条全称句。

于是 $H$ 同时具有低商长与被 $j$ 移动的集中共尾度，违反第4节严格投影段引用的判据。矛盾。这就排除了 $A<M$ 且 $\operatorname{cf}(A)=\kappa$，完成 (3)。论证没有假设 $P_{j(G)}(A)=G$。若 $A=M$，$j(A)=j(M)>C$，上面使用的严格商长上界失效。

## 6　端点读回与范围

端点假设下，$F=E_z$ 的任一已核实源分解在 $W$ 大集上满足 P 所列行条件。将 (2)、(3) 的纯集合部分在同一位置转移，得到
$$
a(F)\le j(M),\qquad
\operatorname{cf}(a(F))\ge\delta
\iff a(F)<j(M)
\iff \operatorname{otp}(\mathcal B_F\cap a(F))<\kappa_1 .
$$
若高共尾，则 $k(a(F))=a(F)$。这里取像的等式用 $J$ 作集合参数，源端是 $J(a(G))=a(G)$。也可对 $F$ 及 $k$ 的退缩代表直接应用 (1) 的转移版，结合 $a(F)<j(s)$ 和 $p_k(k(j(M)))>j(s)$，不需先读回任何单行。

因此高共尾时 $\rho_G<\kappa$ 在 $W$ 大集成立，低共尾时 $\rho_G=\kappa$ 在 $W$ 大集成立。新结论去除了 $a(G)>M$ 和 $a(F)>j(M)$ 的可能，并把完整严格界问题精确归约到排除等号。尚未由本篇排除低共尾端点、高共尾端点或内部情形。
