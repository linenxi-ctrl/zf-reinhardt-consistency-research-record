# 保留全部变化记录的精确清单长度

第三十七轮　2026-12-28　[短交证明](SimultaneousTraces.md) · [平稳分割界](LimitReflection.md) · [本轮总结](Round37Summary.md)

## 1　定理与边界

工作于[指定层](SmallProjection.md)。$\eta=\sup_n\eta_n>\lambda=\sup_n j^n(\operatorname{crit}(j))$，$\delta=\eta^+$ 正则，$\Theta(V_\eta)=\delta$。用 $\mathsf{ZF}(j)$，初等性只对纯集合公式使用。

给定 $\delta$ 上的闭无界集族 $\langle C_i:i\in I\rangle$。每个成员只须满足如下局部序数表示。对每个 $\beta<\delta$，分别存在序数 $\gamma$、表 $F:\gamma\to\mathcal P(\beta)$ 和位置 $u<j(\gamma)$，使

$$
C_i\cap j(\beta)=j(F)(u).
\tag{1}
$$

特别允许每项分别来自某张可良序闭无界集表的像，即使原表有任意序数长度。记 $D=\bigcap_i C_i$，$P_y=\{i:y\notin C_i\}$。

**长交定理。** 若实际出现的非空 $P_y$ 少于 $\delta$ 种，则对任意源闭无界集 $B\subseteq\delta$ 和 $l<\delta$，有正规函数 $e:\eta+1\to\delta$ 满足

$$
\operatorname{ran}(e)\subseteq B\setminus(l+1),\qquad
\operatorname{ran}(j(e))\subseteq D\setminus(l+1).
\tag{2}
$$

因此存在一个 $l<L<\delta$，对每个 $x<\delta$ 都有

$$
y\in D\cap(l,L),\qquad
\operatorname{cf}(y)=\omega,\qquad
\forall b<c<\eta\quad
S_c(y)<S_b(y)\ \Longleftrightarrow\ S_c(x)<S_b(x).
\tag{3}
$$

下列清单均满足条件。

* **任意序数长度 $\xi<\delta$**，包括 $\eta$ 以及 $\eta$ 到 $\delta$ 之间的所有序型。
* $I=V_\eta$，或者更一般地 $\delta\not\hookrightarrow\mathcal P(I)$。
* 即使指标更大，只要不同的非空排除模式少于 $\delta$ 种也足够。

确实，$\xi<\delta$ 时可单射进 $\eta$，而[小投影第 1 节](SmallProjection.md)给出 $\delta\not\hookrightarrow\mathcal P(V_\eta)$。不同模式按首次出现可良序。第 6 节给出恰好 $\delta$ 项的反例，所有成员来自**同一张**表的像，交本身仍闭无界。因此对序数长度和模式数量，这个严格不等号均无法删除。

证明路线为[反射引理](ReflectedBounds.md) → [短交定理](SimultaneousTraces.md) → [平稳分割界](LimitReflection.md)第 2 节 → 下文。这里只借用分割界，未把极限点反射当作整段包含。

## 2　先把指标换成 $V_\eta$

若没有非空模式，$D=\delta$，以下可用一项全集替代。否则对每个非空模式 $P_y$，把它自己当作一个非空见证集。各模式按首次出现排序，序型小于 $\delta$，可用一次单射重排至 $\eta$。由[小投影第 2 节的命中引理](SmallProjection.md)，有从 $V_\eta$ 的子集出发的表，值域命中所有这些模式。去掉无关输出并用一个固定指标补齐，得 $p:V_\eta\to I$。于是

$$
D=\bigcap_{v\in V_\eta} C_{p(v)}.
$$

若某点不在左边，它的非空排除模式已被命中，故也不在右边。逆向包含直接成立。下文重记这张清单为 $\langle C_v:v\in V_\eta\rangle$，置

$$
I_n=V_{\eta_n},\qquad D_n=\bigcap_{v\in I_n} C_v,\qquad D=\bigcap_{n<\omega} D_n.
$$

由 $\Theta(V_\eta)=\delta$，$D$ 闭无界。只知道 $D_n$ 各自有共同像段，并不自动给出 $D$ 的共同像段。下面在同一个端点考察所有 $D_n$。

## 3　在同一端点上可以作可数交

固定不可数正则基数 $\tau$，满足 $\Theta(V_{\eta_0})<\tau<\eta$。这里不要求 $j(\tau)=\tau$。对 $\operatorname{cf}(\alpha)=\tau$、$\alpha<\delta$ 及 $G\subseteq\delta$，记

$$
M_\alpha(G)\quad\Longleftrightarrow\quad
\exists E\subseteq\alpha\quad
E\text{ 在 }\alpha\text{ 中闭无界，且 } j(E)\subseteq G.
$$

**引理。** $M_\alpha(D)$ 等价于对每个 $n$ 有 $M_\alpha(D_n)$。

只证从右到左。令 $W_n$ 为 $\alpha$ 中所有见证 $M_\alpha(D_n)$ 的闭无界集组成的非空集合。用 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11) 在 $\eta_0$ 处取按 $V_{\eta_0}$ 的子集编号的一张表，值域命中所有 $W_n$。仅保留在 $\bigcup_n W_n$ 中的输出，取全部保留输出的交 $E$。由 $\operatorname{cf}(\alpha)=\tau>\Theta(V_{\eta_0})$，这个交仍闭无界于 $\alpha$，见[全记录第 3 节](AllRecords.md)的取交证明。对每个 $n$，$E$ 包含于一项实际命中的见证，故 $j(E)\subseteq D_n$。于是 $M_\alpha(D)$。$\square$

这里先从源端取交再用包含关系。没有把 $j(E)$ 写成所有原输出的逐项像的交。

## 4　假如一个端点失败，怎样保留其失败原因

设 $S=\{\alpha<\delta:\operatorname{cf}(\alpha)=\tau\}$。预先固定 $m$ 使 $\eta_m>\max(\lambda,j(\tau))$，写 $Z=V_{\eta_m}$。对 $A=\{\alpha\in S:\neg M_\alpha(D)\}$ 中的每个 $\alpha$，取使 $M_\alpha(D_n)$ 失败的最小 $n=n_\alpha$。它由第 3 节存在。记

$$
\mathcal W_\alpha=
\left\{J\subseteq I_{n_\alpha}:
\neg M_\alpha\left(\bigcap_{v\in J}C_v\right)\right\}.
\tag{4}
$$

**第一步。每个 $\mathcal W_\alpha$ 都包含一张 $Z$ 编号表的值域。**

只对当前 $\alpha$ 取一条正规共尾映射 $d:\tau\to\alpha$。在 $j(d)$ 的值域内，每个未通过 $D_{n_\alpha}$ 的点都有非空见证集

$$
U_z=\{v\in I_{n_\alpha}:j(d)(z)\notin C_v\}
\qquad (z<j(\tau),\ j(d)(z)\notin D_{n_\alpha}).
$$

至少有一个这样的点，否则 $\operatorname{ran}(d)$ 就会见证 $M_\alpha(D_{n_\alpha})$。因为 $j(\tau)<\eta_m$，用同一命中推论取 $f:Z\to I_{n_\alpha}$ 命中每个 $U_z$，删除多余输出后用一个已有输出补齐。令 $J=\operatorname{ran}(f)$。于是

$$
\operatorname{ran}(j(d))\cap\bigcap_{v\in J}C_v
=\operatorname{ran}(j(d))\cap D_{n_\alpha}.
\tag{5}
$$

若有闭无界集 $E\subseteq\alpha$ 使 $j(E)\subseteq\bigcap_{v\in J}C_v$，则 $E\cap\operatorname{ran}(d)$ 仍闭无界于 $\alpha$，因为 $\tau>\omega$。取像后由 (5) 落在 $D_{n_\alpha}$ 内，矛盾。故 $J\in\mathcal W_\alpha$。$d$ 只在这次存在性证明中使用。

**第二步。只须同时处理少于 $\lambda$ 种实际失败。**

用二元组 $(n_\alpha,\mathcal W_\alpha)$ 给 $A$ 着色。关键在于

$$
\mathcal W_\alpha\subseteq\mathcal P(V_{\eta_{n_\alpha}}),\qquad
(n_\alpha,\mathcal W_\alpha)\in V_\eta .
$$

先找到一个失败的 $n_\alpha$，才有这个秩界。若直接把所有 $V_\eta$ 子族的失败情况作成一张表，上式的秩界就失去了。不同颜色按首次出现可良序，由 $\Theta(V_\eta)=\delta$，共有少于 $\delta$ 种。由[平稳分割界第 2 节](LimitReflection.md)，删去非平稳颜色纤维的并后，剩下少于 $\lambda$ 种颜色。取闭无界集 $B_1$ 避开删去的部分。

**第三步。将所有剩余颜色的失败合在一张小表内。**

对每种剩余颜色 $(n,\mathcal W)$，所有满足 $\operatorname{ran}(f)\in\mathcal W$ 的 $f:Z\to I_n$ 组成非空见证集。由第一步对该颜色的**首次出现处**证明非空即可。对这少于 $\lambda<\eta_m$ 个见证集再用一次命中推论。删除无关输出并补齐，得到 $p_*:Z\times Z\to V_\eta$，使每种剩余颜色都有一个 $J\in\mathcal W$ 包含于 $\operatorname{ran}(p_*)$。若没有剩余颜色，可取常值表。置

$$
D_*=\bigcap_{z\in Z\times Z} C_{p_*(z)}.
$$

于是

$$
\alpha\in S\cap B_1,\qquad M_\alpha(D_*)\quad\Longrightarrow\quad M_\alpha(D).
\tag{6}
$$

确实，若 $\alpha$ 失败，所保留的某个 $J\in\mathcal W_\alpha$ 满足 $D_*\subseteq\bigcap_{v\in J}C_v$，于是 $D_*$ 的见证会反驳 (4)。注意一般只有 $D\subseteq D_*$。式 (6) 传递存在性，不保证对 $D_*$ 的某个特定见证原封不动也可用于 $D$。

## 5　从平稳多个端点拼成一整段

**端点结论。** 对每个第 3 节允许的 $\tau$，平稳多个 $\alpha\in S$ 满足 $M_\alpha(D)$。

给定任意闭无界集 $B'\subseteq\delta$。由 $Z\times Z\in V_\eta$，对 $D_*$ 使用[短交的共同像段定理](SimultaneousTraces.md)，给定源闭无界集 $B'\cap B_1$。得到正规 $h:\eta+1\to B'\cap B_1$，其像函数的值域在 $D_*$ 中。置 $\alpha=h(\tau)$。$h\,''\tau$ 闭无界于 $\alpha$，且 $j(h\,''\tau)=j(h)\,''j(\tau)\subseteq D_*$。由 (6) 得 $M_\alpha(D)$，而 $\alpha\in B'\cap S$。$\square$

**拼段。** 回到第 1 节给定的 $B,l$。递归取严格递增的正则基数 $\tau_n<\eta$，超过 $\eta_n,\Theta(V_{\eta_0}),\omega$，每步取最小者，由[反射引理](ReflectedBounds.md)存在。令 $l_0=l$，取最小的 $\alpha_n>l_n$ 使 $\alpha_n\in\operatorname{acc}(B)$、$\operatorname{cf}(\alpha_n)=\tau_n$ 且 $M_{\alpha_n}(D)$，并设 $l_{n+1}=\alpha_n$。端点结论保证递归可行。$M$ 的定义只需集合参数 $j\restriction\mathcal P(\delta)$。

令 $W_n$ 由满足以下条件的 $E$ 组成。$E$ 闭无界于 $\alpha_n$，$E\subseteq B\cap(l_n,\alpha_n)$，且 $j(E)\subseteq D$。$W_n$ 非空，因为在 $\alpha_n$ 内将已有见证与 $B$ 的尾段相交仍闭无界。用命中推论在 $\eta_0$ 处取 $T$ 命中所有 $W_n$，它是 $V_{\eta_0}$ 的部分满射像。置

$$
E_n=\bigcap(T\cap W_n),\qquad
\alpha_*=\sup_n\alpha_n<\delta,\qquad
E^*=\bigcup_n(E_n\cup\{\alpha_n\})\ \cup\ \{\alpha_*\}.
$$

每个 $E_n$ 仍属于 $W_n$，细节同第 3 节。各端点和最终上确界补齐后 $E^*$ 闭有界且在 $B$ 内。每段序型至少为 $\tau_n$，所以 $\operatorname{otp}(E^*)\ge\eta+1$。取像后 $j(\alpha_n)$ 属于 $D$，因为它是 $j(E_n)$ 的极限点。$j(\alpha_*)=\sup_n j(\alpha_n)$ 也在 $D$ 内。$j$ 固定 $\omega$ 及各自然数，故 $j(E^*)$ 整体在 $D$ 中，且全部严格超过 $j(l)\ge l$。取 $E^*$ 的前 $\eta+1$ 项得 (2)。

最后由[全记录第 2、4 节](AllRecords.md)将任意 $x$ 的记录压到共尾度为 $\omega$ 的 $q<\eta$，再取 $y=j(e)(q)$。所有高度的读数都与 $j(e)$ 交换，故 $L=j(e)(\eta)+1$ 给出 (3)。$\square$

## 6　恰在 $\delta$ 项时失效

令 $A=\{\alpha<\delta:j\,''\alpha\subseteq\alpha\}$。它是闭无界集，含零。闭性来自对初段的并，任意下界以上反复越过当前初段的全部 $j$ 值，取可数步的上确界即可得到更大的闭合点。

对每个 $i<\delta$，令

$$
C_i=(i+1)\ \cup\ \{z<\delta:j(i)<z\}.
$$

每项都闭无界，且 $y\in C_i$ 恰好表示 $i<y$ 蕴涵 $j(i)<y$。因此 $\bigcap_{i<\delta}C_i=A$。所有 $C_i$ 都在**同一张可良序表的像**里。源端列出所有 $a\le b<\delta$ 给出的 $(a+1)\cup\{z:b<z<\delta\}$。这族由固定的 $\delta$ 纯定义，取像后仍是原族，选用目标表的最小合法位置即可得到一条 $\delta$ 长的索引列。无需 $i$ 为像序数。

若 $y\in A$ 且 $\operatorname{cf}(y)=\omega$，沿一条可数共尾列有 $j(y)=\sup j\,''y=y$。故 $y\in H_0$，$\mathcal R(y)$ 为空。另一方面，$\kappa=\operatorname{crit}(j)$ 不在 $H_0=j\,''\delta$，而 $\bigcup_{b<\eta}H_b=\delta$，所以 $\mathcal R(\kappa)$ 非空。取 $x=\kappa$ 就违反 (3)。此反例直接有 $\delta$ 种非空排除模式。对 $y\notin A$，$P_y$ 是 $y$ 的非空尾段，故 $\sup\{i+1:i\in P_y\}=y$。这样的 $y$ 无界，例如取任意高的被移动序数 $i<\delta$，再取 $y=i+1$。被移动序数可由任意高的固定点加 $\kappa$ 得到，固定点由迭代可数次取上确界得到。

因此先前的有限交、可数交以及更长的清单都有同一个精确界。即使额外要求交仍闭无界，仍不能把保证范围扩大到 $\delta$ 项。这里讨论的是**同时参加取交的目标成员数**，对提供单个成员的源表长度没有上限。

## 7　像滤子不对对角交封闭

反例还可写为更简单的对角交。令 $T_i=\{z<\delta:z>i\}$。则

$$
\triangle_{i<\delta} j(T_i)
=\{y<\delta:\forall i<y\quad j(i)<y\}=A.
$$

每个 $j(T_i)$ 在[像滤子](ImageClubFilter.md) $\mathcal F_j$ 内，而 $A$ 不在其中。若 $A$ 包含某个 $j(E)$ 的尾段，取更高的源尾段并在 $E$ 中取前 $\eta+1$ 项，其像会在 $A$ 中给出 (3)，违反第 6 节。因此 $\mathcal F_j$ 虽对小于 $\delta$ 项的交封闭，却不正规。这里使用序列 $\langle j(T_i):i<\delta\rangle$，它不同于 $j(\langle T_i:i<\delta\rangle)$。后者的第 $i$ 项为 $T_i$，对角交是全集。

## 8　若每个成员本身就是一个像

任给一族 $\delta$ 上的闭无界集 $C_i$，若对每个 $i$ 都有闭无界集 $E$ 使 $C_i=j(E)$，且交 $D$ 无界，那么无论有多少项，都有某个闭无界集 $A_0$ 使 $j(A_0)\subseteq D$。

取 $A_0=\{\alpha<\delta:j(\alpha)\in D\}$。对每项和它的任一源见证 $E$，有 $A_0\subseteq E$，且对每个 $\alpha$，$j(\alpha)\in C_i$ 等价于 $\alpha\in E$。所以 $A_0$ 闭。又 $D$ 闭无界，其与第 6 节 $A$ 的交有无界多个可数共尾度点。这些点都固定，均属于 $A_0$。故 $A_0$ 闭无界，逐个验证 $j(A_0)\subseteq C_i$ 即可。

这说明第 6 节的反例确实需要容许像表中的新成员。第 7 节虽然仅用了逐项像，却作的是对角交，两个结论相容。

## 9　余下的区别

式 (2) 对每个源闭无界集和每个下界给出一段。[第四十二轮](GlobalProjection.md)进一步给出任意单项的源闭无界集全像，包括只要求式 (1) 的局部序数表。对每个非空模式取相应位置块的补集，它包含一个原成员，故也在 $\mathcal F_j$ 中。对这些补集取少于 $\delta$ 项的交便得 $D\in\mathcal F_j$，无需选择模式代表。第 6–7 节的边界反例仍然有效。
