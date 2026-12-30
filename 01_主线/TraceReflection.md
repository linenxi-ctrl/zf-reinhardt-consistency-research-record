# 可数交若遗漏记录，较低的正则层必须同时出现障碍

> **第三十七轮更新。** 下文第 1 节式 (1) 已由[短交的共同像段](SimultaneousTraces.md)排除。关键是先在较大的固定奇异基数上对限制去重，再选较小的固定正则层。下文的条件推论保留，未推出 (5) 在任何小层确实成立。

第三十六轮　2026-12-28　[全记录](AllRecords.md) · [共尾拼表](CofinalTables.md) · [本轮总结](Round36Summary.md)

## 1　要排除的情形

工作于[第三十五轮指定层](SmallProjection.md)。写 $\kappa=\operatorname{crit}(j)$，$\delta=\eta^+$，$j(\delta)=\delta$。给定 $\delta$ 上的闭无界集表 $\vec C=\langle C_a:a<\gamma\rangle$ 及一条**已经给出**的序列 $s:\omega\to j(\gamma)$。记

$$
C'_i=j(\vec C)(s(i)),\qquad D=\bigcap_{i<\omega}C'_i.
$$

记 $\mathcal R$ 为[全高度的严格下降关系](AllRecords.md)。假设存在 $x,l<\delta$，使

$$
\forall y\in D\setminus(l+1)\quad
\operatorname{cf}(y)=\omega\ \Longrightarrow\ \mathcal R(y)\ne\mathcal R(x).
\tag{1}
$$

若交集在一条指定采样下漏掉一份实际记录，任取该记录的见证 $x$ 就得到 (1)。漏掉一个正次数同样蕴涵 (1)，由[精确次数定理](ExactPatterns.md)取见证。以下推导只是假设 (1) 的后果，并不预设反例存在。

由[全记录第 2 节](AllRecords.md)取 $q<\eta$，使 $\mathcal R(q)=\mathcal R(x)$，$\operatorname{cf}(q)=\omega$。固定

$$
b=\max\{\omega,\kappa,S_0(q),\Theta(V_{\eta_0})\}<\eta.
$$

后文的 $\tau$ 可以取 **每一个** 位于 $(b,\eta)$ 且由 $j$ 固定的正则基数。这样的 $\tau$ 共尾于 $\eta$。在每个充分大的固定 $\eta_n$ 之上取最小的正则基数，它仍小于 $\eta$，见[固定端点第 1 节](FixedGaps.md)。最小性的参数固定，因此这个正则基数也固定。

## 2　把同一记录送进小层

写 $\mathcal F_{j,\tau}=\{A\subseteq\tau:\exists E\subseteq\tau\ (E\text{ 闭无界且 } j(E)\subseteq^*A)\}$。这里尾段包含相对于 $\tau$。保留原来的 $H_\beta$ 和 $S_\beta$，即使 $\beta\ge\tau$ 也不更换定义。

**引理。** 若 $d:\tau\to\delta$ 严格递增且连续，则

$$
S_\beta(j(d)(q))=j(d)(S_\beta(q))\qquad(\beta<\eta).
\tag{2}
$$

因 $S_\beta(q)\le S_0(q)<\tau=j(\tau)$，右边有定义，且由[逐点复合](EventualClosure.md)是合格上界。若有更小的候选 $z\in H_\beta$，则 $j(d)(q)\le z<j(d)(S_\beta(q))$。取最后一个满足 $j(d)(a)\le z$ 的 $a$。可行集非空且有界于 $\tau$，连续性给出最大值。这个运算是源端对应运算的像，空集或无界时补零。于是 $a\in H_\beta$ 且 $q\le a<S_\beta(q)$，矛盾。$\square$

尤其，$\mathcal F_{j,\tau}$ 的每个成员在每个尾段都实现 $\mathcal R(q)$，且可取可数共尾度点。只需把源闭无界集截到足够晚处，再取递增枚举代入 (2)。此处值域为 $\tau$，所需下界只在 $\tau$ 内。

## 3　在每个合适端点上检验所有共尾映射

取 $\delta$ 中的闭无界集 $B$，由严格高于 $l$、是 $D$ 的极限点且满足 $j\,''\rho\subseteq\rho$ 的极限序数 $\rho$ 组成。$D$ 闭无界，因为已给出可数列。闭合点条件只用集合 $j\restriction\delta$。

固定第 1 节的任意 $\tau$。对每个 $\rho\in B$ 且 $\operatorname{cf}(\rho)=\tau$，以及任意严格递增连续共尾映射 $d:\tau\to\rho$，有

$$
j(\rho)=\sup j\,''\rho=\rho.
\tag{3}
$$

因为 $j(\tau)=\tau$ 且 $j\,''\tau$ 在 $\tau$ 中共尾，$j(d)$ 在 $j\,''\tau$ 上的值共尾于 $j(\rho)$。这些值为 $j(d(a))$，$a<\tau$，应用 $\rho$ 的闭合性即可。这样的 $\rho$ 无界，取 $B$ 的连续递增枚举，在共尾度为 $\tau$ 的索引处求值即可。

对源表逐项作同一个变换

$$
E_a=\{z<\tau:d(z)\in C_a\},
\qquad
T_a=\begin{cases}
E_a & E_a\text{ 在 }\tau\text{ 中闭无界},\\
\tau & \text{其余情形}.
\end{cases}
$$

目标处由于 $C'_i\cap\rho$ 在 $\rho$ 内闭无界，$j(d)$ 在 $\rho$ 内的值域也闭无界，而 $\operatorname{cf}(\rho)>\omega$，两者的交闭无界。故不会触发替换，并且

$$
T'_i=j(\vec T)(s(i))=\{z<\tau:j(d)(z)\in C'_i\}.
\tag{4}
$$

于是 $\bigcap_i T'_i$ 在某个尾段没有可数共尾度的 $\mathcal R(q)$ 见证。这里 (2) 的证明也适用于任意 $z<\tau$，因为 $S_0(z)<\tau$ 由 $j\,''\tau$ 共尾保证。若有任意高的见证，取 $j(d)(z)>l$，由 (2) 及连续性送回 (1) 即得矛盾。整个过程使用同一列 $s$ 和同一个 $q$，并未选择所有端点的共尾映射组成的一列。

## 4　小层上不能用短表覆盖

设 $\tau=\aleph_\zeta$，记 $\Lambda_\tau=\aleph_{\zeta+\kappa}$。以下是[像滤子第 2–3 节](ImageClubFilter.md)在这里所需的版本。

* 任意长度小于 $\Lambda_\tau$ 的 $\tau$ 上闭无界集表，其像的全部成员都在 $\mathcal F_{j,\tau}$ 中。长度至多 $\tau$ 时直接用源端的对角交。若有更长的最短反例，则表长是初始序数，且在该处 $j$ 不连续，否则截短即可。介于 $\tau$ 和 $\Lambda_\tau$ 之间的初始序数都固定，因为 $j(\zeta)=\zeta$ 且小于 $\kappa$ 的偏移量都固定，矛盾。
* $\mathcal F_{j,\tau}$ 对可数个已给成员的交封闭。对各项所有源闭无界见证，用 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11)在 $\eta_0$ 处取一张按 $V_{\eta_0}$ 的子集编号的共同命中表。去掉无关输出，余下全是源闭无界集。因 $\tau>\Theta(V_{\eta_0})$ 且正则，取交仍闭无界。其像在每个目标成员中都有一个尾段，取各项最小例外界的上确界即可。无须同时选出一列源见证。

称 $\tau$ 上的闭无界集族 $\mathcal B$ **从尾段细化** $\vec T$，若对每个 $a<\gamma$ 都有某个 $F\in\mathcal B$ 满足 $F\subseteq^*T_a$。不要求 $\mathcal B$ 中的集合也出现在 $\vec T$ 里。

**必要条件。** 在 (1) 下，第 3 节每一个 $\tau,\rho,d$ 得到的源表 $\vec T$ 都没有基数小于 $\Lambda_\tau$ 的可良序尾段细化族。

若有，取像后每个 $T'_i$ 都包含 $j(\mathcal B)$ 中某个成员的尾段。由第一条和向上封闭，每个 $T'_i$ 在 $\mathcal F_{j,\tau}$ 中。由第二条及第 2 节，交集必有任意高的 $\mathcal R(q)$ 见证，矛盾。$\square$

特别地，$\vec T$ 的不同输出按首次出现可良序，故其数量至少是 $\Lambda_\tau$。于是

$$
\Lambda_\tau\hookrightarrow\mathcal P(\tau)
\qquad\text{对每个充分大的固定正则 }\tau<\eta.
\tag{5}
$$

对尾段相等的输出只留最先出现的一项后，数目仍然至少为 $\Lambda_\tau$。在本节中甚至能对这些 $\tau$ 同时取单射。固定 $B$ 的递增连续枚举 $h$，统一取 $\rho=h(\tau)$ 和 $d=h\restriction\tau$。对这张指定的表按首次出现去重，取前 $\Lambda_\tau$ 项即可。没有对所有可能的 $\rho$ 同时选择共尾映射。

**充分条件。** 若在 $\eta$ 下共尾多个固定正则 $\tau$ 上，$\mathcal P(\tau)$ 不容许 (5) 的单射，则所有可数交都保留全部实际记录。对单个目标记录，有一个超过其 $b$ 的这样的 $\tau$ 即已足够。本轮未从给定公理证明这些小层满足该额外条件。

## 5　只计算新出现的限制

对任意已给出的源闭无界集列 $\langle F_a:a<\delta\rangle$，先在 $\delta$ 上构造对角交 $E$，即要求 $z\in E$ 时对每个 $a<z$ 都有 $z\in F_a$。将第 3 节的 $B$ 再交上 $E$ 的极限点集。对这样的 $\rho$，$d^{-1}(E)$ 闭无界于 $\tau$，并在每个 $d^{-1}(F_a)$（$a<\rho$）里包含一个尾段。因此第 4 节的下界在删去所有含有 $d^{-1}(E)$ 某个尾段的输出后仍成立。否则把 $d^{-1}(E)$ 这一项添回短细化族即可。

特别可以预先列出每个源初段上每种实际限制的最早代表。每个 $\alpha<\delta$，不同的 $C_a\cap\alpha$ 用一次单射 $\alpha\to\eta$ 编码后可映入 $V_{\eta+1}$，按首次出现的序型小于 $\delta$。故用 $\alpha$ 和该限制的出现序号组成一对，就能把所有代表按 $\delta\times\delta$ 编号。取一张固定的 $\delta$ 长枚举，空位补为全集。对给定的 $\alpha$，所有这些代表在枚举中的位置有一个共同的严格上界 $f(\alpha)<\delta$，由正则性取最小这样的界即可。

再要求 $\rho$ 是 $f$ 的闭合点。于是每个更短初段的全部代表都在 $\rho$ 以前列出。对第 4 节剩余的至少 $\Lambda_\tau$ 种不同限制，任何给出该限制的源行都不能在 $\rho$ 以前充当过某个较短初段的最早代表，否则它已被对角交处理。换言之，每条这样的行在每个较短初段都可由早先的行代替，却在整个 $\rho$ 上无法由那些行代替。此处指 $\rho$ 上的限制，未断言原行在全表中首次出现的编号就是 $\rho$。

上述下界对同一闭无界集 $B$ 内所有适用的 $\rho$ 及所有连续共尾映射都成立。它给出了检验可数交反例的另一个条件，没有把这些下界当作矛盾。

## 6　固定一个小层也要有无穷多个不同的坏成员

固定 $\tau$，允许改变 $\rho,d$。定义 $I_\tau$ 为那些 $i<\omega$，使得**有**一对第 3 节允许的 $\rho,d$ 满足 $T'_i\notin\mathcal F_{j,\tau}$。仍可使用第 5 节缩小过的 $B$。

**命题。** 若 (1) 成立，则

$$
\sup_{i\in I_\tau}\ell(C'_i)=\eta,\qquad
\ell(C)=\min\{a<\eta:L_a(C)\}.
\tag{6}
$$

特别地，对每个固定的 $\tau$ 都有无穷多个不同的原成员必须出问题。并未断言同一对 $\rho,d$ 能同时见证它们全部出问题。

证明只需对每个 $a<\eta$ 同时处理所有满足 $L_a(C'_i)$ 的项。把这些项的交记为 $G$，空交取全集。由[局部表示第 3 节](LocalClubCodes.md)，$G$ 闭无界并满足某个 $L_c(G)$。

**在指定的源闭无界集 $B$ 内取像段。** [全记录第 3 节](AllRecords.md)的局部包含引理可以加上 $\operatorname{ran}(e)\subseteq B$。具体地，在选择辅助端点的闭无界集时交上 $B$ 的极限点集，所有 $\rho_n$ 都成为 $B$ 的极限点。求得每一段的源闭无界集 $E_n$ 后，将其与 $B\cap\rho_n$ 相交。因 $\operatorname{cf}(\rho_n)>\omega$，各段仍闭无界，取像后仍包含在 $G$ 中，所有端点也在 $B$ 内。保留前 $\eta+1$ 项得到连续严格递增的 $e$，满足

$$
\operatorname{ran}(e)\subseteq B,\qquad
\operatorname{ran}(j(e))\subseteq G.
$$

令 $\rho=e(\tau)$，$d=e\restriction\tau$。这对参数符合第 3 节的要求，$j(d)$ 的整个值域已在 $G$ 内。因此所有满足 $L_a(C'_i)$ 的项在 (4) 的右侧都给出全集 $\tau$。其余项中必有一项不在 $\mathcal F_{j,\tau}$ 内，否则第 4 节的可数交论证会给出矛盾。这个 $i$ 就满足 $\ell(C'_i)>a$，证明 (6)。$\square$

## 7　原索引处的超滤子要能投影到哪些基数

令 $U_i=\{A\subseteq\gamma:s(i)\in j(A)\}$。对每个 $i\in I_\tau$，存在一个初始序数 $\nu$ 和函数 $p:\gamma\to\nu$，使

$$
\Lambda_\tau\le\nu<\Theta(\mathcal P(\tau))<\eta,\qquad
A\in U_i\ \Longrightarrow\ |p\,''A|=\nu .
\tag{7}
$$

这就是说 $p$ 把 $U_i$ 推到 $\nu$ 上的均匀超滤子。

固定一对见证 $i\in I_\tau$ 的 $\rho,d$。考察所有 $A\in U_i$ 在源表 $\vec T$ 上给出的输出基数 $|\{T_a:a\in A\}|$，取其中最小的 $\nu$ 及一次见证 $A_0$。若 $\nu<\Lambda_\tau$，将该子表按首次出现去重并重新编号至 $\nu$，因 $s(i)\in j(A_0)$，其像中有 $T'_i$，违反第 4 节。上界由不同输出组成 $\mathcal P(\tau)$ 的可良序子集给出，$\mathcal P(\tau)$ 又包含在某个 $V_{\eta_n}$ 内。用一次双射给 $A_0$ 上的不同输出编号，定义 $p$，其余位置填零。对任何 $A\in U_i$，$A\cap A_0\in U_i$，由最小性其输出数至少为 $\nu$，所以 $|p\,''A|=\nu$。$\square$

**相反方向的充分检验。** 固定记录和一个适用的小层 $\tau$。若那些能作 (7) 所述投影的 $U_i$ 对应的 $\ell(C'_i)$ 有共同上界小于 $\eta$，则交集保留该记录。特别地，只要这样的原成员仅有限多个就足够。若能对共尾多个 $\tau$ 做到这一点，则交集保留全部记录。

对每个固定 $i$，[小投影定理](SmallProjection.md)给出一个 $\mu_i<\eta$，它限制 (7) 中所有可能的 $\nu$。确实 $p$ 在某个 $U_i$ 成员上通过 $\mu_i$ 分解，故 $\nu\le|\mu_i|$。因此一个固定 $i$ 只会在有界的 $\tau$ 范围出问题。而对每个给定的 $\tau$，(6)–(7) 又要求无共同局部界的一批成员出问题。由于 $\operatorname{cf}(\eta)=\omega$，这两个量词目前仍然相容。
