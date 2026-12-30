# 在各个内模型中，初段需要多少种不同的行

第三十八轮　2026-12-28　[矩形判据](ClubRectangles.md) · [两种乘积](CommutingMeasures.md) · [本轮总结](Round38Summary.md)

> **第四十二轮更新。** [全局投影](GlobalProjection.md)在外部给出了原表的一张短表，可同时截短到所有初段。把这张表的序数资料加入相对 HOD 即满足第 6 节的存在性检验，不要求每个内模型都已有它。

## 1　一个可在 ZFC 内部单独使用的引理

本节暂在 ZFC 中工作。假设 $\delta$ 是带非主 $\delta$ 完备超滤子 $N$ 的不可数基数，$D$ 是非零序数 $\gamma$ 上的超滤子。假设对每个 $p:\gamma\to\delta$ 都有 $\rho<\delta$，使

$$
\{a:p(a)<\rho\}\in D.
\tag{1}
$$

给出任意 $\langle X_a\subseteq\delta:a<\gamma\rangle$。定义限制到 $\alpha$ 后所需的最小行数

$$
w(\alpha)=\min_{A\in D}|\{X_a\cap\alpha:a\in A\}|\qquad(\alpha\le\delta).
$$

它不减。对每个 $\alpha<\delta$ 有 $w(\alpha)<\delta$，因为 $\delta$ 是强极限。后一点可直接验证。若有单射 $\delta\to\mathcal P(\alpha)$，逐位由 $N$ 决定取值，对 $\alpha$ 项取交就得到单射在一个 $N$ 成员上恒定。

**定理。** 对任意非零基数 $\mu<\delta$，有

$$
w(\delta)\le\mu\quad\Longleftrightarrow\quad
\forall\alpha<\delta\qquad w(\alpha)\le\mu.
\tag{2}
$$

右推左。对每个 $\alpha<\delta$ 取一张 $T_\alpha:\mu\to\mathcal P(\alpha)$，使

$$
A_\alpha=\{a:X_a\cap\alpha\in\operatorname{ran}(T_\alpha)\}\in D .
$$

这一步确实在 ZFC 内选取整列。定义 $T(i)\subseteq\delta$，令 $z\in T(i)$ 当且仅当 $\{\alpha>z:z\in T_\alpha(i)\}\in N$。每个 $\beta<\delta$，同时对 $i<\mu,z<\beta$ 的所有位取交，因 $\mu\cdot|\beta|<\delta$，有

$$
\{\alpha>\beta:\forall i<\mu\quad T_\alpha(i)\cap\beta=T(i)\cap\beta\}\in N .
$$

取其中任意一项，利用 $A_\alpha$，得到

$$
G_\beta=\{a:\exists i<\mu\quad X_a\cap\beta=T(i)\cap\beta\}\in D.
$$

若 $X_a$ 不等于任何 $T(i)$，对各 $i$ 取最小分歧坐标。由 $\delta$ 正则，这些分歧已有共同严格上界 $p(a)<\delta$，取最小者。在存在整行相等时填零。由 (1) 得到 $\rho<\delta$ 使 $p(a)<\rho$ 在一个 $D$ 成员上成立。把它和 $G_\rho$ 相交，该交上的每个 $X_a$ 都必须等于某个 $T(i)$。故 $w(\delta)\le\mu$。反向只须逐行截短。$\square$

若各 $X_a$ 闭无界，$w(\delta)<\delta$ 就给出一个矩形。取见证 $A$，那么 $\bigcap_{a\in A}X_a$ 只涉及少于 $\delta$ 个不同闭无界集，仍闭无界。这个充分条件还适用于任一按行缩小过的闭无界集表。

## 2　内部可检查的充要条件

回到[上篇第 4 节](CommutingMeasures.md)的任意 $M=\operatorname{HOD}[U,W,R,\ldots]$。允许额外指定任意有限个集合谓词。固定 $\vec C,U$，**不预设失败**。在 $M$ 内用 $D=U_0=U\cap M$，$N=W_0=W\cap M$。式 (1) 对 $M$ 的每个函数成立，因为 $j(p)(\xi)<\delta$，选一个更大的 $j(\rho)$ 后，所得初段的逆像仍在 $M$。无需假定 $U_0$ 非主。记在 $M$ 中按 $\vec C$ 算得的函数为 $w_M$。

**在任何一个这样的 $M$ 中**，以下两项等价。

* 有 $A\in U_0$，使 $\bigcap_{a\in A}C_a$ 无界。
* 有一张 $M$ 中的闭无界集表 $\langle X_a:a<\gamma\rangle$，满足 $X_a\subseteq C_a$，且其在 $M$ 中计算的初段最小行数在 $\delta$ 内有共同严格上界。

第一项给出 $E=\bigcap_{a\in A} C_a$，令 $X_a=E$（$a\in A$），其余位置取原行。最小行数处处为 1。反向由第 1 节得到。任一模型中成立都足以在外面得到 $C'\in\mathcal F_j$，因为闭无界性、无界性及所需的包含关系对这张表绝对。若在 $V$ 中已有矩形，则可以把其第一边作为额外谓词加入，得到至少一个满足条件的 $M$。没有断言每个较小的 $M$ 都看得到外面的矩形。

特别地，若 $w_M$ 对原表已有共同界，连初步缩小都不需要。若 $U_0$ 能推到均匀超滤子的那些 $M$ 中小于 $\delta$ 的基数有界，则这个判据对 $M$ 中**每张**闭无界集表都成立。证明见下节。

## 3　失败迫使内部出现无界多个均匀投影

假设 $C'\notin\mathcal F_j$。对上述每个 $M$，甚至对每一张在 $M$ 里逐项缩小的闭无界集表，第 1–2 节给出

$$
\sup_{\alpha<\delta} w_M(\alpha)=\delta.
\tag{3}
$$

下文对原表书写。对每个 $\alpha<\delta$，令 $\nu=w_M(\alpha)$，在 $M$ 中取一个达到最小值的 $A\in U_0$。用双射把 $A$ 上的不同限制编号到 $\nu$，域外补零得 $p_\alpha:\gamma\to\nu$。对每个 $H\in U_0$，$H\cap A\in U_0$，故在 $M$ 中有

$$
|p_\alpha\,''H|=\nu.
\tag{4}
$$

因此 $(p_\alpha)_*U_0$ 是 $\nu$ 上的均匀超滤子。若它的一个成员基数较小，将其取逆像便违反 (4)。在 $M$ 中可同时选择这一列映射。由 (3)，得到的内部基数在 $\delta$ 下无界，尽管 (1) 已经排除 $\delta$ 本身的均匀投影。以 $U_0$ 在 $\delta$ 以下可均匀投影到的基数在 $\delta$ 内有界作假设时，(4) 反过来给出第 2 节末尾的充分条件。

## 4　同一批投影到 $V$ 中会发生什么

[小投影定理](SmallProjection.md)只依赖 $\xi$，给出同一个 $\mu<\eta$ 和 $\pi:\gamma\to\mu$。对上节的每个 $p_\alpha$，在 $V$ 中存在 $h:\mu\to\nu$ 使

$$
\{a:p_\alpha(a)=h(\pi(a))\}\in U.
\tag{5}
$$

若 $\nu$ 无限，则 (4) 对 $M$ 中每个有界初段都适用，故 $\operatorname{ran}(h)$ 在 $\nu$ 中共尾。于是 $\operatorname{cf}^V(\nu)\le|\mu|^V$。进一步，

$$
\sup j\,''\nu\le j(p_\alpha)(\xi)< j(\nu).
\tag{6}
$$

因为任何尾段的逆像都是 $M$ 中的 $U_0$ 成员。特别地 $\nu$ 被 $j$ 移动。其在 $V$ 中的共尾度 $\theta$ 也满足 $\sup j\,''\theta<j(\theta)$，否则搬运一条共尾映射就与 (6) 冲突。故

$$
\kappa\le \operatorname{cf}^V(\nu)\le|\mu|^V<\eta.
\tag{7}
$$

当 $\mu$ 有限时，(5) 已直接排除无限的 $\nu$。若 (3) 成立，可以在无界多个 $\alpha$ 上把 (7) 的共尾度取成同一个正则基数，因为 $\delta$ 正则且备选共尾度少于 $\delta$ 个。

由 (6)，没有一个这样的无限 $\nu$ 落在 $j$ 的固定点里。而在 $V$ 中，高于 $\eta$、小于 $\delta$ 的这些 $\nu$ 作为序数全有基数 $\eta$。它们在 $M$ 中可以是不同的基数。这里用的是一个内模型内的最小值，不能把 $V$ 的按次存在的 (5) 当成 $M$ 中的共同代表。

## 5　不要求在内模型中识别的一个更弱输入

仍假设失败。只用 $\vec C,\xi$ 就能给出一列非空集合

$$
\mathcal T_\alpha=\{T:\mu\to\mathcal P(\alpha):
\ \{a:C_a\cap\alpha\in\operatorname{ran}(T)\}\in U\}
\qquad(\alpha<\delta),
\tag{8}
$$

其中 $0<\mu<\eta$ 固定。确实每个 $\alpha<\delta$ 单独能单射进 $\eta$，所以各行限制可编码进 $V_{\eta+1}$，直接使用小投影。若在某个共尾的 $S\subseteq\delta$ 上有一整列 $T_\alpha\in\mathcal T_\alpha$，则把 $S$ 和这列序数资料的图加入 $M$ 的谓词，所有这些表及其命中集都进入 $M$。由 $w_M$ 单调，$\mu$ 给出共同界，违反 (3)。

因此失败会给出一列**在任意共尾子集上都没有选择函数**的非空表集。这个结论在第 6 节会对真正的最小支持问题再作区分。原表在任意共尾集上无法同时选表，单独看仍不足以推出滤子非成员，因为可以先逐行缩小。

## 6　原表与缩小后的表

对任意序数表 $\langle X_a\subseteq\delta:a<\gamma\rangle$，第 1 节及扩大谓词的办法给出下列等价。

1. 有 $A\in U$，使 $A$ 上不同整行的基数小于 $\eta$。
2. 有 $0<\mu<\eta$，使以 $X_a$ 替换 (8) 中的 $C_a$ 后，在某个共尾集上有一整列合格表。
3. 在某个允许加入额外谓词的 $M$ 中，初段最小行数有一个小于 $\delta$ 的共同界。

1 推 2 只需把整行的同一张短枚举逐项截短。2 推 3 同第 5 节。3 推 1 时，先在 $M$ 中得到一个 $A\in U_0$ 使不同整行数小于 $\delta$。回到 $V$ 中，可以把这些不同整行单射进 $\eta$。对所给编号使用[小投影](SmallProjection.md)或 $U$ 的可数完备性，保留一个 $U$ 成员使编号限制到某个 $\eta_n$ 即可。

若原表是单射，1 恰为[共尾拼表第 5 节](CofinalTables.md)的短支撑条件。对闭无界集表的像滤子问题，1–3 应允许先在源端逐行缩小为闭无界子集。这样只要有矩形，就能让同一个 $U$ 成员上的所有行完全相同。

## 7　可以给出一批候选，不必指出其中哪一项有效

第 6 节的条件还等价于下面两种更宽的输入。用任意的 $X_a\subseteq\delta$。对每个 $\alpha$，称一张表 $T$ 有效，若其值域覆盖 $U$ 意义下几乎所有 $X_a\cap\alpha$。

* 在共尾多个 $\alpha$ 上，**给出一列候选集** $\mathcal L_\alpha$，每个含至少一张有效表。对单个 $\alpha$，存在 $b,\nu<\eta$，使 $\mathcal L_\alpha$ 是 $V_b$ 的部分满射像，且每张候选表的定义域包含在 $\nu$ 中。允许候选表有错误输出。这里连 $b,\nu$ 和满射见证都不必成列给出。
* 或者，在共尾多个 $\alpha$ 上，**给出一列以 $V_\eta$ 子集为域的函数** $L_\alpha$，其中每个值都是以 $\eta$ 的某个子集为域的表，且值域内至少有一张有效表。不要求同时指明有效项。这里确实给了函数图。

先看第一种。对每个端点，把所有候选的全部输出并在一起，只保留真正等于某个 $X_a\cap\alpha$ 的值，按最早出现的 $a$ 排列。这个确定的次序不依赖所用满射。在当前 $\alpha$ 处取 $\eta_n>\max(b,\nu)$，每个保留输出都可由一个 $V_b$ 中的输入和一个小于 $\nu$ 的位置给出，所以该枚举的序型小于 $\Theta(V_{\eta_n})<\eta$。从而得到一整列有效的短枚举。在共尾多个端点上长度有同一个小于 $\eta$ 的界，否则对每个 $n$，长度小于 $\eta_n$ 的端点都有界，取这些最小界的上确界即矛盾。用第一个真实输出补齐后可用第 6 节。

再看第二种。对每个 $\alpha$，先只看 $x\in V_{\eta_n}$ 且位置 $i<\eta_n$ 的输出，取被这些输出覆盖的行指标集 $B_{\alpha,n}$。按 $n$ 递增，全并至少覆盖那张有效表所覆盖的行。由 $U$ 可数完备，有一个最小 $n$ 使 $B_{\alpha,n}\in U$。按照上段办法保留真实输出并按首次出现排序，得到长度小于 $\Theta(V_{\eta_n})<\eta$ 的确定枚举。后续完全相同。反向由第 6 节第 2 项，直接给单元素候选集或单输入函数即可。$\square$

因此，若全局失败，对原表乃至任意一张给定的逐行闭无界缩小表，以上两种资料在任何共尾端点集上都不存在。特别是不能直接把[两次命中引理](SmallProjection.md)从长度 $\eta$ 延伸到这里的任意共尾集。第二种情形若只知每个端点单独存在一张以 $V_\eta$ 为域的函数，便无法照原样在所有端点上取最小的 $n$，因为 $B_{\alpha,n}$ 依赖那张函数。
