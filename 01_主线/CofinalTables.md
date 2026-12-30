# 共尾多个初段的表能否拼成一张表

> **第三十七轮更新。** [长交定理](LongIntersections.md)已排除第 4 节所设的可数交遗漏。第 1–5 节关于全局表、滤子成员和支撑的等价检验仍可独立使用。

第三十六轮　2026-12-28　[全记录定理](AllRecords.md) · [逐段表示](LocalClubCodes.md) · [本轮总结](Round36Summary.md)

> **第四十二轮更新。** 对任意序数表的像，[全局投影第 5 节](GlobalProjection.md)已给出第 5 节的短支撑。若去掉底集能单射到 $\mathcal P(\delta)$ 的条件，见[短支撑二分](SupportThreshold.md)。

## 1　单独存在和已有整列的区别

沿用[小投影第 1 节](SmallProjection.md)的层 $\eta<\delta=\eta^+$ 及其外部输入。第 1–2 节只需 $\eta$ 是极限基数，$j(\eta)=\eta$，$j(\delta)=\delta$，$\delta$ 正则，$\Theta(V_\eta)=\delta$，有包含所有尾段的 $\delta$ 完备超滤子 $W$，且无单射 $\delta\to V_{\eta+1}$。在本项目选定的层上，后两项已由 [Goldberg 定理 3.13 的证明](https://arxiv.org/pdf/2106.05916#page=16)和所选层的性质推出。本文不用 $W$ 正规。

取非空 $Z\subseteq V_\eta$，以及任意集合 $\mathcal X\subseteq\mathcal P(\delta)$。可以取 $Z=V_\eta$、$Z=\eta$ 或任何非零 $\mu<\eta$。固定 $j(Z)\subseteq V_\eta$ 的事实只用 $j(\eta)=\eta$，没有假定 $j(Z)=Z$。

**定理 1。** 以下两项等价。

1. 有 $B:Z\to\mathcal P(\delta)$，使 $\mathcal X\subseteq\operatorname{ran}(j(B))$。
2. 有共尾的 $A\subseteq\delta$ 和一条**已经给出的**序列 $\langle B_\alpha:\alpha\in A\rangle$，$B_\alpha:Z\to\mathcal P(\alpha)$，满足
$$
\forall\alpha\in A\ \forall X\in\mathcal X\ \exists y\in j(Z)
\qquad j(B_\alpha)(y)=X\cap j(\alpha).
\tag{1}
$$

不要求各表相容，不要求在目标处同时选择 $y$，也没有对 $\mathcal X$ 的大小或可良序性作假设。若对某个 $X$ 规定一个固定的 $y$，要求所有 (1) 在该处成立，则拼出的 $B$ 也在该处给出 $X$。

## 2　证明

由 1 到 2，逐项截短即可。反向需要把**源表**拼合。

用 $A$ 的递增枚举 $a:\delta\to A$ 把 $W$ 推到 $A$ 上，记所得超滤子为 $W_A$。它对长度小于 $\delta$ 的序数交封闭，且包含 $A$ 的全部尾段。没有假定 $A\in W$。

固定 $\beta<\delta$，考察 $\alpha\in A$、$\alpha>\beta$ 时的整张表

$$
B_\alpha\!\upharpoonright_\beta
=\langle B_\alpha(z)\cap\beta:z\in Z\rangle.
$$

只为这个 $\beta$ 取一张单射 $\beta\to\eta$。用它把该表表示为 $Z\times\eta$ 的子集，即 $V_\eta$ 的子集。不同的表有不同的表示。这些表可以按首次出现的位置良序。由于 $\delta$ 不能单射进 $V_{\eta+1}$，它们的序型小于 $\delta$。所以有唯一一张 $T_\beta:Z\to\mathcal P(\beta)$ 满足

$$
A_\beta=\{\alpha\in A:\alpha>\beta,\
B_\alpha\!\upharpoonright_\beta=T_\beta\}\in W_A .
\tag{2}
$$

若所有纤维都不是成员，对它们的补集取交便与尾段属于 $W_A$ 冲突。$T_\beta$ 的定义与编码无关。可用唯一性取得全部 $T_\beta$，无需选择全部单射。

若 $\beta<\gamma<\delta$，在 $A_\beta\cap A_\gamma$ 里取一个 $\alpha$，即得 $T_\gamma\!\upharpoonright_\beta=T_\beta$。定义 $B(z)=\bigcup_{\beta<\delta}T_\beta(z)$。相容性给出 $B\!\upharpoonright_\beta=T_\beta$。对任意 $X\in\mathcal X$ 和 $\beta<\delta$，用 (2) 中一个 $\alpha$ 及 (1) 的一个输入，取像后的限制等式给出

$$
\exists y\in j(Z)\qquad
j(B)(y)\cap j(\beta)=X\cap j(\beta).
\tag{3}
$$

**最后一次合并不需要选择输入。** 若没有任何 $y$ 满足 $j(B)(y)=X$，对每个 $y$ 取该输出与 $X$ 的最小分歧位置。所得函数从 $j(Z)\subseteq V_\eta$ 到 $\delta$，必有界。取 $j(\beta)$ 严格超过这个界，违反 (3)。若原先固定了输入，则 (3) 在该输入处对每个 $\beta$ 都成立，结论直接得到。$\square$

这里没有把所有 $A_\beta$ 作 $\delta$ 项的交。两两相交用于拼表，最终输入由分歧位置有界得到。

## 3　允许每个初段有许多候选表

在 (1) 中可以把每个 $B_\alpha$ 换成一张已给出的候选表清单，按 $V_\eta$ 的子集编号。只需对每个 $\alpha,X$ 至少有一张表和一个输入可行。将两个输入配对，合法配对属于 $V_\eta$，无效位置补空集，故定理 1 对 $Z=V_\eta$ 适用。这里清单的**编号作为资料给定**，没有把各清单分别可编号变成同时编号。

反过来，若 $\rho<\delta$ 且 $\langle X_i:i<\rho\rangle$ 是一列集合，每项单独有全局表示 $X_i=j(B_i)(y_i)$，$B_i:V_\eta\to\mathcal P(\delta)$、$y_i\in V_\eta$，则它们可以共用同一张全局表。对每个 $i$ 取所有合格源表组成的非空集合。用一张单射 $\rho\to\eta$ 重新编号，空位放平凡的非空集，再用[小投影第 2 节](SmallProjection.md)的两次命中论证得到按 $V_\eta$ 的子集编号的表族，命中每个集合。若命中表 $B_i$ 的索引为 $v$，目标端可用 $(j(v),y_i)$ 求值。将配对补成一张整表即可。空列可直接使用常空集表。

尤其是一列像成员 $X_i$ 总能在**单个** $\alpha$ 处用一张共同表表示全部 $X_i\cap j(\alpha)$。各项的单段表示来自[逐段表示第 1 节](LocalClubCodes.md)，再用上段的命中证明，输出类型改为 $\mathcal P(\alpha)$ 即可。若要在共尾多个 $\alpha$ 处同时给出这样的表，定理 1 说明已经足以得到整列的全局表示。

## 4　对闭无界集的应用

设 $\mathcal D$ 是 $\delta$ 上任意一族闭无界集。若它满足定理 1 的条件 2，则存在**一个**闭无界集 $E\subseteq\delta$，使

$$
j(E)\subseteq\bigcap\mathcal D.
\tag{4}
$$

在拼出的 $B$ 中，将不是闭无界集的输出替换为 $\delta$，得 $B'$。每个目标闭无界集仍然出现在 $j(B')$ 中。取 $E=\bigcap_{z\in Z}B'(z)$。$\Theta(V_\eta)=\delta$ 与正则性保证 $E$ 闭无界，见[取交证明](ImageClubFilter.md)。再取像即得 (4)。因此每份[全高度变化记录](AllRecords.md)都能在这个交的任意尾段由同一个可数共尾度点实现。

**等价检验。** 对任意 $D\subseteq\delta$，以下两项等价。

* $D\in\mathcal F_j$，即 $D$ 包含某个 $j(E)$ 的尾段，$E$ 闭无界。
* 有闭无界集 $C\subseteq D$，使 $\mathcal X=\{C\}$ 满足定理 1 的条件 2，允许 $Z=V_\eta$。

第一项蕴涵第二项时截短源端的 $E$，使整个像落在 $D$ 内，取该像为 $C$。反向直接用 (4)。这不要求 $D$ 自己有一份全局表示。

**对可数交的必要条件。** 若一列像闭无界集的交在某个尾段漏掉一份实际记录，则其中至少有一项无法在任何共尾高度集上给出这样的源表序列。实际上必有无穷多个不同的成员不在 $\mathcal F_j$。若只有有限多个例外，其余成员的交由[像滤子封闭性](ImageClubFilter.md)包含某个 $j(E)$ 的尾段，将 $j(E)$ 与例外成员作有限交后用[全记录定理](AllRecords.md)即可反驳遗漏。对于每个不在滤子中的成员，即便允许先缩小成任意闭无界子集，再在每个高度给出整张候选清单，仍不能满足第 3 节的同时编号条件。

## 5　等价检验还能解释新索引的来源

给定单射 $\vec X:\gamma\to\mathcal P(\delta)$ 和 $\xi<j(\gamma)$，写 $X=j(\vec X)(\xi)$。令 $Z=V_\eta$。对 $\mathcal X=\{X\}$，定理 1 的条件等价于

$$
\exists I\subseteq\gamma\qquad |I|<\eta,\qquad \xi\in j(I).
\tag{5}
$$

若有全局表 $B$，令 $f:V_\eta\to\gamma$ 在 $B(v)$ 属于原表值域时给出唯一原索引，否则填零。于是 $\xi=j(f)(y)$，其中 $y\in V_\eta$。取固定的 $\eta_n$ 足够大使 $y\in V_{\eta_n}$。令 $I=f\,''V_{\eta_n}$，因 $\Theta(V_{\eta_n})<\eta$ 而有 $|I|<\eta$，且 $\xi\in j(I)$。反向给 $I$ 取一次小于 $\eta$ 长的枚举，与原表复合后补成定义在 $V_\eta$ 上的表即可。这里没有限制 $\gamma$ 的长度。

若 $X$ 是闭无界集，(5) 推出 $X\in\mathcal F_j$，但反向尚不能由第 4 节推出，因为第 4 节允许缩小集合。将任意表按首次出现的索引去重后可应用本节。[像滤子定理](ImageClubFilter.md)已经把不在滤子中的像成员限制到长度至少为 $\Lambda$ 的表。

对 (5) 本身也有同样的长度下界。若 $\gamma\le\delta$，取 $\alpha<\delta$ 使 $\xi<j(\alpha)$，则 $\xi\in j(\alpha\cap\gamma)$。取一张从 $\eta$ 到 $\alpha\cap\gamma$ 的满射 $g$，有 $\xi=j(g)(v)$，$v<\eta$。取固定 $\eta_n>v$ 后令 $I=g\,''\eta_n$。若 (5) 首次在 $\gamma>\delta$ 失败，借助双射缩短表可知 $\gamma$ 为初始序数，而 $\sup j\,''\gamma=j(\gamma)$ 时又可直接截短。因此 $\gamma$ 至少为 $\delta$ 之上首个被移动的初始序数 $\Lambda$。对于一个不在滤子中的成员，(5) 必定失败，哪怕它的每个初段都能用同一个低序数和随高度变化的表读出。

第 1–2 节不依赖合并见证用的小命中集。第 3–4 节应用到的短列合并、像滤子和全记录结果沿用各自文中所列假设。第 5 节另用固定且共尾的 $\eta_n$ 以及 $\Theta(V_{\eta_n})<\eta$。这些均来自本项目的[指定层](WellorderedBounds.md)。

**第三十八轮后续。** [最小行数第 5–7 节](InternalWidths.md)把同一索引的整表短支撑改写成共尾多个初段上的候选集检验。可以给一批候选，无须指出哪一张有效。对单项像滤子成员问题仍应允许逐行闭无界缩小。
