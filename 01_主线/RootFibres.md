# 根族在不同长度的前缀下如何分歧

第三十三轮　2026-12-28　[摘要](Round33Summary.md) · [有序上界族](WellorderedBounds.md) · [整图编码](FullGraphCodes.md)

## 1　定理

在 $\mathsf{ZF}(j)$ 中沿用 $\kappa,\lambda,J,\mathcal E_\delta$ 的记号。取[后继层构造](WellorderedBounds.md)给出的 $\lambda<\eta<\delta=\eta^+$，两者由 $j$ 固定，$\eta$ 为可数共尾度的极限基数，$\delta$ 正则，$\Theta(V_\eta)=\delta$。记 $\langle\eta_n:n<\omega\rangle$ 为该构造中趋于 $\eta$ 的严格递增序列。

对极限高度 $\nu$ 的嵌入使用应用运算 $u[v]=\bigcup_{\alpha<\nu}u(v\restriction V_\alpha)$。记 $R(w)=\{u\in\mathcal E_\nu:u[u]=w\}$，$r=j\restriction V_\eta$，$X_\eta=\{K\in\mathcal E_\delta:K\restriction V_\eta\in R(r)\}$。

**同时分歧定理。** 有 $P\subseteq R(J)\subseteq X_\eta$ 和同一个 $a\in(\eta,\delta)$，使 $J\in j(P)$，且对每个 $K\in P$，以下三条同时成立。

1. 给定 $\alpha<\eta$ 和 $b<\delta$，有 $L\in P$ 满足 $L\restriction V_\alpha=K\restriction V_\alpha$ 且 $L(a)>b$。
2. 一旦 $L\restriction V_\eta=K\restriction V_\eta$，就有 $L\restriction\delta=K\restriction\delta$，这里甚至允许 $L\in\mathcal E_\delta$。
3. 对每个 $\beta<\delta$，仍有 $L\in P$ 满足 $L\ne K$ 且 $L\restriction V_\beta=K\restriction V_\beta$。特别地，即使 $\eta\leq\beta<\delta$，整张图也不唯一。

第 1 条列出的 $L$ 可依赖 $K,\alpha,b$。第 2 条表明不能把第 1 条的范围改成 $\alpha\leq\eta$。第 3 条的分歧在 $\beta\geq\eta$ 时一定发生在非序数对象上。

## 2　为何从整层的根出发

因为 $j\,''\delta$ 在 $\delta$ 共尾，$J[J]=j(J)$。逐段看，$J(J\restriction V_\alpha)=j(J)\restriction V_{j(\alpha)}$。所以

$$
J\in R(j(J))=j(R(J)).
$$

由 $\eta$ 是 $V_\delta$ 中的最大基数，所有 $K\in\mathcal E_\delta$ 都固定 $\eta$。对 $K\in R(J)$，$t=K\restriction V_\eta$ 是 $V_\eta$ 的初等自嵌入，并且

$$
t[t]=\bigcup_{\alpha<\eta}K(K\restriction V_\alpha)
     =J\restriction V_\eta=r.
$$

最后一个等式使用 $K(K\restriction V_\alpha)=K[K]\restriction V_{K(\alpha)}$，各段相容且 $\sup K\,''\eta=\eta$。$r$ 非平凡，故 $t$ 也非平凡。因此可以从比 $X_\eta$ 更受限制的 $R(J)$ 开始。第 1 节的第 2 条已经由[有序上界族第 6 节](WellorderedBounds.md)的良序编码证明。

## 3　两种删除可在任意长的递归中合用

设 $X\subseteq\mathcal E_\delta$ 满足 $J\in j(X)$。用 $P_0=X$ 开始，极限阶段取此前各项的交。对 $K\in P_i$ 写

$$
P_i(K,\alpha)=\{L\in P_i:L\restriction V_\alpha=K\restriction V_\alpha\}.
$$

从 $P_i$ 同时删除以下所有元素，得到 $P_{i+1}$。

* 存在某个 $\alpha<\eta$ 使 $P_i(K,\alpha)$ 逐坐标有界的 $K$。
* 存在某个 $\beta<\delta$ 使 $P_i(K,\beta)=\{K\}$ 的 $K$。

这是一条纯集合递归。在 $\mathcal P(X)$ 的 Hartogs 数以前必有某个 $\zeta$ 使 $P_{\zeta+1}=P_\zeta$，否则得到了从该 Hartogs 数到 $\mathcal P(X)$ 的单射。记 $P=P_\zeta$。

**像成员保留。** 第一类删除可按 $i<\zeta$ 和 $(\alpha,K\restriction V_\alpha)\in V_\eta$ 列表，格子放入对应的整个有界组，其余格子填空。确实，$K(\alpha)<\eta$，而 $\eta$ 对有限配对所需的秩增加封闭。由[有序上界族定理 4](WellorderedBounds.md)，这类删除的总并 $U$ 满足 $J\notin j(U)$。第二类删除由[整图编码第 4 节](FullGraphCodes.md)得到总并 $W$ 满足 $J\notin j(W)$。由

$$
P=X\setminus(U\cup W)
$$

即得 $J\in j(P)$。这里没有把 $j$ 和长交集交换，也没有假定导出超滤子具备任意完备性。

在稳定阶段，每个非空短前缀组都在某一坐标无界，每个非空真前缀组都含至少两个成员。事实上这是包含在 $X$ 内满足这两个性质的最大子族。若 $Q\subseteq X$ 自身满足两条，则由归纳 $Q\subseteq P_i$ 对所有阶段成立，因为扩大每个组不会使它变为有界组或单点组。

## 4　所有短前缀共用一个逃逸坐标

在 $X=R(J)$ 上运行上节的递归。对每个实际出现的 $q=(\alpha,t)$，$\alpha<\eta$，记 $P_q$ 为相应的非空组，令

$$
a_q=\min\{\xi<\delta:\sup_{L\in P_q}L(\xi)=\delta\}.
$$

它存在且严格大于 $\eta$，因为所有 $L$ 都固定 $\eta$。所有 $q$ 都在 $V_\eta$ 中，故 $\Theta(V_\eta)=\delta$ 和正则性给出 $a=\sup_q a_q<\delta$。嵌入的序数作用单调，所以每个 $P_q$ 在 $a$ 处无界。这证明第 1 条，第 3 条由第二类删除直接得到。$\square$

还有两个量词上的后果。

* 对每个 $b<\delta$，集合 $\{L\in P:L(a)>b\}$ 交每个非空短前缀组。这种相交性不能代替像成员检验，下面给出精确判据。
* 固定 $K\in P$ 及 $\eta\leq\beta<\delta$，从 $P(K,\beta)\setminus\{K\}$ 到 $\delta$，把 $L$ 送到它与 $K$ 首次在 $V_\xi$ 上不同的 $\xi$。由第 3 条，该映射有无界值域。故每个这样的组都能部分满射到 $\delta$，尽管组内所有序数值都相同。

**相交性与像成员的准确区别。** 记 $P_b=\{L\in P:L(a)>b\}$。因为 $J\in j(P)$，

$$
J\in j(P_b)\quad\Longleftrightarrow\quad
j(j(a))>j(b)\quad\Longleftrightarrow\quad j(a)>b.
$$

所以必然丢失像成员的区间是 $b\geq j(a)$。若 $a$ 本身固定，边界才可写作 $b\geq a$。

## 5　旧固定坐标递归的精确终点

这一节只需 $j(\delta)=\delta$ 和 $J\in j(X)$。对 $C\subseteq\delta$ 令 $X_C=\{K\in X:\forall\alpha\in C\ K(\alpha)=\alpha\}$。则

$$
J\in j(X_C)
\quad\Longleftrightarrow\quad j(C)\subseteq\operatorname{Fix}(j)
\quad\Longleftrightarrow\quad
C\subseteq\operatorname{Fix}(j)\ \land\ \operatorname{otp}(C)<\kappa. \tag{1}
$$

第一步是展开定义。若 $j(C)$ 逐点固定，则对 $\alpha\in C$ 有 $j(j(\alpha))=j(\alpha)$，故 $\alpha$ 固定。又对 $\beta\in j(C)$，$j(\beta)=\beta\in j(C)$ 反射出 $\beta\in C$。于是 $C=j(C)$。设 $e:\theta\to C$ 是递增枚举，则 $j(e)=e$ 且 $j(\theta)=\theta$。$\theta=\kappa$ 不可能，若 $\theta>\kappa$，则 $e(j(\kappa))=j(e(\kappa))=e(\kappa)$，也不可能。反之，长度小于 $\kappa$ 时逐项固定已足够。$\square$

[第二十九轮的递归](../work/30_successor_coded_escape.md)每次加入的最小逃逸坐标严格高于所有已加入的坐标，因为固定 $\alpha$ 同时约束了每个 $\xi\leq\alpha$。故 $C_\kappa$ 的序型恰为 $\kappa$。若 $e:\kappa\to C_\kappa$ 是递增枚举，$j(e)(\kappa)$ 高于每个旧成员，又在 $j(C_\kappa)$ 中。它不可能固定，否则由反射返回 $C_\kappa$。这给出明确的新见证。递归在这一步必然失去目标，连非共尾的长固定点集也一样。

## 6　剩余问题

[前缀树检验](../work/34_root_prefix_tree.md)把第 1 条改写为一个在 $V_\eta$ 上的非良基关系。这里不能直接从非良基推出有可数分支。第 3 条也不能当作选择每一级后继的统一规则。整篇依赖的超积与分割结果见两篇链接中的原始文献。以上结论都在给定 $j$ 的条件下推出。
