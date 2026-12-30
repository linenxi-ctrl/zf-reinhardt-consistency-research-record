# 沿同一个小投影分解种子超滤子

第四十三轮　2026-12-28　[任意底集拼合](SmallDomainReflection.md) · [整表投影](GlobalProjection.md) · [支撑下界](SupportThreshold.md) · [本轮总结](Round43Summary.md)

## 1　结论

工作于 $\mathsf{ZF}(j)$，沿用[指定层和原小投影](SmallProjection.md)。$\eta=\sup_n\eta_n$，$\delta=\eta^+$ 正则，$j(\delta)=\delta$。给定任意非零序数 $\gamma$、$\xi<j(\gamma)$，令
$$
U=\{A\subseteq\gamma:\xi\in j(A)\},\qquad
\pi:\gamma\to\mu=\eta_n,\qquad W=\pi_*U.
$$
$\pi$ 取原小投影证明中的一张固定表。$U,W$ 至少 $\kappa=\operatorname{crit}(j)$ 完备。$\mu^\mu/W$ 的良序性来自在 $u=j(\pi)(\xi)$ 处求值。

**分解定理。** 存在一列 $\gamma$ 上的超滤子 $\langle D_i:i<\mu\rangle$，它们均为 $\delta^+$ 完备，且
$$
\{i<\mu:\pi^{-1}\{i\}\in D_i\}\in W,\qquad
A\in U\iff\{i<\mu:A\in D_i\}\in W
\quad(A\subseteq\gamma).
\tag{1}
$$
任两列满足 (1) 的 $\delta^+$ 完备超滤子在 $W$ 几乎处处相同。这里 $\delta^+$ 完备指对任意长度严格小于 $\delta^+$ 的已给序数列取交封闭，不假设 $\delta^+$ 正则。主超滤子也允许出现。

这一步与 [Goldberg 引理 8.1 的因子超滤子问题](https://arxiv.org/pdf/2201.11557#page=12)相关。这里只引用[小投影](SmallProjection.md)和本项目已有输入，下面给出指定层的独立推导。没有假定 $\eta$ 为 rank reflecting，也不作首创性判断。

## 2　一次处理一小批任意子集

令 $Z=\mathcal P(\gamma)$。对每个 $Y\in\mathcal I_\eta(Z)$，即 $Y$ 能单射进某个 $V_b$（$b<\eta$），把 $a$ 送到
$$
p_Y(a)=\{A\in Y:a\in A\}.
$$
这些值可以单射进 $V_{b+1}$，由原小投影，以下集合非空，
$$
x_Y=\{Q:\mu\to\mathcal P(Y):\{a:p_Y(a)=Q(\pi(a))\}\in U\}.
$$
与[整表投影第 2 节](GlobalProjection.md)一样，$x_Y$ 是一个完整的模 $W$ 等价类，而且对限制相容。由[任意底集拼合定理](SmallDomainReflection.md)得到一张表 $i\mapsto D_i\subseteq\mathcal P(\gamma)$，使对每个这样的 $Y$ 都有
$$
G_Y=\{a<\gamma:\forall A\in Y\ (a\in A\iff A\in D_{\pi(a)})\}\in U.
\tag{2}
$$
在这一步尚未断定各 $D_i$ 是超滤子。对单点 $Y=\{A\}$，(2) 给出 (1) 的第二式。用 $\pi$ 的所有纤维组成 $Y$，(2) 给出第一式。更一般地，$\pi\,''G_Y\in W$，因此
$$
\{i:\exists a\in\pi^{-1}\{i\}\ \forall A\in Y\
(a\in A\iff A\in D_i)\}\in W .
\tag{3}
$$
(3) 的大集可以依赖 $Y$。必须控制随 $i$ 改变的坏测试才能进入下一步。

## 3　同时排除所有短失败

称 $i$ 有短失败，若有序数 $r<\eta$ 和一列 $\langle A_t:t<r\rangle$ 的 $\gamma$ 子集，使纤维 $\pi^{-1}\{i\}$ 内没有一个点对全部 $t$ 给出与 $D_i$ 相同的成员判断。

若有短失败的 $i$ 构成 $W$ 成员，由 $\operatorname{cf}(\eta)=\omega$ 和 $W$ 可数完备，有固定 $k$ 使允许长度 $\le\eta_k$ 已覆盖某个 $I\in W$。短列在空位补 $\varnothing$，错误仍保留。对每个 $i\in I$，以所有长度 $\eta_k$ 的失败列组成非空见证集。取 $m$ 使 $\eta_m>\max(\mu,\eta_k)$。对这至多 $\mu$ 项用 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11) 取按 $V_{\eta_m}$ 的子集编号的表，命中每个见证集。只保留合格输出。

令 $Y$ 为表中所有输出列出现的全部 $\gamma$ 子集。输入和列位置组成的对属于 $V_{\eta_m}$，故 $Y$ 是其部分满射像。将每个输出送到其全部原像，得 $Y\hookrightarrow V_{\eta_m+1}$，所以 (3) 适用。在 (3) 的大集与 $I$ 的交上任取 $i$，那么 $Y$ 包含至少一列对它的失败测试，而 (3) 给出同时通过该列的点，矛盾。

因此 $W$ 几乎所有 $i$ 都没有短失败。对这样的 $i$，每组有限判断都与纤维上某个点一致。分别检验空集、全集、补集、包含以及两项交，就得到集中在纤维上的超滤子。对任一长度 $r<\eta$ 的成员列，若其交不在 $D_i$，把交本身加入测试，长度 $r+1<\eta$，没有点可以通过，矛盾。故 $D_i$ 为 $\eta$ 完备。先把 $\eta$ 长列的各 $\eta_k$ 初段取交，再对这些交取可数交，得 $\delta$ 完备。其余长度 $<\delta$ 的列可重排到 $\eta$。

## 4　再多取 $\delta$ 项的交

若一个 $\delta$ 完备超滤子 $D_i$ 对某个 $\delta$ 长成员列的交不封闭，就有 $f:\gamma\to\delta$ 满足
$$
\forall t<\delta\quad \{a:f(a)>t\}\in D_i .
\tag{4}
$$
在交的补集上取第一个遗漏的下标，在交内填零即可。每个给定的初段长度 $t+1<\delta$，所以 (4) 成立。

反设有 $W$ 大集 $I$ 的 $i$ 满足 (4) 的存在性。再用一次命中引理，取按 $V_{\eta_m}$ 子集编号的表，$\eta_m>\mu$，为每个 $i\in I$ 命中至少一个这样的函数，删去其余类型的输出。令 $p(a)$ 为全部保留函数在 $a$ 处取值的上确界。因 $\Theta(V_{\eta_m})<\eta$ 且 $\delta$ 正则，$p(a)<\delta$。对每个 $t<\delta$，集合 $\{a:p(a)>t\}$ 属于所有 $i\in I$ 的 $D_i$，由 (1) 属于 $U$。然而 $j(p)(\xi)<\delta=\sup j\,''\delta$，矛盾。

于是对 $W$ 几乎所有 $i$，$D_i$ 还对 $\delta$ 项的交封闭。长度 $<\delta^+$ 的列可用单射重排到 $\delta$。把所有例外项统一改为 $\gamma$ 上集中于 $0$ 的主超滤子，不改变 (1) 或 (2)。此处仅以 $W$ 衡量集中于纤维的要求，因为 $\pi$ 可以有空纤维。

## 5　为何分解唯一

设两列 $D_i,D_i'$ 都满足 (1) 且有上述完备性。若在一个 $I\in W$ 上不同，先把 $I$ 缩小到两方都集中于相应纤维的位置。对每个 $i\in I$，$D_i\setminus D_i'$ 非空。用命中引理取得一张按 $V_{\eta_m}$ 子集编号的表，$\eta_m>\mu$，其值域 $\mathcal A$ 命中每个差集，只保留 $\gamma$ 的子集。

对每个 $i\in I$，$\mathcal B_i=\mathcal A\cap(D_i\setminus D_i')$ 非空。令 $B_i=\bigcap\mathcal B_i$。为了证明 $B_i\in D_i$，把每个 $a<\gamma$ 送到该命中表中输出属于 $\mathcal B_i$ 且遗漏 $a$ 的位置集合。它们都在 $V_{\eta_m+1}$，按首次出现排序得到少于 $\eta$ 种模式。每个非空模式的整块都避开一个 $D_i$ 成员，故其补集在 $D_i$ 中。取这些补集的交就得 $B_i\in D_i$。另一方面 $B_i$ 包含于一个不在 $D_i'$ 中的集合，故 $B_i\notin D_i'$。

令 $B=\{a:\pi(a)\in I,\ a\in B_{\pi(a)}\}$。由纤维集中，$B$ 在 $I$ 上属于每个 $D_i$，但不属于任何对应的 $D_i'$，与两方 (1) 给出的 $U$ 判断相反。$\square$

## 6　重新读出整表结论

对任意 $X:\gamma\to\mathcal P(\delta)$ 令 $T(i)=\{z<\delta:\{a:z\in X(a)\}\in D_i\}$。由每个 $D_i$ 能对 $\delta$ 项取交，
$$
\{a:X(a)=T(i)\}\in D_i.
$$
结合 (1) 的纤维集中就得到 $X=_U T\circ\pi$。这里不再使用最小分歧函数。第 2 节用的是第三十五轮的原小投影及任意底集拼合，没有以整表定理作为分解的前提。第四十二轮和本轮共享同一个比较秩固定步骤。
