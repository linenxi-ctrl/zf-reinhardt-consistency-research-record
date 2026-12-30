# 同一个新索引上的小投影

第三十五轮　2026-12-28　[原来的长度界](ImageClubFilter.md) · [上界交换](EventualClosure.md) · [本轮总结](Round35Summary.md)

> **后续。** [第四十二轮](GlobalProjection.md)已把同一个投影扩展到取值于 $\mathcal P(\delta)$ 的函数。[第四十三轮](SeedDisintegration.md)给出沿这个投影的因子超滤子及[恒等函数的支撑边界](SupportThreshold.md)。

## 1　使用的层和外部输入

工作于 $\mathsf{ZF}(j)$。用[第三十三轮第 5 节实际构造的层](WellorderedBounds.md)。$\kappa=\operatorname{crit}(j)$，$\lambda=\sup_n j^n(\kappa)$，$\eta=\sup_n\eta_n>\lambda$ 是极限基数，$\eta_n$ 为严格递增且逐项由 $j$ 固定的 almost supercompact 基数，$\Theta(V_{\eta_n})<\eta_{n+1}$。$\delta=\eta^+$ 正则，$\Theta(V_\eta)=\delta$，$j(\eta)=\eta$，$j(\delta)=\delta$，$J=j\restriction V_\delta$。$\Theta(X)$ 是没有从 $X$ 的子集到它的满射的最小序数。

以下用到两项不同的小性。

1. 从 $V_\eta$ 的子集到 $\delta$ 的函数有界。这来自 $\Theta(V_\eta)=\delta$ 和正则性。
2. **没有从 $\delta$ 到 $V_{\eta+1}$ 的单射。** 下文给出所用依据。仅第一项不足以替代这一步。

按 [Goldberg 对 almost supercompact 的定义](https://arxiv.org/pdf/2106.05916#page=6)，$\eta$ 本身也 almost supercompact。给定 $\gamma<\eta$ 和 $\nu>\eta$，在 $\gamma<\eta_n$ 时用 $\eta_n$ 的见证，源高度小于 $\eta_n<\eta$ 即可。存在不超过 $\lambda$ 的 rank Berkeley 基数，参见 [Goldberg 命题 2.1](https://arxiv.org/pdf/2106.05916#page=5)。在项目的类符号约定下也可直接用[尾固定论证](../work/01_Qi_audit.md)，在足够高的固定高度取值迭代，给定更低高度最终被固定，而临界点在 $\lambda$ 中共尾。

**第三十七轮补证。** [指定后继上的超滤子](SuccessorMeasure.md)回应了[独立核查 B5](../work/ds_B5_small_projection.md)提出的固定性问题。在 $V_{\delta+\omega}$ 中，$\delta$ 和 $\eta$ 分别是最大、次大的无限基数，故由最小 rank Berkeley 基数给出的这一高度上的自嵌入固定二者。所需临界点界与固定性可同时满足。补证直接核对 Goldberg 定理 3.12 的参数，无须另加 (H)。

**文献使用范围。** [Goldberg 定理 3.13 的证明，第 16 页](https://arxiv.org/pdf/2106.05916#page=16)从一个不低于最小 rank Berkeley 基数的 almost supercompact 基数出发，在其后继上将 $\omega$ 闭无界滤子扩张为相应完备的超滤子。这里用该证明对给定基数的推导，单凭定理标题所述的闭无界类不能指定本项目的 $\eta$。代入 $\eta$，得到 $\delta$ 上的 $\eta$ 完备超滤子 $W$，包含全部尾段。先对每个 $\eta_n$ 长的初段取交，再对这些交取可数交，得 $W$ 对 $\eta$ 项的交也封闭。重新编号可处理任意小于 $\delta$ 的序数长度。所有尾段都属于 $W$，故每个 $W$ 成员都无界。由正则性，每个成员的基数都是 $\delta$。

若有单射 $d:\delta\to\mathcal P(V_\eta)$，对每个 $n$ 将各 $d(i)$ 限制到 $V_{\eta_n}$。该列可能的限制都在 $V_\eta$ 中，按首次出现的位置良序后序型小于 $\delta$。由完备性有唯一一种限制在 $W$ 意义下几乎处处成立。对 $n$ 取交得到同一个 $W$ 成员，$d$ 在其上为常值，矛盾。于是每个可良序的 $V_{\eta+1}$ 子集都能单射到 $\eta$。此处只需一次处理一个子集。

## 2　长度为 $\eta$ 的命中问题

给定 $\langle A_i:i<\eta\rangle$，各项是非空集合。有一份以 $V_\eta$ 的子集作定义域的表，值域命中每个 $A_i$。以下拼合额外处理了 $\eta$ 奇异、不能任取一列见证的问题。

对 $n<\omega$，令 $T_n$ 为所有定义域包含于 $V_{\eta_{n+1}}$、值域包含于 $\bigcup_i A_i$、命中每个 $i<\eta_n$ 所对应集合的表。由 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11)，用 $\eta_{n+1}$ 处理长度 $\eta_n$ 可知 $T_n\ne\varnothing$。这里 $\operatorname{scott}^*(T)\leq\xi$ 的用法是 $T$ 为 $V_\xi$ 的部分满射像。[定义见第 5 页](https://arxiv.org/pdf/2106.05916#page=5)

再用同一推论，以 $\eta_0$ 处理 $\langle T_n:n<\omega\rangle$。得到一张定义域包含于 $V_{\eta_0}$、值域命中每个 $T_n$ 的表，删去不在 $\bigcup_nT_n$ 中的输出。若 $v$ 指向一张表 $t$，就用 $(v,x)$ 输出 $t(x)$。这样的有序对均属于 $V_\eta$。两次命中足够，不需要一条同时选择各 $t_n$ 的序列。$\square$

## 3　投影定理

固定任意非零序数 $\gamma$ 和任意 $\xi<j(\gamma)$。令

$$
U=\{A\subseteq\gamma:\xi\in j(A)\}.
$$

因 $j$ 固定 $\omega$ 并逐点固定其中各数，给定 $U$ 中的可数列，取像后 $\xi$ 属于每一项，故 $U$ 是可数完备的超滤子。写 $f=_U g$ 表示相等点集属于 $U$。比较两张给定函数时，$f=_U g$ 当且仅当 $j(f)(\xi)=j(g)(\xi)$。没有使用无选择超积的一般初等性。

**定理。** 有 $0<\mu<\eta$ 和 $\pi:\gamma\to\mu$，使得对每个 $f:\gamma\to\eta$ 都存在 $a:\mu\to\eta$ 满足

$$
 f=_U a\circ\pi. \tag{1}
$$

同一个 $\pi$ 还能处理以下三类函数。

* $f:\gamma\to\delta$。
* $f$ 的值域可以单射进 $V_{\eta+1}$。
* 在某个 $U$ 成员上，$f$ 的值域可以单射进 $V_{\eta+1}$。

第 2、3 项利用了定义域为序数，实际值域可按首次出现的索引良序。这里的 $a$ 可以取值于原来 $f$ 的值域。

**证明。** 对 $b<\eta$，若存在 $f:\gamma\to\eta$ 使 $j(f)(\xi)=b$，令 $A_b$ 包含所有此类 $f$。否则令 $A_b$ 只含常零函数。这些集合只用到 $j$ 在给定函数集上的限制，可以用集合参数统一形成。下文的初等性仅用于纯集合公式，不把含有类符号 $j$ 的定义直接搬运。第 2 节给出一张表 $\langle f_x:x\in L\rangle$，$L\subseteq V_\eta$，命中所有 $A_b$，删除多余的输出。定义

$$
q(i)=\{\langle x,f_x(i)\rangle:x\in L\}\in V_{\eta+1}.
$$

$q$ 的值域可良序，由第 1 节可取一个单射 $e:\operatorname{ran}(q)\to\eta$。$U$ 的可数完备性和 $\sup_n\eta_n=\eta$ 给出某个 $\mu=\eta_n$，使 $B=\{i:e(q(i))<\mu\}\in U$。在 $B$ 上令 $\pi(i)=e(q(i))$，在其余位置填零。

对给定 $f:\gamma\to\eta$，有 $b=j(f)(\xi)<j(\eta)=\eta$。由命中可取 $x$ 使 $f_x=_U f$。解码 $\pi(i)$ 后在 $x$ 处求值，在 $B$ 上得到 $f_x(i)$，因此得 (1)。所有不适用的输入补为 $f$ 值域中某个给定值即可。

若 $f:\gamma\to\delta$，取 $b<\delta$ 使 $j(f)(\xi)<j(b)$，则 $\{i:f(i)<b\}\in U$。用一张单射 $b\to\eta$ 编码即可。其余两类用第 1 节把实际值域编码到 $\eta$，在例外处填一个固定值，然后解码。$\square$

这一构造借鉴 [Goldberg 引理 8.1(1) 的证明，第 12 页](https://arxiv.org/pdf/2201.11557#page=12)。原文处理 rank reflecting 基数。本篇对指定的 $\eta$ 直接给出所需证明，没有假设 $\eta$ 为 rank reflecting，也没有使用该引理第二部分的因子超滤子。

## 4　低参数只需一个序数

记 $u=j(\pi)(\xi)<j(\mu)<\eta$。每个满足上面条件的 $f$ 都有

$$
j(f)(\xi)=j(a)(u). \tag{2}
$$

重要的是 **$u$ 与 $f$ 无关**。等式允许每次给定 $f$ 后单独取 $a$。没有得到同时选择所有 $a$ 的函数。这恰好足以逐项验证[上界集合的封闭性](EventualClosure.md)。

这里的适用范围不能延伸为 $\xi$ 本身必由 $u$ 产生。若 $\gamma$ 很大，恒等函数 $\gamma\to\gamma$ 可能不符合任何一个小值域条件。
