# 在指定层以下同时取得高共尾度与可良序子集界

第三十七轮　2026-12-28　[指定层](SmallProjection.md) · [共同像段](SimultaneousTraces.md) · [本轮总结](Round37Summary.md)

## 1　要用的局部结论

工作于 $\mathsf{ZF}(j)$。沿用[第三十三轮第 5 节](WellorderedBounds.md)构造的 $\eta=\sup_{n<\omega}\eta_n>\lambda=\sup_n j^n(\operatorname{crit}(j))$。各 $\eta_n$ 是固定的 almost supercompact 基数，$\Theta(V_{\eta_n})<\eta_{n+1}$。记 $\delta=\eta^+$。这里 $\Theta(X)$ 是不能由 $X$ 的子集满射到的最小序数。

**引理。** 对任意 $a<\eta$，存在奇异基数 $\chi<\eta$，满足

$$
j(\chi)=\chi,\qquad \operatorname{cf}(\chi)>\max(a,\omega),\qquad
\chi^+\not\hookrightarrow\mathcal P(\chi),
\tag{1}
$$

且被 $j$ 固定的正则基数在 $\chi$ 中共尾。

因此，任何以序数为指标的 $\chi$ 的子集表都能把不同的输出重新编号至 $\chi$。若给出少于 $\operatorname{cf}(\chi)$ 个目标编号，它们便有共同的严格上界 $t<\chi$。还可在 $t$ 和 $\chi$ 之间取任意高的固定正则 $\tau$。这三步分别用到 (1) 的不同部分。

**用途。** [上一轮第 4 节](TraceReflection.md)在一个正则 $\tau$ 上同时做去重和取交，因而要控制 $\mathcal P(\tau)$。本轮先在 $\chi$ 去重，最后才在较小的 $\tau$ 取交。证明不对这些 $\tau$ 的幂集大小作任何假设。

## 2　在全宇宙中构造一个较大的例子

取 $b=\eta_n>\max(a,\omega)$。先暂时去掉高度限制和固定性，只要求奇异基数 $\sigma$ 的共尾度大于 $b$，正则基数在其下共尾，且 $\sigma^+$ 不能单射进 $\mathcal P(\sigma)$。

由 Reinhardt 假设有无界多个 almost supercompact 基数，参见 [Mohammd，第 4 节](https://arxiv.org/pdf/2505.00637#page=6)。每个这样的基数 $\xi$ 或其后继是正则的，因为 [Goldberg 推论 2.18](https://arxiv.org/pdf/2106.05916#page=10) 给出 $\operatorname{cf}(\xi^+)\ge\xi$，共尾度本身正则。因此也有无界多个正则基数。

取正则基数 $\rho>b$。递归 $\rho$ 步，每步先取严格超过 $\rho,\lambda$ 以及前面各项上确界的最小正则基数 $r_\xi$，再取严格超过 $r_\xi$ 的最小 almost supercompact 基数 $s_\xi$。令

$$
\sigma=\sup_{\xi<\rho}s_\xi.
$$

各步按最小序数唯一确定。$\sigma$ 为极限基数，$r_\xi$ 共尾于它，且 $\operatorname{cf}(\sigma)=\rho<\sigma$。确实，任何更短的共尾列逐项取首个更大的 $s_\xi$ 的下标，就会在正则的 $\rho$ 中给出更短的共尾列。

按 [Goldberg 第 6 页的定义](https://arxiv.org/pdf/2106.05916#page=6)，$\sigma$ 也 almost supercompact。对任意 $\gamma<\sigma$ 和 $\nu>\sigma$，取 $s_\xi>\gamma$，其见证的源高度小于 $s_\xi$，自然小于 $\sigma$。同理 $\eta$ 也 almost supercompact。由上述推论，$\sigma^+$ 正则，因为 $\sigma$ 奇异。

由 [Goldberg 命题 2.1](https://arxiv.org/pdf/2106.05916#page=5)及[小投影第 1 节](SmallProjection.md)，最小 rank Berkeley 基数不超过 $\lambda$。在 [Goldberg 定理 3.13 的证明](https://arxiv.org/pdf/2106.05916#page=16)中，把起始的 almost supercompact 基数取为这里的 $\sigma>\lambda$。该证明给出 $\sigma^+$ 上扩张 $\omega$ 闭无界滤子的 $\sigma$ 完备超滤子 $W$。用到的是该证明对指定基数的推导，单独引用其定理陈述不足以指定 $\sigma$。[指定后继补证](SuccessorMeasure.md)另从定理 3.12 核对这一实例，取 $\mu=\sigma$。

对于已给的 $W$ 中的 $\sigma$ 项，先取各个长度 $s_\xi$ 的初段交，再对 $\xi<\rho$ 取交，得全交仍在 $W$ 中。若 $d:\sigma^+\to\mathcal P(\sigma)$，对每个 $z<\sigma$，在

$$
\{i<\sigma^+:z\in d(i)\}\quad\text{和它的补集}
$$

中恰有一个属于 $W$。对这 $\sigma$ 个唯一确定的集合取交，$d$ 在交上为常值。由于所有尾段属于 $W$，该交无界，故 $d$ 不可能单射。这就给出所需大例子。$\square$

## 3　只反射有秩界的断言

用纯集合公式 $\Phi(b,x)$ 表示以下性质。

1. $x$ 是奇异无限基数，$\operatorname{cf}(x)>b$，正则基数在 $x$ 中共尾。
2. 存在 $x$ 的后继基数 $\theta$，序数 $\theta+\omega$ 存在，且没有单射 $\theta\to\mathcal P(x)$。

在充分高的 $V_\nu$ 中有 $\Phi(b,\sigma)$，例如取 $\nu>\max(\eta,\sigma^++\omega+\omega)$。由 $\eta$ 的 almost supercompact 性，有

$$
\pi:V_{\bar\nu}\to V_\nu,\qquad \bar\nu<\eta,\qquad\pi(b)=b
$$

为初等嵌入。于是 $V_{\bar\nu}\models\exists x\,\Phi(b,x)$。对其中任一见证 $x$，第 2 条保证 $\theta+\omega<\bar\nu$。所有比较 $\theta$ 以下及 $\theta$ 本身基数和共尾度的映射，以及 $\theta\to\mathcal P(x)$ 的全部可能图，都在这个秩段内。幂集也完整。故两条性质在 $V$ 中仍然成立，包括后继基数的计算和不存在单射的否定断言。

现在在 **$V$ 中** 取满足 $\Phi(b,x)$ 的最小 $x$，记为 $\chi$。上一步保证 $\chi<\eta$。其纯集合定义只用固定参数 $b$，所以 $j(\chi)=\chi$。这里没有反射带 $j$ 的公式，也没有从秩段内的断言推出 $\chi$ 在全宇宙中 almost supercompact。

最后，对任意 $\zeta<\chi$ 取 $u=\sup_{m<\omega}j^m(\zeta+1)$。每一项小于 $\chi$，其共尾度条件给出 $u<\chi$。$j$ 固定 $\omega$ 及各自然数，故 $j(u)=u$。最小的严格超过 $u$ 的正则基数小于 $\chi$ 且固定。这就证明了引理。$\square$

## 4　一次编号能同时控制多少映射

以下是对[上轮第 7 节](TraceReflection.md)投影检验的一个独立推论。固定 (1) 中的 $\chi$、非零序数 $\gamma$ 和已给的 $s:\xi\to j(\gamma)$，其中 $\xi<\operatorname{cf}(\chi)$。记 $U_i=\{A\subseteq\gamma:s(i)\in j(A)\}$。给定任意一张表 $f:\gamma\times\chi\to\chi$。

**推论。** 有同一个 $A\subseteq\gamma$ 属于每个 $U_i$，且有 $t<\chi$，使得

$$
\forall z<\chi\quad |\{f(a,z):a\in A\}|\le |t|.
\tag{2}
$$

因 $\chi$ 为无限初始序数，$\chi\times\chi$ 可单射进 $\chi$。将整行函数图编码为 $\chi$ 的子集，不同的行按首次出现可良序。若其基数超过 $\chi$，就违反 (1)。故可取一张编号 $p:\gamma\to\chi$，同号当且仅当整行相同。取 $t<\chi$ 严格超过所有 $j(p)(s(i))$，令 $A=\{a:p(a)<t\}$。因 $t\le j(t)$，每个 $s(i)$ 都在 $j(A)$ 中。每列在 $A$ 上的输出按最小相应编号单射进 $t$，得到 (2)。空指标族也可直接取 $A=\varnothing$。

特别地，在一张已经给出的表内，任何列都不能把任一 $U_i$ 推成基数大于 $|t|$ 的均匀超滤子。界依赖整张表，不能对各列分别存在而未给出共同表的投影直接套用。本轮的[共同像段证明](SimultaneousTraces.md)将一张原表的整段限制一次编号，从而满足这一点。
