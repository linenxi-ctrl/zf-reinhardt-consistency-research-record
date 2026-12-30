# 指定后继上的超滤子，补全固定基数这一步

第三十七轮　2026-12-28　[小投影](SmallProjection.md) · [反射引理](ReflectedBounds.md) · [本轮总结](Round37Summary.md)

## 1　审计指出的问题

[独立核查 B5 第 2.4 节](../work/ds_B5_small_projection.md)提出，套用 [Goldberg 定理 3.13 的证明](https://arxiv.org/pdf/2106.05916#page=16) 时需要一个固定指定基数、且临界点低于最小 rank Berkeley 基数的秩段自嵌入。仅知道项目的原嵌入 $j$ 固定 $\eta$，确实没有直接给出后一项。该核查建议把这步记作额外假设 (H)。

**结论。** (H) 可以证明。选择自嵌入的秩段高度时，把要固定的基数安排成该秩段中第二大的无限基数即可。不需要最小 rank Berkeley 基数等于 $\sup_n j^n(\operatorname{crit}(j))$。下文直接逐项核对 [Goldberg 定理 3.12](https://arxiv.org/pdf/2106.05916#page=15) 的输入，避开定理 3.13 的存在性省略。

设 $\lambda_0$ 为最小 rank Berkeley 基数。其存在来自 [Goldberg 命题 2.1](https://arxiv.org/pdf/2106.05916#page=5)，在项目的类符号约定下也可用[取值迭代的尾固定性](../work/01_Qi_audit.md)验证。设 $\mu>\lambda_0$ 为奇异的 almost supercompact 基数，$\theta=\mu^+$。在本项目的应用中取 $\mu=\eta$。由 `SmallProjection.md` 第 1 节，$\eta$ 是 almost supercompact，且 $\eta=\sup_n\eta_n$ 奇异并满足 $\eta>\lambda\ge\lambda_0$，所以此时 $\theta=\delta$。由 [Goldberg 推论 2.18](https://arxiv.org/pdf/2106.05916#page=10)，$\operatorname{cf}(\theta)\ge\mu$，因 $\mu$ 奇异，$\theta$ 正则。要证明 $\theta$ 上存在包含所有尾段的 $\theta$ 完备超滤子。这里按通常约定，$\xi$ 完备指对长度严格小于 $\xi$ 的给定序数列取交封闭。

## 2　选高度并直接计算完备度

由 [rank Berkeley 的定义](https://arxiv.org/pdf/2106.05916#page=5)，可取

$$
k:V_{\theta+\omega}\to V_{\theta+\omega},\qquad
\omega<c=\operatorname{crit}(k)<\lambda_0 .
$$

在 $V_{\theta+\omega}$ 中，$\theta$ 是最大的无限初始序数，$\mu$ 是它的直接前驱基数。确实，所有涉及该秩段内两个序数的双射图都只比相应序数高有限秩，仍在该段内。$\theta$ 以上的序数只有 $\theta+n$，$0<n<\omega$，其基数仍为 $\theta$。故这两个参数均由纯集合公式在这个结构中无参数定义，于是

$$
k(\mu)=\mu,\qquad k(\theta)=\theta.
\tag{1}
$$

这已经给出 (H)，也适用于[反射引理第 2 节](ReflectedBounds.md)构造的大例子。这里没有断言任意更高秩段上的自嵌入都固定 $\mu$。

令 $s=k\,''\theta$，并令 $U=\{A\subseteq\mathcal P(\theta):s\in k(A)\}$。全部相关幂集、函数图和序列均在预留的有限秩范围内。由种子定义，$U$ 是 $\mathcal P(\theta)$ 上的细超滤子。对每个 $i<\theta$，$k(i)\in s$，给出细性。若给出按 $\theta$ 编号的 $U$ 成员列，在目标处对 $s$ 内每个位置检查。因为 $s$ 的每个元素都是某个 $k(i)$，$k(\langle A_i:i<\theta\rangle)$ 在该位置的值就是 $k(A_i)$，故对角交仍在 $U$ 中，给出正规性。这里不要求 $k(i)=i$。

对长度小于 $c$ 的列，索引逐点固定，故 $U$ 为 $c$ 完备。另一方面，每个 $\{x\subseteq\theta:i\in x\}$（$i<c$）都在 $U$ 中，但它们的交不在。因为 $c\notin s$，而 $c<k(c)$，所以 $k(c)\nsubseteq s$。于是 $U$ 非主且 $\kappa_U=c$。这里完全不需要无选择超积的初等性。

## 3　放入 $U$ 的滤子

令 $S=\{\alpha<\theta:\operatorname{cf}(\alpha)=\omega\}$，取

$$
F=\{X\subseteq\theta:\exists B\subseteq\theta\text{ 闭无界}\quad B\cap S\subseteq X\}.
$$

$\theta$ 正则不可数，所以 $S$ 平稳。$F$ 是真滤子且包含所有尾段。由 [Goldberg 定理 3.3](https://arxiv.org/pdf/2106.05916#page=12) 普通闭无界滤子为 $\mu$ 完备。若 $X_i\in F$，则 $X_i\cup(\theta\setminus S)$ 都在普通闭无界滤子中。对后者取交即可得到 $F$ 的 $\mu$ 完备性，不用选取各自的闭无界见证。

由 (1) 和秩余量，$k(F)=F$。$s$ 无界，且对可数递增序列的上确界封闭，因 $k$ 固定 $\omega$，可沿 $k\restriction\theta$ 取唯一原像。于是 $s$ 的闭包中共尾度为 $\omega$ 的点都在 $s$ 中。确实，在这样的极限点下沿一条可数共尾列逐项取更大的 $s$ 的最小元素即可。故 $s\in F=k(F)$，即 $F\in U$。

## 4　核对定理 3.12 中另一个细超滤子

记 $Y=\mathcal P(\theta)$。需要一个在 $\mathcal P(Y)$ 上的良基、$c^+$ 完备、细的超滤子 $W$，并使 $W$ 几乎所有 $x$ 都满足 $\operatorname{hartogs}(\mathcal P(x))<\mu$。Hartogs 数指不能单射进给定集合的最小序数。以下展开 [Goldberg 引理 2.7](https://arxiv.org/pdf/2106.05916#page=7) 与[命题 2.14 的种子构造](https://arxiv.org/pdf/2106.05916#page=9) 在此处的用法。

**低秩的 Hartogs 界。** 对每个 $b<\mu$，有 $\operatorname{hartogs}(\mathcal P(V_b))<\mu$。把需要的绝对性写成一个带参数 $b$ 的纯集合公式。令 $\alpha_0$ 是最小的使 $V_{\alpha_0}$ 满足
\[
\exists\xi\,\exists\rho\,[\rho\text{ 为极限}\land b+\omega<\rho\land\xi<\rho\land\text{“不存在 }\xi\to\mathcal P(V_b)\text{ 的单射”}]
\]
的高度。该高度存在，而 almost supercompact 的反射引理给出 $\alpha_0<\mu$。在 $V_{\alpha_0}$ 中取相应的 $\xi,\rho$。若外部存在单射 $f:\xi\to\mathcal P(V_b)$，则
\[
\operatorname{rank}(f)\le\max(\xi,b+1)+2<\rho<\alpha_0,
\]
所以 $f\in V_{\alpha_0}$，与该层的断言矛盾。因此 $\operatorname{hartogs}(\mathcal P(V_b))\le\xi<\alpha_0<\mu$。这一步只用反射公式和秩余量，不把源段见证的绝对性留给后面的种子映射。

**良基性的高度余量。** 按 [Goldberg 第 3.2 节](https://arxiv.org/pdf/2106.05916#page=12)，良基指每个序数的相应约化积都良基。对固定集合 $\mathcal P(Y)$ 上的所有超滤子，若有不良基者，逐个取最小失败序数。替代公理给出这些序数的一个共同严格上界。选极限高度 $\nu$ 超过该界和所用参数并留出 $\omega+\omega$ 的秩余量。于是对这个固定底集，$V_\nu$ 内的良基判断向外有效。每个相关函数集、商集及可能见证不良基的子集都在范围内。这一取界没有预设待构造的 $W$。

**构造。** 由引理 2.7，因 $c<\lambda_0<\mu$，可取 $\pi:V_{\bar\nu}\to V_\nu$，$\bar\nu<\mu$，临界点严格超过 $c$，且 $\mu,Y$ 在值域内。记 $\pi(\bar\mu)=\mu,\ \pi(\bar Y)=Y$。取

$$
\bar W=\{A\subseteq\mathcal P(\bar Y):\pi\,''\bar Y\in\pi(A)\},\qquad
W=\pi(\bar W).
$$

$\bar\nu$ 是极限高度，故 $\bar W\in V_{\bar\nu}$。更明确地，$V_\nu$ 满足“无最大序数”，初等性把这句话传到 $V_{\bar\nu}$，所以 $\bar\nu$ 是极限序数；又 $\bar Y\in V_{\bar\nu}$，故 $\bar W$ 的秩仍低于 $\bar\nu$。$\bar W$ 细，且对至多 $c$ 项的交封闭，因为 $\pi$ 逐点固定 $c+1$。在源段内，对任意 $f\in V_{\bar\nu}$、任意 $\gamma<\bar\nu$ 的序数值函数，令
\[
\Phi([f])=\pi(f)(\pi\,''\bar Y).
\]
由种子定义，$[f]=[g]$ 当且仅当 $\Phi([f])=\Phi([g])$，而商序的严格次序也由 $\Phi$ 保持。因此源段中的每个非空商子集都可映成序数集并取最小元，得到良基性。初等性和前述高度余量把细性、$c^+$ 完备性和良基性传给 $V$ 中的 $W$。

最后，$\pi\,''\bar Y$ 可由逆映射单射进 $V_{\bar\nu}$，$\bar\nu<\mu$。按种子定义，$\bar W$ 集中在能单射进某个 $V_b$（$b<\mu$）的集合上，于是 $W$ 也集中在能单射进某个 $V_b$（$b<\mu$）的集合上。用本节第一段的 Hartogs 界即得所需结论。

## 5　取原子并提升完备度

现在 [Goldberg 定理 3.12](https://arxiv.org/pdf/2106.05916#page=15) 可用，参数取 $\theta,\mu,U,F,W$。得到 $F$ 的一个原子 $A$，所以 $F$ 限制到 $A$ 所得的滤子是 $\theta$ 上的超滤子，包含所有尾段。它仍为 $\mu$ 完备，因为 $X$ 属于限制滤子当且仅当 $X\cup(\theta\setminus A)\in F$。取一条长度 $\operatorname{cf}(\mu)<\mu$ 的共尾列，对已给的 $\mu$ 项先沿共尾列取初段交，再取这些交的交。最后把任意小于 $\mu^+$ 长度的列重排到 $\mu$。这样得到所需的 $\theta$ 完备超滤子。$\square$

本篇只核查所用文献结果在指定层的实例，仍将引理 2.7、定理 3.3、定理 3.12 等列为外部输入。没有将它们计入 Lean 验证。B5 的原始报告保持不变，其他分支的评估不在这项补证的范围内。
