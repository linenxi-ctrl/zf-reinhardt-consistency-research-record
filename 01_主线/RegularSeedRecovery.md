# 正则分支的规范推前与四个恢复条件

第四十四轮　2026-12-29　[复核原题 §5](../04_审计/Post43ProofReview.md) · [排除证明](ShortSupportLift.md) · [本轮总结](Round44Summary.md)

**复核结论。** $j(a)(u)=\kappa$、$a_*W=U_\kappa^j$ 及四项等价均成立。反向恢复要求 $a$ 在某个 $W$ 大集上单射。下文把这件事与正则分支的存在分开。正则分支本身在[另一篇证明](ShortSupportLift.md)中导出矛盾。

## 1　设置与共尾度

工作于项目的 $\mathsf{ZF}(j)$。含 $j$ 的分离、替代可用，初等性只用于带集合参数的纯集合公式。用[第 33 轮指定层 §5](WellorderedBounds.md)。记 $\kappa=\operatorname{crit}(j)$，$\eta=\sup_n\eta_n$，$\delta=\eta^+$，$\eta,\eta_n,\delta$ 均为 $j$ 的不动点。由零开始列出 $\delta$ 以上的正则基数 $r_\alpha$。设
$$
\vec r=\langle r_\alpha:\alpha<\kappa\rangle,\qquad
M=\sup\operatorname{ran}(\vec r),\qquad R=r_\kappa,\qquad s=\sup j\,''R .
$$
$R$ 正则，$j(R)=r_{j(\kappa)}>R$ 也正则，故 $s<j(R)$。严格递增列 $j\restriction R$ 共尾于 $s$。若有更短的共尾列，对其每一项取第一个严格越过它的 $j(\beta)$，相应的 $\beta$ 在 $R$ 内共尾，违反正则性。因此 $\operatorname{cf}(s)=R$。

置 $U_s=\{A\subseteq R:s\in j(A)\}$。固定[小投影 §3](SmallProjection.md)的 $\pi:R\to\mu=\eta_n$，记
$$
u=j(\pi)(s)<j(\mu)=\mu,\qquad
W=\pi_*U_s=\{Y\subseteq\mu:u\in j(Y)\}.
$$
最后一式由 $s\in j(\pi^{-1}[Y])\iff j(\pi)(s)\in j(Y)$ 得出。这里与下文只使用给定函数、集合的取像和求值。

## 2　从纤维共尾度得到规范推前

暂设 $\Gamma=R$。由[二分证明 §§5–6](SupportThreshold.md)和[分解式 (1)](SeedDisintegration.md)，存在 $I_0\in W$，对 $i\in I_0$，$D_i$ 是 $R$ 上的正规非主测度，含 $\pi^{-1}\{i\}$，且存在唯一 $\tau_i\in(\eta,R)$ 使
$$
S_{\tau_i}=\{x<R:\operatorname{cf}(x)=\tau_i\}\in D_i.
$$
这里的正规性仅用于这些 $D_i$。在 $(M,R)$ 上共尾度退缩，且 $U_s$ 集中于共尾度大于 $\eta$ 的点，这解释了上游的集中结论。唯一性来自不同共尾度集合互不相交。例外行可把 $\tau_i$ 补为 $\delta$。

若 $\{i\in I_0:\tau_i=\delta\}\in W$，则 $S_\delta\in U_s$。这会给出 $\operatorname{cf}(s)=j(\delta)=\delta$，与 $R>\delta$ 冲突。故在一个 $I\subseteq I_0$、$I\in W$ 上有 $\delta<\tau_i<R$。每个这样的 $\tau_i$ 是正则基数，故恰为一个 $r_{a(i)}$，$a(i)<\kappa$。唯一性及在 $I$ 外补零给出 $a:\mu\to\kappa$。

令 $E=\{x<R:\operatorname{cf}(x)=\vec r(a(\pi(x)))\}$。对每个 $i\in I$ 都有
$$
S_{\tau_i}\cap\pi^{-1}\{i\}\ \subseteq\ E .
$$
所以 $E\in D_i$ 在 $I$ 上逐行成立。由分解得 $E\in U_s$，在 $s$ 处求值得到
$$
R=\operatorname{cf}(s)=j(\vec r)(j(a)(u)).
$$
$j(\vec r)$ 由参数 $j(\delta)=\delta$、$j(\kappa)$ 纯定义，仍从零开始列举，且 $\kappa<j(\kappa)$。故 $j(\vec r)(\kappa)=r_\kappa=R$。由严格递增性，
$$
\boxed{j(a)(u)=\kappa} \tag{1}
$$
对每个 $X\subseteq\kappa$，
$$
X\in a_*W
\iff a^{-1}[X]\in W
\iff u\in j(a^{-1}[X])
\iff j(a)(u)\in j(X)
\iff \kappa\in j(X).
$$
故 $\boxed{a_*W=U_\kappa^j}$。$U_\kappa^j$ 的非主性和 $\kappa$ 完备性由 $j$ 逐点固定 $\kappa$ 以下序数给出。若函数模该测度退缩，则其在 $\kappa$ 处的像值小于 $\kappa$，为某个固定序数，因此原函数在大集上常值。这个论证没有把正规性传给 $W$。

**独立校验。** 直接令 $b:R\to\kappa$ 在 $\operatorname{cf}(x)=r_\alpha$、$\alpha<\kappa$ 时取 $\alpha$，其他处取零。由 $\operatorname{cf}(s)=j(\vec r)(\kappa)$ 得 $j(b)(s)=\kappa$。第 35 轮对 $b$ 给出分解。把大于或等于 $\kappa$ 的代表值改为零，得到 $a':\mu\to\kappa$ 且 $b=_{U_s}a'\circ\pi$，故 $j(a')(u)=\kappa$。在上段假设下，$E$ 上 $b=a\circ\pi$，所以 $a'=_{W}a$。此校验表明，只求一个把 $u$ 送到 $\kappa$ 的标签可省去 $\Gamma=R$，由各 $D_i$ 集中得到该标签的解释则用到了第 43 轮条件。

## 3　反向恢复的四个等价条件

以下只需 (1)、$W$ 的种子定义及 $\pi$ 的投影性质。记
$$
L_s=\{j(f)(s):f:R\to\eta\},\qquad
L_\kappa=\{j(h)(\kappa):h:\kappa\to\eta\}.
$$
下列四项等价。

1. 存在 $g:\kappa\to\mu$ 使 $j(g)(\kappa)=u$。
2. 存在 $g:\kappa\to\mu$ 使 $\{i<\mu:g(a(i))=i\}\in W$。
3. 存在 $I\in W$ 使 $a\restriction I$ 单射。
4. $L_s=L_\kappa$。

**1 与 2。** 对同一张 $g$，第 2 项的成员条件恰为 $j(g)(j(a)(u))=u$，由 (1) 即第 1 项。

**2 与 3。** 左逆保证相等点集上的单射性。反过来，若在 $I$ 上单射，令 $g(t)$ 为 $I$ 内满足 $a(i)=t$ 的唯一 $i$，没有这样的 $i$ 时令 $g(t)=0$，因 $\mu>0$ 这总有定义。用唯一性构图即可。

**1 推出 4。** 对每个 $h:\kappa\to\eta$，有 $j(h)(\kappa)=j(h\circ a\circ\pi)(s)$，先得到无条件的 $L_\kappa\subseteq L_s$。对给定 $f:R\to\eta$，由投影取 $q:\mu\to\eta$ 使 $f=_{U_s}q\circ\pi$。若有第 1 项的 $g$，则
$$
j(f)(s)=j(q)(u)=j(q\circ g)(\kappa).
$$
这里的 $q$ 可随 $f$ 而变。

**4 推出 1。** 把 $\pi$ 的目标放宽到 $\eta$，得到 $u\in L_s$，从而有 $h:\kappa\to\eta$ 使 $j(h)(\kappa)=u$。在 $h(t)<\mu$ 时取 $g(t)=h(t)$，其余处取零。因为 $u<j(\mu)$，在 $\kappa$ 处求得的像值不变。

第 4 项不依赖于所取的统一小投影。推前相等本身不保证第 2 项在某个大集上逐点成立。

## 4　失败检验及停止点

置 $d(i)=\operatorname{otp}\{\ell<i:a(\ell)=a(i)\}$。若 $\{i:d(i)<a(i)\}\in W$，则 $j(d)(u)<\kappa$。记这个值为 $\beta$，有 $j(\beta)=\beta$，故 $\{i:d(i)=\beta\}\in W$。同一标签内的位置严格递增，所以 $a$ 在此大集上单射。于是恢复失败蕴含 $\{i:d(i)\ge a(i)\}\in W$。此处未从后一不等式反推失败。

[正则分支的排除](ShortSupportLift.md)同时适用于有 $g$ 和无 $g$ 两种假设。其矛盾来自 $M$ 上的逐点短支撑，并不使用上述位置不等式。因此在 $\Gamma=R$ 下没有可实现的恢复实例。本轮没有构造一个实际的 $g$，也没有证明在撤去 $\Gamma=R$ 后，第 1 项对任意这样的种子都成立或都失败。
