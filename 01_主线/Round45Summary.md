# 第四十五轮总结　奇异缺口的右端点与固定求值

2026-12-29　[项目状态](../STATUS.md) · [第 44 轮独立复核](../04_审计/Round44IndependentReview.md) · [本轮审计](../04_审计/Round45Audit.md) · [交接](../HANDOFF.md)

**结论。** 第 44 轮的排除证明已经独立复核。现在 $\Gamma=M=\sup_{\alpha<\kappa}r_\alpha$。本轮证明首个缺口 $s$ 在外部不是初始序数，其右端点是可测后继基数。还给出从一个乘积计算该端点和共尾度的方法。**本轮没有排除 $\Gamma=M$，也没有得到 Reinhardt 不一致性证明。**

## 1　从共尾列过渡到一个函数商

从零起列举指定的 $\delta=\eta^+$ 以上正则基数。记 $\kappa=\operatorname{crit}(j)$，$R=r_\kappa$，$H$ 为 $M$ 上所有短支撑的像的并，$s=\min(j(M)\setminus H)$。令 $C=r_\beta$ 是严格超过 $s$ 的首个正则基数。此时
$$
\sup j\,''M=M<s<C<j(M).
$$
每个 $X<M$ 都被某个固定的 $r_\alpha<M$ 截住。第 44 轮传播引理的有限次应用无法越过 $M$。

[乘积判据](SingularSeedRank.md)取 $P=\prod_{\alpha<\kappa}r_\alpha$，$U_b=\{A\subseteq\kappa:b\in j(A)\}$，$\chi_b=\operatorname{otp}(P/U_b)$。则
$$
\boxed{\beta=\min\{b<j(\kappa):\chi_b<r_b\},\qquad
M+1\le\chi_\beta<s,\qquad
\operatorname{cf}(\chi_\beta)=\operatorname{cf}(s).}
$$
关键是任一短支撑 $A$ 在各 $r_\alpha$ 内的上界形成一张乘积函数。其像在种子 $b$ 处严格越过 $j(A)\cap r_b$ 的各个元素。

## 2　为什么 $C$ 必须是后继

[基数与参数证明](SeedCardinality.md)把 $s$ 分成可数个递增的求值像。每一层的序型都能从一个 $V_\eta$ 参数及允许的参数算出，因此严格小于 $s$。由于 $\operatorname{cf}(s)>\omega$，各层的序型有共同界 $t<s$。按首次出现层和层内位置将 $s$ 单射进 $\omega\times t$。故 $\rho=|s|<s$。若 $\rho^+<C$，它由小序数 $\rho$ 定义，也应小于 $s$，矛盾。得到
$$
\boxed{M\le\rho<s<C=\rho^+.}
$$
传回源端，$W$ 几乎所有 $c_i$ 都是可测后继基数。在 $M$ 内能递归列出一条 $\kappa$ 长的严格递增共尾列及对应的正规测度。

跨层比较恰需把附加参数层提高到 $V_{\eta+1}$，由此还得到 $\sup_{n<\omega}j^n(M)<\Theta(V_{\eta+1})$。这没有将外部共尾列作为谓词交给相对 HOD。

## 3　同一缺口上的实际变化

[求值变化定理](SingularSeedVariation.md)先证明限制测度 $D_i\restriction c_i$ 逐项被 $j$ 固定，因而可以从允许参数恢复整个 $M$ 上的 $U_s$。再比较一组真正的秩段初等嵌入。它们有同一指定的嵌入图像、同一缺口 $s$、同一个 $U_s$，并且在给定的低层上与 $j$ 一致。

存在一张 $f\in P$，其每个值都被 $j$ 固定。无论指定哪个低层 $\eta_n$，在相应候选中 $e(f)(\beta)$ 都在 $s$ 内无界。先取每层的最小无界秩，再由 $\operatorname{cf}(\chi_\beta)>\omega$ 统一秩即可。若改为同一个候选必须匹配全部低层，其缺口只能是 $s$。逐层各有候选则在测度 $N$ 的一个成员上成立，不能互换量词。

## 4　离反证还有哪一步

记 $\theta=\operatorname{cf}(s)$，$m$ 是 $M$ 以上首个可测基数。[代表检验](SingularSeedRank.md)给出以下限制。

* 若 $\theta<M$，任何 $\theta$ 长的实际函数列都有模 $U_\beta$ 的严格上界。若能以 $\Theta(X)<M$ 的 $X$ 编号一批函数，命中一列共尾商类，就会矛盾。商良序本身没有给出这批函数。
* 若 $\theta\ge m$，一列同时代表会产生从 $m$ 到 $\mathcal P(M)$ 的单射，违反可测性。$R\le\theta<m$ 尚未被这两个检验覆盖。
* 若 $\theta=r_\gamma\ge R$，则 $\gamma<\beta$，从较低的商到较高的商确有共尾映射。把它改写成逐行小表已经相当于要求值域有界。

本轮在明确定位代表问题和共同见证的量词障碍后停止。建议第 46 轮先独立核查新证明，尤其是 $C=\rho^+$ 与实际候选的参数合法性。若继续反证，优先检验能否从已有结构确定 $\beta=\kappa$。这将迫使 $\theta<M$，但还需独立的代表或命中机制。若仍只能增加必要条件，再评估转向相对一致性校准。本轮没有同时启动其他方向。

[验证日志](../04_审计/Round45Validation.log)记录 48 个 Lean 文件和 11 份有限检验通过。本轮新增 11 条抽象命题，尚未形式化整个集合论证明。
