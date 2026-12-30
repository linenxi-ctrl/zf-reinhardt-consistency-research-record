# 只控制候选闭无界集的下一点

第四十一轮　2026-12-28　[正规测度](LocalRectangles.md) · [局部像条件](LocalImageFilter.md) · [本轮总结](Round41Summary.md)

设 $\delta$ 是[指定层](SmallProjection.md)，$D\subseteq\delta$，$N$ 为 $\delta$ 上含全部尾段的正规 $\delta$ 完备超滤子。可取[第三十八轮第 3 节](LocalRectangles.md)中的外部 $\widehat N$。以下不需要与其他超滤子交换。

给定 $S\in N$ 和一列非空集合 $\langle\mathcal H_\alpha:\alpha\in S\rangle$。每个 $\alpha$ 是非零极限序数，每个 $H\in\mathcal H_\alpha$ 在 $\alpha$ 中闭无界且满足 $j(H)\subseteq D$。不要求每个截面都已编号。令
$$
P_\alpha(l)=\{\min(H\setminus(l+1)):H\in\mathcal H_\alpha\}\quad(l<\alpha),\qquad
B=\{l<\delta:\{\alpha\in S:\alpha>l,\ \operatorname{otp}P_\alpha(l)<\alpha\}\in N\}.
$$

**定理。** 若 $B$ 无界，则 $D\in\mathcal F_j$。

固定 $l\in B$。正规性使上述序型在一个 $N$ 成员上恒为某个 $\rho<\delta$。对每个 $i<\rho$，递增枚举在位置 $i$ 的值严格小于 $\alpha$，故模 $N$ 为唯一常数 $v_i$。取 $\rho$ 项交可知 $P_\alpha(l)$ 几乎处处等于同一个集合。正则性给出小于 $\delta$ 的严格上界。令 $f(l)$ 为使下式成立的最小 $t<\delta$，
$$
Y_l=\{\alpha\in S:\alpha>l,\ P_\alpha(l)\subseteq t\}\in N,
\qquad t=f(l).
$$
$f$ 与各 $Y_l$ 唯一确定。

取 $E$ 为 $B$ 的非零极限点中满足 $f\,''(B\cap z)\subseteq z$ 的所有 $z<\delta$。这是闭无界集，把 $f$ 在域外补零后取闭合点再交 $\operatorname{acc}(B)$ 即可。给定 $z\in E$，在 $S$ 中取 $\alpha>z$ 的尾段与所有 $Y_l$（$l\in B\cap z$）的交，仍是 $N$ 成员。在这个交上的每个 $\alpha$，每个 $H\in\mathcal H_\alpha$ 在 $z$ 以下无界，因为对每个这样的 $l$ 有
$$
l<\min(H\setminus(l+1))<f(l)<z .
$$
由闭性 $z\in H$。因此 $Z_z=\{\alpha\in S:\forall H\in\mathcal H_\alpha\ z\in H\}\in N$。

再给定 $\beta<\delta$，对 $z\in E\cap\beta$ 的 $Z_z$ 取交，并与 $S$ 和超过 $\beta$ 的尾段相交。取其中一个端点及其任一候选，便有 $E\cap\beta\subseteq H$，从而 $j(E)\cap j(\beta)\subseteq D$。由 $\sup j\,''\delta=\delta$ 得 $j(E)\subseteq D$。$\square$

**推论。** 若 $\Theta(\mathcal H_\alpha)\le\alpha$ 几乎处处成立，则每个 $l$ 都在 $B$ 中。因为下一点给出从候选族到 $P_\alpha(l)$ 的满射，复合逆枚举即可。反向，若 $D\notin\mathcal F_j$，则对每一列这样的候选族，所有充分大的 $l$ 都满足
$$
\{\alpha\in S:\alpha>l,\ \operatorname{otp}P_\alpha(l)=\alpha\}\in N .
$$
这里“几乎处处”的集合可以依赖 $l$。小宽度只需在一列给定的非空子族上成立，所有合格闭无界集组成的整族可能因任意截尾而有很宽的下一点集合。每个端点单独有单元素子族不足以应用定理。

若 $D\in\mathcal F_j$，截短一个源见证后，在它的极限点集上逐项截短，就给出一列单元素族。故在存在上述 $N$ 时，有一列满足定理的候选族也是必要条件。这个判据适用于任意 $D$，包括尚未给出序数表的目标。
