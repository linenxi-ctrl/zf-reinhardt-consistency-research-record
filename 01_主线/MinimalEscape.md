# 最小失败基数上的前缀编码与精确覆盖界

[任意高度的失败](GlobalCoverFailure.md) · [高源轨道](HighTableEscape.md)

令 $M=\mathrm{HOD}$。在外部 $V$ 工作，不要求 $V$ 满足选择公理。固定无限 HOD 基数 $t$。称 $A\in M$ 为 $t$ 小集，若 $M\models |A|\le t$。记 $\alpha=\alpha(t)$ 为最小的序数，其中有一条可数序列不被任何 $t$ 小集覆盖。存在性来自[任意高度的失败 §4](GlobalCoverFailure.md)。以下论证一旦给定存在性就无需嵌入。

## 1　不被整列覆盖等价于存在最终避开所有小集的列

给定无限序数 $\beta$ 和一条 $f:\omega\to\beta$，其值域不包含于任何 $t$ 小集。在 $M$ 中取单射 $c:\beta^{<\omega}\to\beta$。每个有限序数元组都在 $M$ 中，故
$$
x_n=c(f\restriction(n+1))
$$
在 $V$ 中逐项有定义。若某个 $t$ 小集 $Y\subseteq\beta$ 命中无穷多个 $x_n$，则
$$
Z=\bigcup\{\operatorname{ran}(s):s\in\beta^{<\omega},\ c(s)\in Y\}
$$
在 $M$ 中大小至多 $t$，且覆盖 $f$ 的每一项，矛盾。反过来，最终避开每个 $t$ 小集当然排除整列覆盖。因此对每个 $\beta$，两种**存在断言**等价，最小高度相同。没有断言原来那条 $f$ 已经具有最终避开性质。

## 2　把 $t$ 提升到所有严格小于 $\alpha$ 的 HOD 基数

已知 $\alpha$ 为 HOD 基数，$\operatorname{cf}^V\alpha=\omega$。取 §1 在 $\beta=\alpha$ 上构造的 $x_n$。则
$$
\boxed{\qquad
\forall Y\in M\ (Y\subseteq\alpha,\ |Y|^M<\alpha)
\quad \{n:x_n\in Y\}\text{ 有限}.
\qquad} \tag{1}
$$
若命中无穷多次，取 $M$ 中双射 $b:\xi\to Y$，$\xi<\alpha$。把命中项按自然数次序拉回 $\xi$，由 $\alpha$ 的最小性，这条可数列被某个 $t$ 小集覆盖。其沿 $b$ 的像仍是 $t$ 小集，命中无穷多个 $x_n$，违反 §1。

特别地 $x_n$ 最终越过每个 $\zeta<\alpha$。取严格递增子列时每步只需取首个合格自然数，不需要依赖选择。若需保留前缀信息，每个子列项仍可解码出原 $f$ 的一个初段，长度趋于无穷。由此也得到
$$
\boxed{\qquad t\le u<\alpha(t)
\quad\Longrightarrow\quad \alpha(u)=\alpha(t)\qquad} \tag{2}
$$
其中 $u$ 可取任意 HOD 基数，按相同公式定义 $\alpha(u)$。一边由单调性，另一边由 (1)。

## 3　所有可发生的失败高度

定义序数类
$$
\mathcal S=\{\lambda:\lambda\text{ 为无限 HOD 基数，且存在 }x:\omega\to\lambda
\text{ 最终避开每个 HOD 中大小小于 }\lambda\text{ 的子集}\}.
$$
则对每个无限 HOD 基数 $t$，
$$
\alpha(t)=\min(\mathcal S\setminus(t+1)).
$$
存在性只须在前篇取一个大于 $t$ 的外部高度。等式由 (1) 及定义立即给出。因而 $\mathcal S$ 无界，每个成员在 $V$ 中均有共尾度 $\omega$。对 HOD 正则的 $\lambda$，反向也成立，严格递增的外部可数共尾列最终逃出所有 HOD 小集。

若 $\lambda\in\mathcal S$ 为 HOD 奇异基数，令 $\gamma=\operatorname{cf}^M\lambda$。由 $M$ 的共尾函数将外部可数共尾列投到 $\gamma$，得 $\operatorname{cf}^V\gamma=\omega$，且 $\gamma$ 在 HOD 内正则。因此 $\gamma\in\mathcal S$。这解释了为什么在 $\alpha(t)$ 奇异时必有 $\gamma\le t$。并非每个 HOD 奇异而外部可数共尾的基数都已证明属于 $\mathcal S$。

## 4　一个反向判据

要在某个 $t$ 处否定上一轮的覆盖失败，等价于证明所有 $\lambda>t$ 都不在 $\mathcal S$。对 HOD 正则基数只需排除外部可数共尾。对 HOD 奇异基数，下一篇给出一个不同的等价检验，见[固定指标的乘积](FixedIndexProduct.md)。两种检验同时成立才给出与高源轨道相反的结论。
