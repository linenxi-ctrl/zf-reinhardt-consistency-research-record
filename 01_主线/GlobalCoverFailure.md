# 任意高度以上的可数覆盖失败

[高源短表逃逸](HighTableEscape.md) · [第一处无界外移](AdaptiveCover.md) · [右秩轨道](RightMap.md)

在项目的 $\mathsf{ZF}(j)$ 中工作。记 $\delta=\sup_n j^n(\operatorname{crit}(j))$。把上一轮的底高 $h$ 改为随一个序数标记变化的 $h_b$。以下不假设一列集合见证可以同时选择。

## 1　加一个任意高的固定标记

给定任意界 $\beta$，可取 $b>\max(\beta,\delta)$ 满足 $j(b)=b$。从更高序数出发普通迭代并取可数上确界即可。只考虑极限基数高度的初等自图 $q:V_\tau\to V_\tau$，要求 $q(b)=b,\ q(\delta)=\delta,\ \operatorname{crit}(q)<\delta$。任意高的 $j$ 不动极限基数上的限制都合格。

令 $h_b$ 为合格图的像在序数中无界的第一处。为免将旧高度的最小性误用于新族，重新证明存在性。若没有这样的点，以 $b+1$ 起步，递归定义长 $\delta+1$ 的严格递增序数列 $A$。后继项取严格超过前项及其所有有定义的合格像的最小序数，极限取上确界。每步存在，定义只用 $b,\delta$，故 $j(A)=A$。取足够高的 $j$ 限制，令 $\kappa=\operatorname{crit}(j)$，则
$$
j(A_\kappa)=A_{j(\kappa)}\ge A_{\kappa+1}>j(A_\kappa),
$$
矛盾。由 $q(b)=b$ 可知 $h_b>b$，且 $j(h_b)=h_b$。

对每个 $\xi<h_b$，所有定义在该处的合格像有共同界。因此低限制都属于某个集合，可选一个 $s$ 使其延伸仍给出无界的 $q(h_b)$。若 $s(\xi)\ge h_b$，对任一此类延伸普通复合两次仍固定 $b,\delta$，并给出 $q^2(\xi)\ge q(h_b)$，违反最小性。故 $s[h_b]\subseteq h_b$。由此排除后继高度。若有 $\xi<h_b$ 且 $V_\xi$ 的子集满射到 $h_b$，将该满射沿这些延伸搬运，会使固定集合 $V_{s(\xi)}$ 的子集满射到无界的序数，矛盾。故 $h_b$ 封闭。取一次实际外移即可由可数共尾列的搬运排除 $\operatorname{cf}^V h_b=\omega$。

## 2　为什么原来的右秩证明可以重用

现在写 $h=h_b$。选取延伸 $s$ 的两图，按[短表逃逸 §1](HighTableEscape.md)先收齐本高度从 $h$ 到 $I_h$ 的全部 OD 表的首个代码，再提高 $d$ 的源，最后提高 $L=e(h)$。这一步在选定新 $h$ 之后执行，未要求 $d$ 在自己的源中正确计算全局 HOD。每个表只需要一个已经核对的集合满足断言。

原来的 $R(h),C_B,\rho_h$ 以及用于检验的基础图均照旧定义。只在构造两张外图时附加 $b$，不要求所有基础图固定它。定理 O、P 用到的条件是两图的低限制相同、固定 $\delta$、$h<d(h)<e(h)$、封闭性和高度余量。最小临界点论证只用 $\delta,h$ 及测试列。尾固定性仍给出固定每组所需序数的图。故这些证明均不要求 $h$ 在未加标记的图族中也是首个外移高度。

令 $z_0=h,\ z_{n+1}=\Phi(z_n)$。可稳定种子区间使 $z_{n+1}\in P_h$，其中 $P_h$ 是该高度全序数值良序商的秩集。由高源短表逃逸，得到
$$
\boxed{\quad
\forall\beta\ \exists h>\beta\ \exists f:\omega\to P_h\quad
\forall Y\in\mathrm{HOD}\ 
(|Y|^{\mathrm{HOD}}\le h\ \Longrightarrow\
\{n:f(n)\in Y\}\text{ 有限}).
\quad} \tag{1}
$$
可取 $f(n)=z_{n+1}$，故 $f$ 严格递增。对任意 $Y$ 先截到 $I_h$ 即可。这里 $h$ 是 $V$ 的基数，因而也是 HOD 的基数。没有得到在所有高度同时选出 $f$ 的类函数。

## 3　对任意预先给定的参数集也成立

对固定的 $h$，若序数集 $Y$ 可由有限序数和有限个 $V_h$ 参数定义，且同时有用这些类型参数定义的从 $h$ 到 $Y$ 的部分满射，则 $Y$ 包含于某个 HOD 中大小至多 $h$ 的集合。把参数打包到 $V_\eta$，$\eta<h$。反射到一个秩段，固定公式和序数参数，遍历 $V_\eta$ 的所有可能参数。对每个 $i<h$ 收集各合法参数的第 $i$ 个输出。该行 OD，序型小于 $h$，因为它是 $V_\eta$ 的部分函数像。HOD 中并起 $h$ 行即可。允许输入 $V_h$ 也成立，按输入秩分层取输出集，每一层用同一封闭性证明。

于是对任意集合 $X$ 及任意序数界，可以先选 $h$ 高过此界及 $X$ 的秩，再取 (1) 的 $f$。对所有 $x\in X$，即使使用 $X,x$ 和任意有限序数参数，每个可用上述方式枚举的候选表仍只命中有限多项。特别地
$$
\forall X\ \exists f:\omega\to\mathrm{Ord}\qquad
\forall x\in X\quad f\notin\mathrm{OD}(X,x).
$$
所以不存在一个固定参数集 $X$，使所有可数序数列都能由其中一个参数和有限个序数定义。这个结论比只对无参数 HOD 排除一张表多允许了一个任意预先给定的集合。它本身还没有导致纯 ZF 矛盾。

## 4　把最小失败基数作为序数函数研究

对每个无限 HOD 基数 $t$，令 $\alpha(t)$ 为最小的序数，使其中有一条可数列不被任何 HOD 中大小至多 $t$ 的集合覆盖。式 (1) 保证对每个 $t$ 都有定义，取更高的 $h$ 即可。单调性给出
$$
t<\alpha(t),\qquad t\le t'\ \Longrightarrow\ \alpha(t)\le\alpha(t').
$$
函数用纯集合语言统一定义。若 $j(t)=t$，则 $j(\alpha(t))=\alpha(t)$。对实际构造的 $h$，还有 $\alpha(h)\le|P_h|^{\mathrm{HOD}}$。

由最小性，$\alpha(t)$ 为 HOD 基数，任何失败列都无界于它，故 $\operatorname{cf}^V\alpha(t)=\omega$。写 $\gamma(t)=\operatorname{cf}^{\mathrm{HOD}}\alpha(t)$。将失败列沿 HOD 的递增共尾映射取最小覆盖下标，得到 $\gamma(t)$ 中的无界可数列。因此
$$
\operatorname{cf}^V\gamma(t)=\omega,\qquad
\gamma(t)>t\ \Longrightarrow\ \gamma(t)=\alpha(t).
$$
最后一步用 HOD 内 $\gamma(t)$ 正则，故其大小至多 $t$ 的 HOD 子集全有界。若 $\gamma(t)>t$，这些下标本身已经见证覆盖失败，故最小性迫使等号。

这里用于定义 $\alpha(t)$ 的失败列只保证不能整列覆盖。式 (1) 在更大的 $P_h$ 上给出的“最终避开”不能自动转移给最小失败基数上的原列。[下一篇](MinimalEscape.md)用前缀编码得到同一高度上的新列。
