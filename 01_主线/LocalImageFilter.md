# 非序数参数的局部像条件及其交封闭性

第四十一轮　2026-12-28　[反射引理](ClubLocalReflection.md) · [局部表示](LocalClubCodes.md) · [本轮总结](Round41Summary.md)

## 1　允许初段表示逐次改变

在[指定层](SmallProjection.md)，对非零极限 $\alpha<\delta$ 及 $D\subseteq\delta$ 写
$$
M_\alpha(D)\iff \exists E\subseteq\alpha\quad
E\text{ 在 }\alpha\text{ 中闭无界且 }j(E)\subseteq D,
\qquad
D\in\mathcal L_j\iff\{\alpha:M_\alpha(D)\}\text{ 含闭无界集}.
$$
取 $j\restriction\mathcal P(\delta)$ 为集合参数即可定义这些集合。显然 $\mathcal F_j\subseteq\mathcal L_j$，只要先截去源见证的有界初段，再在极限点处限制。若 $M_\beta(D)$ 且 $\operatorname{cf}(\beta)>\omega$，其任一见证在 $\beta$ 内的极限点组成闭无界集，每个这样的极限点 $\alpha$ 都有 $M_\alpha(D)$。因此可用[反射下降第 4 节](ClubLocalReflection.md)。

**定理。** 设 $C$ 在 $\delta$ 中闭无界。在无界多个 $\beta<\delta$ 处分别存在
$$
b<\eta,\qquad F:V_b\to\mathcal P(\beta),\qquad
y\in V_{j(b)},\qquad C\cap j(\beta)=j(F)(y).
\tag{1}
$$
则 $C\in\mathcal L_j$。这里允许任意低秩输入 $y$，无需它是序数。

在每个可用端点取最小的 $n$ 使有 $b<\eta_n$ 的表示。若每个 $n$ 对应的端点都有界，则这些最小界的上确界也小于 $\delta$，矛盾。因此某个固定 $n$ 适用于无界多个端点。给表补空行并在源端逐行截短，即得每个 $\alpha<\delta$ 都有同一高度 $b_*=\eta_n$ 的表示。不需要选出一列 $F,y$。

令 $B=\{z<\delta:j(z)\in C\}$。它包含 $C$ 与 $j\restriction\delta$ 的闭合点集的交中所有共尾度为 $\omega$ 的点，故无界。取 $\alpha\in\operatorname{acc}(B)$，其共尾度严格超过 $\max(\omega,\Theta(\mathcal P(V_{b_*})))$。在 $\alpha$ 处取一份 $F,y$。按
$$
p_z=\{v\in V_{b_*}:z\in F(v)\}\qquad(z\in B\cap\alpha)
$$
着色。每个颜色均满足 $y\in j(p_z)$。由[共尾纤维论证](ClubLocalReflection.md)有一个颜色 $p$ 的纤维 $H$ 无界于 $\alpha$。源端对每个 $v\in p$ 都有 $H\subseteq F(v)$，取像在 $y$ 处检验便得 $j(H)\subseteq C$。将 $H$ 在 $\alpha$ 中取闭包，取像后仍落在闭集 $C$ 中。故 $M_\alpha(C)$ 成立，应用反射下降即得结论。

## 2　局部像条件构成真滤子

向上封闭显然，空集不可能通过任何端点。以下说明它对严格小于 $\delta$ 项的给定序数交封闭。

设 $r<\eta$ 且 $D_i\in\mathcal L_j$（$i<r$），取 $k$ 使 $r<\eta_k$。由[非平稳理想对小并封闭](LimitReflection.md)，有一个闭无界集 $K$，在其每个端点 $\alpha$ 上所有 $M_\alpha(D_i)$ 都成立。这里对每项取坏点集的并，不选取每项的闭无界见证。

先限于 $\alpha\in K$ 且 $\operatorname{cf}(\alpha)>\max(\omega,\Theta(V_{\eta_k}))$。在单个 $\alpha$ 处，对每个 $i$ 把所有见证组成非空集合 $Z_i$。由 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11) 在 $\eta_k$ 处取一张定义域包含于 $V_{\eta_k}$、值域命中各 $Z_i$ 的表。删去不合格输出，将剩下的全部闭无界集取交得 $E$，空族取 $\alpha$。任一下界以上各行首个更大点有共同严格上界，否则有从 $V_{\eta_k}$ 子集到 $\operatorname{cf}(\alpha)$ 的满射。迭代这个取界过程可数次，所得上确界仍小于 $\alpha$ 且在每行内。故 $E$ 闭无界。每个 $i$ 都有一个被命中的见证包含 $E$，故 $j(E)\subseteq D_i$。再由反射下降，$\bigcap_{i<r}D_i\in\mathcal L_j$。

长度为 $\eta$ 时，先取各 $\eta_n$ 初段的交，再对这些唯一确定的交作可数交。其余小于 $\delta$ 的序数长度用一张单射重排至 $\eta$，空位补全集。

**集合指标。** 给定任意族 $\langle D_i:i\in I\rangle$，令 $P_z=\{i:z\notin D_i\}$。若实际非空模式少于 $\delta$ 种，按首次出现排列。对每个非空模式 $P$ 令 $B_P=\delta\setminus\{z:P_z=P\}$。只要 $i\in P$，就有 $D_i\subseteq B_P$，故 $B_P\in\mathcal L_j$。取这些 $B_P$ 的交即得原交。这个证明不选各模式的代表。由 $\delta\not\hookrightarrow\mathcal P(V_\eta)$，可取 $I=V_\eta$。

## 3　不能改成对角交

由[长交第 7 节](LongIntersections.md)，逐项像尾段的对角交是
$$
A=\{z<\delta:j\,''z\subseteq z\}.
$$
证明 $A\notin\mathcal L_j$。若属于，取一个合格端点 $\alpha$，其共尾度严格超过 $\kappa=\operatorname{crit}(j)$。这样的点与任意闭无界集相交，可沿其递增连续枚举取任一介于 $\kappa$ 与 $\eta$ 之间的不可数正则序号，存在性见[反射界](ReflectedBounds.md)。取见证 $E$ 及其递增枚举 $h$。令 $q=\kappa+\omega$。因 $\operatorname{otp}(E)\ge\operatorname{cf}(\alpha)>q$，有
$$
y=j(h)(q)\in j(E)\subseteq A.
$$
枚举连续，故 $y$ 共尾度为 $\omega$，从而 $j(y)=y$。另一方面，$q$ 处于 $[\kappa,j(\kappa))$，不是像序数。若 $y=j(z)$，由 $j(z)\in j(\operatorname{ran} h)$ 可知 $z=h(t)$，于是 $q=j(t)$，矛盾。因此 $\mathcal L_j$ 不正规，且严格小于普通闭无界滤子。这里没有判定 $\mathcal F_j=\mathcal L_j$ 是否成立。

[第四十二轮](GlobalProjection.md)已将序数输入的逐段表示提升为全局表示。本篇第 1 节保留任意 $V_{j(b)}$ 输入的局部结论。
