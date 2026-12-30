# 同一个小投影适用于整张表

第四十二轮　2026-12-28　[等价类拼合](QuotientReflection.md) · [原小投影](SmallProjection.md) · [矩形判据](ClubRectangles.md) · [本轮总结](Round42Summary.md)

## 1　全局定理

工作于 $\mathsf{ZF}(j)$。[指定层](WellorderedBounds.md)满足 $\eta=\sup_n\eta_n>\lambda=\sup_n j^n(\operatorname{crit}(j))$，每个 $\eta_n$ 是由 $j$ 固定的 almost supercompact 基数，$\Theta(V_{\eta_n})<\eta_{n+1}$。$\eta$ 也 almost supercompact，$\delta=\eta^+$ 正则，$j(\eta)=\eta$ 且 $j(\delta)=\delta$。[第三十五轮](SmallProjection.md)所用的指定后继超滤子见[第三十七轮补证](SuccessorMeasure.md)。

固定非零序数 $\gamma$ 和 $\xi<j(\gamma)$，令 $U=\{A\subseteq\gamma:\xi\in j(A)\}$。取[原小投影第 3 节](SmallProjection.md)证明中实际取得的 $\mu=\eta_n$、$\pi:\gamma\to\mu$，置
$$
W=\pi_*U,\qquad u=j(\pi)(\xi)<j(\mu)=\mu.
$$

**定理。** 对每张 $X:\gamma\to\mathcal P(\delta)$，有 $T:\mu\to\mathcal P(\delta)$ 满足
$$
A_X=\{a<\gamma:X(a)=T(\pi(a))\}\in U.
\tag{1}
$$
可令 $\operatorname{ran}(T)\subseteq\operatorname{ran}(X)$。特别地，
$$
j(X)(\xi)=j(T)(u).
\tag{2}
$$
$\mu,\pi,u$ 只依赖 $\gamma,\xi$。不要求同时给出所有 $X$ 的代表 $T$。

## 2　先形成唯一的等价类列

由 $W=\{B\subseteq\mu:u\in j(B)\}$，映射 $[f]_W\mapsto j(f)(u)$ 将 $\mu^\mu/W$ 严格保序地嵌入 $j(\mu)$。这里只比较给定函数的值。由[等价类拼合第 2 节](QuotientReflection.md)，$\mu$ 封闭。因而 $W$ 满足拼合定理的假设。

对 $\alpha<\delta$ 定义一个集合
$$
x_\alpha=\{Q:\mu\to\mathcal P(\alpha):
\{a<\gamma:X(a)\cap\alpha=Q(\pi(a))\}\in U\}.
\tag{3}
$$
在这一个 $\alpha$ 处取单射 $\alpha\to\eta$，就能把其子集编码到 $V_{\eta+1}$。于是原小投影给出 $x_\alpha\ne\varnothing$。两张合格表在各自的合格行集的交上给出同样结果，由推前定义可知它们模 $W$ 相等。反过来，与任一合格表模 $W$ 相等的表也合格。因此 (3) 是一个完整的等价类。把较长的一张合格表逐行截短仍合格，故这些类相容。

这里使用替代公理收集的是 (3) 唯一定义的集合。对每个 $\alpha$ 的单射和代表表都没有作同时选择。由[等价类拼合定理](QuotientReflection.md)，有 $T$ 使 $T\!\upharpoonright_\alpha\in x_\alpha$ 对每个 $\alpha<\delta$ 成立。

## 3　从每段相等到整行相等

若 $X(a)$ 与 $T(\pi(a))$ 不同，令 $d(a)$ 为它们对称差的最小元素，否则令 $d(a)=0$。因为 $d:\gamma\to\delta$，
$$
j(d)(\xi)<j(\delta)=\delta=\sup j\,''\delta .
$$
取 $\rho<\delta$ 使 $j(d)(\xi)<j(\rho)$。则 $\{a:d(a)<\rho\}\in U$。将其与由 $T\!\upharpoonright_\rho\in x_\rho$ 得到的一个 $U$ 成员相交，交上不可能有分歧。这就证明了 (1)。把 $T$ 中不在原值域的行换为 $X(0)$ 不损失任何相等行。最后对 (1) 中定义行集的纯集合公式取像，得 (2)。$\square$

不能把任意 $\delta$ 项的 $U$ 成员求交。这里只对给定的一个最小分歧函数使用了模 $U$ 有界性。等价类相容用的是整行在当前初段上相等，仅有每个位置分别模 $U$ 相等不够。

## 4　第三十八轮的全局问题

**闭无界集。** 令 $X(a)=C_a$ 为 $\delta$ 上闭无界集。由 (1) 取值域在原行中的 $T$，令
$$
E=\bigcap_{i<\mu}T(i).
$$
这是闭无界集。给定下界，取各行在此界以上首个更大点的上确界，再重复可数次，正则性保证极限仍低于 $\delta$，闭性保证极限属于每行。所有步骤由表确定。由 $E\subseteq T(i)$ 对所有 $i<\mu$ 成立，在目标端代入 $u<j(\mu)$ 得
$$
\boxed{j(E)\subseteq j(\vec C)(\xi).}
\tag{4}
$$
源端还有 $A_X\times E\subseteq R$。这回答了[第三十八轮](Round38Summary.md)的单项全局问题，且无需先缩小原行。由[像滤子的交封闭](ImageClubFilter.md)，给出少于 $\delta$ 项这样的成员，允许来自不同的表，也有同一个 $j(E)$ 包含在其交中。把见证的源初段截去即可去掉尾段例外。[恰到 $\delta$ 项的反例](LongIntersections.md)仍成立。

**函数。** 给定 $f_a:\delta\to\delta$ 的任意序数长表。用一张固定单射 $\delta\times\delta\to\delta$ 编码函数图，应用 (1) 后在源端解码，得到表 $g_i$，$i<\mu$。令
$$
b(z)=\sup_{i<\mu}(g_i(z)+1)<\delta .
$$
因此 $j(\vec f)(\xi)(y)<j(b)(y)$ 对每个 $y<\delta$ 成立。若有一列长度 $<\delta$ 的目标函数，各自来自这样的表，也可对各自的闭合点集使用 (4) 及交封闭，再以源见证的下一个点给出同一个严格上界，见[像滤子第 4 节](ImageClubFilter.md)。这里使用闭合点集的统一见证，未选择一列 $b$。

**任意关系。** 对 $R\subseteq\gamma\times\delta$，取 $X(a)=R_a$。若 $B=\{z:R^z\in U\}$ 无界，给 $z\in B$ 着色 $p_z=\{i:z\in T(i)\}$。每种实际颜色都在 $W$ 中，且 $\Theta(\mathcal P(\mu))<\eta$，故有一个无界的同色纤维 $H$。否则把每种颜色送到对应纤维的上界再逆枚举无界值域，就会有到 $\delta$ 的部分满射。记其颜色为 $p$，则
$$
(A_X\cap\pi^{-1}(p))\times H\subseteq R,\qquad A_X\cap\pi^{-1}(p)\in U .
$$
可先把 $B$ 换成任一给定的无界子集。由此也能直接推出[第四十一轮定理 A](ClubLocalReflection.md)，取 $H$ 的极限点即可。

**超滤子乘积。** 若 $N$ 是 $\delta$ 上任一 $\delta$ 完备超滤子，则 $U\times N$ 为超滤子。事实上对每个 $i<\mu$，由 $N$ 在 $T(i)$ 与其补集之间作唯一判定。取这些判定集的交 $H\in N$，置 $p=\{i:T(i)\in N\}$。若 $p\in W$，上述矩形落在 $R$ 中。否则改用 $\mu\setminus p$，矩形落在补关系中。这里无需 $N$ 正规或预设两次迭代交换。结论只涉及外部 $U=U_\xi$ 及这样的 $N$，没有判定 [Goldberg 问题 1.6](https://arxiv.org/pdf/2102.04677#page=2) 对一般超滤子或任意相对 HOD 限制的答案。

## 5　短支撑与局部序数表示

**单射表。** 若 $X$ 单射，(1) 使 $\pi$ 在 $A_X$ 上单射。故 $\xi\in j(A_X)$ 且 $|A_X|\le|\mu|<\eta$。这给出[共尾拼表第 5 节](CofinalTables.md)当时未知的短支撑，适用于任意 $\gamma$ 只要 $\gamma\hookrightarrow\mathcal P(\delta)$。若 $\gamma$ 为共尾度至少 $\eta$ 的这类序数，每个 $A_X$ 在 $\gamma$ 中有界，故 $\sup j\,''\gamma=j(\gamma)$。若 $\gamma$ 还是正则基数，正则性由初等性传到 $j(\gamma)$，于是 $j(\gamma)=\gamma$。没有从这一推论排除奇异的最早候选长度 $\Lambda$ 本身。

**只给逐段表示。** 假设 $D\subseteq\delta$，并有固定非零序数 $\mu_0<\eta$ 和 $u_0<j(\mu_0)$，使对每个 $\alpha<\delta$ 分别有 $Q:\mu_0\to\mathcal P(\alpha)$ 满足
$$
j(Q)(u_0)=D\cap j(\alpha).
\tag{5}
$$
取 $\mu=\eta_n>\mu_0$，给 $Q$ 补空行。令 $W=\{A\subseteq\mu:u_0\in j(A)\}$。在 $\mu$ 上满足 (5) 的全部表构成一个模 $W$ 等价类，因为两个值相等正好等价于行相等集属于 $W$。这些类相容，故由拼合定理得到 $T$。每个 $j(\alpha)$ 上 $j(T)(u_0)$ 与 $D$ 相同，故 $D=j(T)(u_0)$。若 $D$ 闭无界，将 $T$ 中不闭无界的行改为全集仍保留目标值，取全交便有 $D\in\mathcal F_j$。

允许 (5) 中的 $\mu_0,u_0$ 在端点间变化，只须在无界多个端点各自有一对小于 $\eta$ 的序数见证。对各端点取字典序最小一对，可能的对至多有 $\eta$ 个，由正则性有一对在无界多个端点适用。向下截短即得 (5)。即使最初允许任意大的序数表，只要在每个所需端点有某张序数表给出该截段，就能在该处用[原小投影](SmallProjection.md)将索引降低，再作同一论证。这里针对序数索引，任意 $y\in V_{j(b)}$ 的[局部表示](LocalClubCodes.md)尚不能直接代入。

## 6　与主问题的边界

(4) 的量词是对每个目标索引分别得到一个源闭无界集。不能把任意多项所需的源见证同时选出，更不能把 $j\restriction\delta$ 放进某个可良序函数表的像。[第三十三轮](WellorderedBounds.md)给出的逐坐标有界组覆盖下限仍为 $V_{\eta+1}$，超过这项投影直接处理的低秩输入。当前结论未推出 $\mathsf{ZF}(j)$ 不一致。
