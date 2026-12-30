# 不同右秩在同一个集合代数上的一致性

[参数与检验](FixedTests.md) · [有界表](CofinalityMerge.md) · [应用的量词](MatchedSuccessors.md) · [项目索引](../README.md)

沿用第十一轮的测度原子分支及其记号。在 HOD 中，$\chi$ 正则且为强极限，$\delta<h<\tau=(2^h)^{\mathrm{HOD}}<\chi$。以下所有按序数指标计数的地方，计数对象都是等价类的最小指标。它们由序数参数定义，属于 HOD。表中实际出现的超滤子或关系不必属于 HOD。

## 1　指标列中的参数集可以没有良序

**引理 BJ。** 在[定理 BB §2](CofinalityMerge.md)的框架中，令 $\theta<\chi$，$(C_i:i<\theta)$ 一致序数可定义。假定任意有限多个 $C_i,W_z,X_u$ 都有[共同的逐点固定图](FixedTests.md)。令
$$
\Omega=\{(i,R,t):i<\theta,\ R\in C_i,\ t\in V_h\}.
$$
若 $T_z(w)\subseteq\Omega$，其余条件与 BB 相同，则完整表
$$
\mathcal R_z=\{(D_z(w),T_z(w)):w\in W_z\}
$$
的不同最小代表在 HOD 中少于 $\chi$ 个。若列数有限，则至多 $\tau$ 个。

**一列。** 记参数集为 $C$，令 $T_z(w,R)=\{t:(0,R,t)\in T_z(w)\}$。先按下式分组
$$
\mathcal F_z=\{T_z(w,R): w\in W_z,\ R\in C\}.
$$
这是在 $W_z\times C$ 上使用常值虚位父项的 BB，故至多有 $\tau$ 组。虚位父项可统一用固定主超滤子，应用 BB 时相应改变父秩。

同组取最小指标 $z_0$，令 $G=W_{z_0}\times C$。给该组中出现的每个整行 $T$ 赋码
$$
c(T)=\{(R,(v,S))\in C\times G:T(R)=T_{z_0}(v,S)\}.
$$
对每个 $R$，对应的截面非空，因 $\mathcal F_z=\mathcal F_{z_0}$。若两行码相同，就对该 $R$ 用同一个 $(v,S)$ 读出相同的 $T(R)$。故码唯一决定整行。$C$ 为空时只有空行，结论照旧。注意即使 $R$ 不同也产生同一个截面值，码仍保留它在原行中的位置。

于是用 $\{(D,c(T)):(D,T)\in\mathcal R_z\}$ 保序数指标之间的相等与不等。所有这样的码均属于
$$
\mathcal P\bigl(X_u\times\mathcal P(C\times G)\bigr).
$$
由[逐点固定计数](FixedTests.md)该集合的 $\Theta$ 小于 $\delta$。组内不同完整表的最小指标按递增排列的序型小于 $\delta$，否则逆编码给出到 $\delta$ 的部分满射。故总数在 HOD 中至多 $\tau$。将有限多个 $C_i$ 作带有限标签的不交并即得有限情形，零列可用一个空参数集。

**无限多列。** 对 $\theta$ 的 HOD 基数归纳。通过 HOD 中的双射重排列，只需处理无限初始序数 $\theta$。按所有 $\xi<\theta$ 的限制表共同分组。每个限制表仍保留父项，对同一行只保留列号小于 $\xi$ 的部分。依归纳假设，每个 $\xi$ 处的最小代表集在 HOD 中大小小于 $\chi$。这些代表集的序列属于 HOD，故有共同无限基数界 $\lambda<\chi$。按每层的代表序号给组编码，组数至多 $\lambda^\theta<\chi$。

组内若 $\operatorname{cf}^V\theta\ge\delta$，对任一行及父项，在另一表里匹配它前 $\xi$ 列和同一父项的见证构成递减非空族。若交为空，各见证首次退出的层数无界，与 $\Theta(W_{z'})<\delta$ 矛盾。互换两表可得完整表相等。

若 $\sigma=\operatorname{cf}^V\theta<\delta$，就在 $V$ 取严格递增共尾列 $f:\sigma\to\theta$。记组内最小指标为 $z_0$。用
$$
\{(v,j)\in W_{z_0}\times\sigma:
 T_{z_0}(v)\restriction f(j)=T\restriction f(j)\}
$$
给整行 $T$ 编码。每个 $j$ 的截面非空，同码即在共尾多处相同，故整行相同。与一列时同理，整表可单射到 $\mathcal P(X_u\times\mathcal P(W_{z_0}\times\sigma))$，组内最小代表序型小于 $\delta$。$f$ 只用来证明序型界。分组和完整等价关系都不依赖 $f$，故仍可在 HOD 中汇总，得到严格小于 $\chi$ 的界。证毕。

## 2　直接将检验并入稳定后的表

固定序数可定义正族 $\mathcal E\subseteq\mathcal D_T$，状态 $s=(n,u)$、右秩 $y\in I$。对 $W\in W_{u,y}$ 令 $B_{s,y,\alpha}(W)$ 为[定理 BC §1](MatchedSuccessors.md)的记录，检验含永真项及两张见证图在各 $V_\xi$ 上的限制。按[定理 BI](FixedTests.md)取 $\theta\le\tau$ 和 $C_i$，另外定义
$$
M(W)=\{(i,R,t)\in\Omega:R[t]\in W\}.
$$
把 $B$ 和 $M$ 用不同标签合并为一行，$B$ 占一个单元素参数集的附加列。即使 $W$ 不可实现也记录 $M(W)$，可实现性始终由 $B$ 的永真项判断。

固定 $s,y$ 时，$M$ 与 $\alpha$ 无关，故直接沿用 BC §2 中的 $K_{s,y}\in U$ 与 $B^*_{s,y}$。它们保证在该集合上的每个 $\beta$ 处，**按原来的 $W$ 逐项**有 $B_{s,y,\beta}(W)=B^*_{s,y}(W)$。固定 $s$ 改变 $y$ 时，按
$$
\mathcal R^*_{s,y}=
\{(l_*W,(B^*_{s,y}(W),M(W))): W\in W_{u,y}\}
$$
相等分组。由[引理 G](../03_辅助/Marginal.md)及秩保护，固定有限多个 $u,y$ 足以逐点固定对应的 $W_{u,y}$，可与有限多个 $C_i$ 共用足够晚的 $Q_j$。故引理 BJ 适用，类数在 HOD 中小于 $\chi$。这里重新划分右秩类，不假设原先的类内已满足附加条件。

## 3　结论

**定理 BK。** 在上述原子情形，删去一个小族后，每条剩余真实序列有无穷多个步骤满足下述结论。设实际极限为 $\alpha$，父项为 $D$，完整后继为 $W$，右秩为 $y$。有序型至少 $\chi$ 的右秩类 $L_s(y)$，对每个 $z\in L_s(y)$ 存在一个 $W'\in W_{u,z}$，满足
$$
\begin{gathered}
l_*W'=D,\qquad
\forall\beta\in K_{s,z}\quad B_{s,z,\beta}(W')=B_{s,y,\alpha}(W),\\
\boxed{W'\cap\mathcal B_*=W\cap\mathcal B_*},\qquad
\boxed{(r_*W')\cap\mathcal B_*=(r_*W)\cap\mathcal B_*}.
\end{gathered}
$$
前 $\alpha$ 个 $z$ 均可取 $\beta=\alpha$。可在这部分按[定理 BG](ParentTrace.md)删去完整后继秩冲突，仍留序型 $\alpha$。只选右秩，不要求同时选取对应的超滤子。

**证明。** 所有短于 $\chi$ 的类之并 $B_s$ 在 HOD 中序型小于 $\chi$。对每个位置 $\xi<\chi$，交所有类中该位置的 $z$ 所对应的 $K_{s,z}$，再对 $\xi$ 取对角交得 $K_s\in U$。均为 HOD 中的操作。由[引理 AR](AtomOracle.md)对状态及下一步可读的 $(s,y)$ 消去例外，使每步有 $\alpha\in K_s\cap K_{s,y}$ 及 $\operatorname{otp}B_s<\alpha$，并保留 $\alpha>h$ 在 HOD 中正则的条件。

若最终每步都在短类之并中，从该步状态沿 $B_s$ 和[定理 J](../01_主线/FixedRanks.md)提供的完整秩列表构造有限路径树，只延伸 $\operatorname{otp}B_s<\alpha$ 的节点。按 [BC §4](MatchedSuccessors.md) 的论证，这棵 HOD 树在 HOD 中大小小于 $\alpha$，其边对应的小于 $\alpha$ 的最小命中下标有共同严格上界，违反实际下标共尾。故有无穷多个长类步骤。

在长类步骤直接以 $(D,(B^*_{s,y}(W),M(W)))$ 查询同类的表，即得一个同时满足两种记录的 $W'$。由 $K_{s,z}$ 展开有界记录，由 BI 展开成员关系。右投影的等式来自 $\mathcal B_*$ 对 $r$ 的逆像封闭。对角交给出前 $\alpha$ 项，BG 的删冲突过程只使用序数可定义的类和 $\alpha$ 的 HOD 正则性。证毕。

**量词。** 任取两项的实际超滤子后，仍可将二者同时放入分离集合的定义中，甚至可以再使用其他有限多个 $\mathcal W_h$ 成员。所得集合已经在这次固定的 $\mathcal B_*$ 中。另一方面，匹配两张图的结论仍是对每个截段存在见证，未把它们合并为一对图。

[下一篇](SeparatorLimits.md)给出对分离集合的逼近限制。
