# 同一批右秩可以通过所有有界截段的延伸检验

[第十轮主文](AtomOracle.md) · [具体父项的分叉](AtomBranches.md) · [项目索引](../README.md)

仍取测度原子 $T$、HOD 正规测度 $U$ 和序数可定义正族 $\mathcal E\subseteq\mathcal D_T$。本篇加强定理 AY。目的在于把实际见证的有界信息加入分支计数。证明只对**已经给定的一致公式**进行，不使用全宇宙的真值谓词。

## 1　整张有界真值表有多少种变化

固定状态 $s=(n,u)$。若 $P_z\subseteq X_u\times V_h$ 是由序数参数一致定义的族，$z$ 遍历一个序数集，则不同 $P_z$ 的最小代表指标组成一个 HOD 大小不超过 $(2^h)^{\mathrm{HOD}}$ 的序数集。

**证明。** 对每个 $\xi<h$ 考虑 $P_z\cap(X_u\times V_\xi)$。选取一张足够高的 $Q_i$ 固定 $h,u,\xi$。它逐点固定 $X_u$，但临界点不能预设超过 $\xi$，所以不能假设它逐点固定 $V_\xi$。按如下两步处理。

第一步，对每个 $z$ 把该截段视作函数
$$
t\longmapsto B_z(t)=\{D\in X_u:(D,t)\in P_z\}\quad(t\in V_\xi).
$$
对任意固定 $t$，可能的 $B_z(t)$ 按首次出现顺序的序型小于 $\delta$，由[引理 AT](AtomOracle.md)对 $\mathcal P(X_u)$ 的结论得出。这里 $t$ 不必可定义，因为 AT 对任意部分满射有效。令 $i_z(t)<\delta$ 为 $B_z(t)$ 的序号。对固定 $\xi$，$i_z$ 是 $V_\xi$ 到 $\delta$ 的函数。不同截段恰好对应不同 $i_z$。

第二步，所有此类函数的秩有共同界小于 $h$，因为 $\delta,\xi<h$ 且 $h$ 封闭。故按首次出现列出的不同截段的序型小于 $h$，否则用函数到其序号的逆编码会从有界秩集合的子集满射到 $h$。记第 $z$ 张表在第 $\xi$ 层的截段序号为 $c_z(\xi)<h$。函数 $c_z:h\to h$ 是序数可定义的。两个函数相同当且仅当所有截段相同，亦即 $P_z$ 相同。对最小代表指标的映射 $z\mapsto c_z$ 属于 HOD。于是代表数不超过 HOD 中 $|{}^hh|=2^h$。证毕。

这里仅用 $Q_i$ 通过引理 AT 保证固定秩层的幂集不能映满 $\delta$，没有对所有 $t$ 选择一族高处图。

**为什么这个界严格小于 $\chi$。** 在 HOD 中，若有单射 $f:\chi\to\mathcal P(h)$，对每个 $i<h$ 由测度决定 $i\in f(\alpha)$ 的真假。交这 $h$ 个测度一集后，$f$ 在测度一集上常值，矛盾。所以 $(2^h)^{\mathrm{HOD}}<\chi$。这一论证无需额外的基数算术假设。

## 2　纳入真实见证

取任意预先指定的、由序数参数统一定义的检验 $\psi(t,\mathfrak w)$，其中 $\mathfrak w$ 表示一份完整的两图见证，含其生成的序列，$t\in V_h$。允许用标签合并多项检验。要求存在一个空要求，任何见证都通过。对给定的状态、右秩及极限，定义
$$
P_{s,y}(\alpha)=\{(D,t)\in X_u\times V_h:
\exists\mathfrak w\ [\,v_{\mathfrak w}\in\mathcal E,\ A(v_{\mathfrak w})=\alpha,\
s_n=s,\ w_n=y,\ E_n=D,\ \psi(t,\mathfrak w)\,]\}.
$$
所有条件由同一份完整见证实现。每张表本身是集合，不需要把所有见证收成集合。

按第 1 节对 $\alpha<\chi$ 分组，各最小代表标签构成的集合在 HOD 中大小小于 $\chi$。照[定理 AU](AtomOracle.md)得唯一的共同表 $P^*_{s,y}$，使
$$
K_{s,y}=\{\alpha<\chi:P_{s,y}(\alpha)=P^*_{s,y}\}\in U .
$$
这次同时保存了所有 $D$ 和所有 $t$ 的真值。再对 $y\in I$ 用第 1 节，将相同的 $P^*_{s,y}$ 分为一类。各类由其最小右秩标记，类标记的集合在 HOD 中大小小于 $\chi$。记 $L_s(y)$ 为 $y$ 所在的类，它是序数可定义的序数集。

## 3　同时控制当前极限和整个候选列表

对每个 $s$，令 $B_s$ 为所有序型小于 $\chi$ 的类的并。因为类数少于 $\chi$，由 HOD 正则性得 $\operatorname{otp}B_s<\chi$。这次短表只依赖状态，不再依赖实际极限或父项。

对每个类 $L$ 及 $\xi<\chi$，若第 $\xi$ 项 $y=L[\xi]$ 存在，则使用测度一集 $K_{s,y}$。不存在时使用 $\chi$。先对每个固定的 $\xi$ 交所有类的集合，再对 $\xi<\chi$ 取对角交。所得 $K_s\in U$，且
$$
\alpha\in K_s,\quad \xi<\alpha,\quad y=L[\xi]
\quad\Longrightarrow\quad P_{s,y}(\alpha)=P^*_{s,y}.
$$
这里的集合序列由序数参数一致定义，属于 HOD。没有对全体 $\chi$ 项直接取普通交。

**定理 AZ。** 删去一个小族后，每条剩余序列 $v$ 都有无穷多个 $n$，使在 $s=s_n(v)$、$\alpha=A(v)$、$y=w_n(v)$ 处
$$
\boxed{\quad
\operatorname{otp}L_s(y)\ge\chi,\qquad
\forall \xi<\alpha\quad
P_{s,L_s(y)[\xi]}(\alpha)=P_{s,y}(\alpha).
\quad} \tag{4}
$$

证明。由[引理 AR](AtomOracle.md)，可同时要求在每个实际步骤 $\alpha\in K_s\cap K_{s,y}$。还可要求 $\operatorname{otp} B_s<\alpha$，因为对每个固定 $s$ 而言，超过该长度的尾段在 $U$ 中。要求 $\alpha$ 在 HOD 中不可数正则且大于 $h$。以上只删去一个小族。

若从某步起 $w_n\in B_{s_n}$，照[定理 AW](AtomBranches.md)从该步状态造树，此次在每个可能状态 $s'$ 只保留 $B_{s'}$ 的前 $\min(\alpha,\operatorname{otp} B_{s'})$ 项，并在 $\operatorname{otp}B_{s'}\ge\alpha$ 时直接不予延伸。实际经过的状态均满足严格长度界，故真实尾列保留。用 $J(u,y)$ 枚举下一完整秩，树在 HOD 中大小小于 $\alpha$，给实际命中下标一个小于 $\alpha$ 的界，矛盾。故无穷多步 $w_n\notin B_{s_n}$。这些步骤所在类的序型至少 $\chi$，而 $\alpha\in K_s\cap K_{s,y}$ 保证 (4) 中两个实际表都等于同一张共同表。证毕。

## 4　让检验读取两张嵌入在 $V_h$ 以下的全部有界截段

对 $t$ 使用下面的要求。它编码 $\xi<h$ 和两张限制图，要求见证中 $d\restriction V_\xi$、$e\restriction V_\xi$ 与所给图一致。真实见证都能给出这样的 $t\in V_h$，因为 $d(\xi)=e(\xi)<h$，限制图的秩有界于 $h$ 以下。若希望一次读取有限多个截段，可把它们一起编码。还可加入其他预先指定的有界要求。

在定理 AZ 的任一好步骤，固定实现 $v$ 的任何一份见证 $\mathfrak w$，记其 $E_n=D$。则同一列长度为 $\alpha$ 的不同候选右秩 $y_\nu=L_s(y)[\nu]$ 满足
$$
\forall\nu<\alpha\ \forall\xi<h\ \exists\mathfrak w'\quad
\begin{cases}
v_{\mathfrak w'}\in\mathcal E,\quad A(v_{\mathfrak w'})=\alpha,\\
E_n'=D,\quad w_n'=y_\nu,\\
d'\restriction V_\xi=d\restriction V_\xi,\quad
e'\restriction V_\xi=e\restriction V_\xi.
\end{cases}
$$
每一份 $\mathfrak w'$ 都生成整条真实序列。相同 $E_n$ 还固定此前所有超滤子。列表对 $\xi$ 和 $\mathfrak w$ 都相同，见证 $\mathfrak w'$ 可以变化。因 (4) 是表相等，相反方向的有界延伸检验也成立。

**不能交换的量词。** 尚未获得 $\forall\nu<\alpha\ \exists\mathfrak w'\ \forall\xi<h$。整张 $d\restriction V_h$ 可能不在 $V_h$ 中。也不能由所有截段分别可延伸，直接推断它们组成的极限图连同高处参数可以实现同一条递归。这正是下一步检验同一低处限制能否持续延伸时的缺口。


## 5　独立复核，固定极限时无需测度

令 $\tau=(2^h)^{\mathrm{HOD}}$。设 $\alpha>\tau$ 且在 HOD 中正则。对任一固定的实际序列 $v\in\mathcal E$ 且 $A(v)=\alpha$，不需要先删去例外族，就有无穷多个位置满足
$$
\operatorname{otp}\{z\in I:P_{s_n,z}(\alpha)=P_{s_n,w_n}(\alpha)\}\ge\alpha.
$$

证明。固定 $\alpha$ 直接按实际表 $P_{s,y}(\alpha)$ 分类。第 1 节表明类数在 HOD 中至多 $\tau<\alpha$。各类由序数参数定义，故所有长度小于 $\alpha$ 的类之并在 HOD 中长度仍小于 $\alpha$。若真实序列从某一步起都落在对应的短类中，从那一步开始按短类之并和 $J(u,y)$ 造树，重复定理 AW 的界估计即得矛盾。证毕。

因此只要固定极限满足上述条件，第 4 节的截段结论对这条序列成立，列表现在可以依赖 $\alpha$。这同样适用于没有原子而仍有上述高正则极限的情形。若有原子，则 $U$ 几乎所有 $\alpha$ 满足条件，因 $\tau<\chi$，且 $U$ 集中在 HOD 中正则的点上。定理 AZ 额外给出由 $s,y$ 决定、独立于 $\alpha$ 的长度至少 $\chi$ 的表，允许沿测度一的极限集合比较。

## 6　完整低限制为何还难以放入同一张表

若能对固定 $s$ 用某个 $t\in V_h$ 唯一编码每个可能的整张低限制，即有一个预先给定的序数可定义部分函数 $G$ 使见证 $\mathfrak w$ 的限制满足
$$
d\restriction V_h=G(s,E_n,t),
$$
则在第 4 节直接加入“整张低限制等于 $G(s,E_n,t)$”这个检验，便能得到保留整张限制的分叉，前提是实际见证确有这样的代码。更弱地，若某个截段对当前候选中的延长图已有唯一性，则在相应位置上第 4 节也能保留完整限制。

相反，只要某个预先指定的低参数检验会唯一决定右秩，或者只允许序型小于 $\alpha$ 的右秩集，它在第 4 节这些无穷多个位置上就不能由实际见证通过。要利用此结论反证，需要从两张图本身推导这种检验对每条真实序列的所有充分晚步骤都可用。单独证明一个特定步骤可以限制分支还不够。


## 7　能否让右投影超滤子本身保持不变

**后续进展。** [第十一轮](CofinalityMerge.md)对小共尾度另作编码，通过重新分类在[定理 BC](MatchedSuccessors.md)中绕开了下述额外假设。下文保留原来的充分条件。

这里检验另一种较弱的合并。固定一个候选右秩 $z$ 后，希望把各截段的不同见证统一到同一个右投影超滤子 $P'$，不要求两张嵌入也统一。下面的充分条件是额外条件，未证明对所有候选自动成立。

设 $W=X_z$，$\nu=\operatorname{cf}^V h$。若 $\Theta(W)\le\nu$，则任何递减非空族 $(W_\xi:\xi<h)$，其中 $W_\xi\subseteq W$，都有非空交。否则对每个 $P'\in W$ 取它首次出局的指标。由于每层非空，这些指标在 $h$ 中无界。它们的序型至少为 $\nu$，故 $W$ 的某个子集满射到 $\nu$，矛盾。此处不需要各层在 HOD 中。

取第 4 节的同一真实见证、同一个候选 $z$、同一个父项和极限。令 $W_\xi$ 收集保持两图 $V_\xi$ 限制的完整见证所实现的右投影超滤子，要求右秩为 $z$。各层非空且递减。因此只要 $\Theta(X_z)\le\operatorname{cf}^V h$，就有
$$
\exists P'\in X_z\ \forall\xi<h\ \exists\mathfrak w'
\quad\text{第 4 节各项成立，而且 }\ r_*E'_{n+1}=P'.
$$
甚至可以固定下一项超滤子 $E'_{n+1}$。这次把 $W$ 换成所有两边投影秩是 $u_n,z$ 的联合超滤子，并对这个 $W$ 要求同样的界。由[第五轮第 6 节](../01_主线/FixedRanks.md)，两种 $W$ 都有 $\Theta(W)<\delta$。故 $\operatorname{cf}^V h\ge\delta$ 是对这两种合并都足够的附加条件。

还可得到一个区分右秩的检验。预先指定一个序数可定义的部分函数 $t\mapsto B_t\subseteq h$，$t\in V_h$。在第 4 节的截段要求里，再加入对所有 $t\in V_\xi$ 的成员关系答案，作为一个 $V_\xi$ 子集编码在 $V_h$ 内。要求候选右投影在这一层给出相同答案。若上述右投影合并条件成立，则同一个 $P'$ 与原右投影 $P$ 对所有有定义的 $B_t$ 都给出相同答案。若 $z\ne w_n$，二者的秩不同。因而任何这样的预先指定检验，若能区分全部不同秩的真实右投影，就会与该合并条件和定理 AZ 同时冲突。

**尚未证明** $\operatorname{cf}^V h\ge\delta$，也没有证明能由上述低参数族区分不同秩。即便固定 $E'_{n+1}$ 成功，$\mathfrak w'$ 仍可随 $\xi$ 改变。

