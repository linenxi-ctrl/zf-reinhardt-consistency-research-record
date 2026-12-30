# 把可定义的整个轮廓加入匹配记录

[BC](MatchedSuccessors.md) · [BK 与引理 BJ](UniversalTrace.md) · [固定参数](FixedTests.md) · [轮廓下界](ProfileOrbits.md)

在原测度原子分支下，以下结果使用项目的 BI、BJ、BC 和 BK 的计数与删例外论证。这里对右秩**重新分组**。并未给原来事先指定的任意 $W'$ 增加性质。

## 1　哪些图可作为完整检验

对 $R\subseteq V_h$ 和 $t\in V_h$ 定义
$$
R\langle t\rangle=\{x\in V_h:\langle t,x\rangle\in R\},\qquad
\mathcal L=\{R\langle t\rangle:\operatorname{FixPar}(R),\ R\subseteq V_h,\ t\in V_h\}.
$$
把轮廓视为有序对的集合，故它是 $V_h$ 的子集。由 BH，把全部低参数当作变量，即知 $\mathcal L$ 包含任何由有限个固定参数（满足 FixPar）、序数及有限个 $V_h$ 元素唯一定义的图。这里允许整图使用实际的父项、原后继或候选后继作参数。

由 BI，沿用其 $C_i$（$i<\theta\le\tau$），取 $R\in C_i$ 恰可遍历定义所需的全部关系。$\mathcal L$ 的元素无须有序数编号。$\tau=(2^h)^{\mathrm{HOD}}<\chi$ 控制的是列数。

## 2　同时保持整图、截断和集合代数答案

固定状态 $s=(n,u)$、右秩 $y$ 及极限 $\beta$。对后继 $W\in W_{u,y}$ 在原截断行之外记录
$$
J_{s,y,\beta}(W)=\{(i,R,t): i<\theta,\ R\in C_i,\ t\in V_h,\
\exists\mathfrak w\ [v_{\mathfrak w}\in\mathcal E,\ A(v_{\mathfrak w})=\beta,\
s_n=s,\ E_{n+1}=W,\ d_{\mathfrak w}\restriction V_h=R\langle t\rangle]\}.
$$
各项各用一份完整见证。$W$ 的两个投影已经确定父项和右秩。

**第一步，对固定 $s,y$ 使整张新表沿 $\beta$ 稳定。** 这是新记录与 BK 的 $M(W)$ 不同之处，不能直接沿用原来的 $K_{s,y}$。固定 $i$，把全体 $W$ 的第 $i$ 列视为
$$
(W_{u,y}\times C_i)\times V_h
$$
的子集。有限共同固定给出 $\Theta(\mathcal P(W_{u,y}\times C_i))<\delta$，所以 [有界表计数 §1](BoundedProfiles.md) 的证明给出至多 $\tau$ 个最小代表。原 BC 截断行另占一列。各列的代表序号一致 OD，故在 HOD 内按 $\beta$ 编出的向量总数至多 $\tau^{|\theta+1|}<\chi$。这里和下文的指数均在 HOD 中计算。由 $U$ 的完备性，存在测度一集 $K^+_{s,y}$，在其上每个 $W$ 的两种行都稳定。只对最小代表序号的纤维使用 $U$。

**第二步，按 $y$ 比较后继的完整记录。** 把稳定后的 $J^*$、截断行和 BK 的 $M(W)$ 用不同标签合并。按 BJ 比较所有 $(l_*W,\text{合并行})$ 组成的表，最小代表数在 HOD 中小于 $\chi$。所用的列是两份 BI 的列和一列常值虚位，任意有限批仍有共同逐点固定图。再按 BC §3–4 对新类取短类之并、作对角交并用 AR 删去小族。原短类树证明只用类数小于 $\chi$、$J(u,y)$ 的短枚举和实际命中下标共尾，故给出无穷多个新好步骤。

**整图匹配结论。** 在这些步骤上，对每个新长类中的 $z$，有一个后继 $W'$ 保持 BK 的全部结论，且对每个 $\beta\in K^+_{s,z}$，
$$
\boxed{\quad S_{s,y,\alpha}(W)\cap\mathcal L
        =S_{s,z,\beta}(W')\cap\mathcal L.\quad}
$$
这里 $S$ 表示相应格的全部真实轮廓。证明只须用图的任一代码查询 $J$，并反向查询。前 $\alpha$ 个 $z$ 可取 $\beta=\alpha$。因此在这些新格上，凡实际轮廓属于 $\mathcal L$，$(CW_\alpha)$ 就成立。后继 $W'$ 先于整图代码选定。不同代码不要求同一份见证同时实现不同的图。

## 3　从逐段参数秩得到整图检验

对任意 $B\subseteq V_h$ 定义
$$
m_B(\xi)=\min\{\operatorname{rank}(t):t\in V_h,\ B\cap V_\xi\in\mathrm{OD}(t)\}.
$$
秩段满足关系给出定义。$B\cap V_\xi$ 自身秩至多为 $\xi$，故 $m_B(\xi)\le\xi$，且函数单调不减。以下仅需
$$
\sup_{\xi<h}m_B(\xi)<h\quad\Longrightarrow\quad B\in\mathcal L. \tag{3}
$$
不把 [BN](SeparatorLimits.md) 中仅对 $h$ 的子集证明的等式直接套在 $V_h$ 的子集上。

先假设同一个 $t\in V_\eta$ 使每个 $B\cap V_\xi\in\mathrm{OD}(t)$。对每个 $\xi$，列出全部 OD 的 $V_\eta\times V_\xi$ 子关系，按最小有效秩段定义代码排列。每行序型小于 $h$，因为行元素有共同的有界秩。列表按 $\xi$ 一致 OD。取使 $t$ 截面为 $B\cap V_\xi$ 的首列，以 $g(\xi)<h$ 编码行列号。这样的列存在，因为可把定义中的 $t$ 改为变量，保留序数参数。设 $D$ 为实际父超滤子，$Z=g_*D\in\mathcal W_h$，其商良序由拉回得到。用 $R_i$ 表示编号 $i<h$ 的关系，空位填空。则
$$
R^*=\{(v,x)\in V_\eta\times V_h:
                 \{i<h:(v,x)\in R_i\}\in Z\}
$$
由 BH 满足 FixPar。对固定 $x\in V_h$，所有 $\xi>\operatorname{rank}(x)$ 都给出正确答案，故 $R^*\langle t\rangle=B$。此处只把 $Z$ 用作固定参数。

若只知每层有某个 $t_\xi\in V_\eta$，使用 [BO](SeparatorLimits.md) 的参数合并法。$h$ 正则时，若每个 $t$ 的适用层集都有界，取这些层集的上确界便从 $V_\eta$ 的子集满射到一个序型为 $h$ 的无界集，矛盾。$h$ 奇异时取共尾列 $f:\nu\to h$，$\nu<h$。每个 $i<\nu$ 取首个能由某个 $v\in V_\eta$ 定义 $B\cap V_{f(i)}$ 的序数代码，记 $H_i$ 为按该代码得到正确答案的全部 $v$。$\langle H_i:i<\nu\rangle\in V_h$ 是一个低参数。给定它、$i$ 和该单个代码，就能从非空 $H_i$ 上唯一的共同答案恢复该截段。共尾多层足以截短到任一层。两种情况均回到同一参数，证明 (3)。

取任意含尾段的弱正规 $N\in\mathcal W_h$。由弱正规性和单调性，若 $\{\xi:m_B(\xi)<\xi\}\in N$，则左侧的上确界严格小于 $h$。故在第 2 节的新格中，如果某个实际轮廓 $t_0$ **没有**共同见证，那么对每个这样的 $N$ 都有
$$
\{\xi<h:m_{t_0}(\xi)=\xi\}\in N.
$$
这是对图的截段的必要条件。它不保证有此复杂度的目标一定遗漏。即使有共同见证，仍须另外证明能在允许的代数中分离候选，其他正族分支也尚未排除。

## 4　每个真实格都含有整图检验读不到的轮廓

下面用 [轮廓下界 §2–3](ProfileOrbits.md) 的两种作用检验第 2 节的适用范围。结论更强于“未证明所有图都有码”。

**引理。** 给定有限个序数标记和任意预定高度下界，可取足够高的 $V_R$ 及一张固定全部标记和 $h,\delta$ 的自嵌入 $p$，临界点小于 $\delta$，使
$$
p\restriction h\notin\mathrm{OD}(V_h).
$$
这里 $p\restriction h$ 仅指序数作用。

先在 HOD 中为每个 $\delta<\theta<h$ 的 HOD 正则基数统一选取轮廓下界 §3 中的平稳分割。通过反射和标记确保整张表固定。取足够高的 $j$ 不动极限 $\Gamma$，考虑充分晚的 $p_i=Q_i\restriction V_R$，使其固定全部预定标记及表。每个这样的 $\theta$ 最终被固定。又 $\operatorname{cf}^V(h)>\omega$，否则对一份实际见证的 $d$ 搬运 $h$ 的可数共尾列，得到 $d(h)>h$ 的共尾列全部落在 $h$ 以下。故有一个 $p_i$ 固定无界多个这样的 $\theta$，否则可数多个上界给出共同界。取它为 $p$。

若 $p\restriction h$ 可由 $t\in V_\eta$ 和序数定义，取上面被固定的 $\theta>\Theta(V_\eta)$。对每个 $a<\theta$，把定义中的 $t$ 变为 $v\in V_\eta$，收集能定义出唯一函数且在 $a$ 处取值小于 $\theta$ 的全部可能值 $Y_a$。这是由序数参数统一定义的序数集，序型小于 $\Theta(V_\eta)$。在 HOD 中由 $\theta$ 正则性知 $g(a)=\sup Y_a<\theta$。这给出 HOD 中逐点控制 $p\restriction\theta$ 的函数，与固定该平稳分割的自嵌入必须移动其临界点分量矛盾，证明见轮廓下界 §3 的闭点论证。

**定理。** 每份实际见证均有另一份见证（允许与原见证相同），保持整列 $E_m$、整张 $\Phi$、源高度和预先指定的有限个轮廓序数值，而其轮廓的序数作用不属于 $\mathrm{OD}(V_h)$，因此轮廓不属于 $\mathcal L$。

若原轮廓 $t$ 的序数作用已经满足结论，取原见证。否则把 $t\restriction h$ 的图用序数配对编码成 $h$ 的子集，该集合属于 $\mathcal B_*$。在上面引理的标记内加入两图源高度、指定的有限输出、足以保证正确计算 $\mathcal B_*$ 的反射高度和配对运算参数。于是 $p(t)\restriction h$ 的编码仍在 $\mathcal B_*$。对 $t_2=p\circ t$ 使用轮廓下界 §2 的复合见证，保持所列数据。若 $t_2\restriction h$ 也有 $\mathcal B_*$ 编码，式 (1) 给出
$$
p(a)=\text{唯一的 }x<h\text{ 使 }p(t)(x)=t_2(a).
$$
由 BH 和 [BN](SeparatorLimits.md) 得 $p\restriction h\in\mathrm{OD}(V_h)$，矛盾。最后，任何 $\mathcal L$ 中的图，其序数作用的配对编码都在 $\mathcal B_*$，这只用 BH 将低参数改写为变量。

**对多个候选的推论。** 任意有限多个这样的格如果有一张共同轮廓，就有一张共同的 $\mathcal L$ 外轮廓。只需在选 $p$ 之前加入有限多份见证的源高度，再同时后复合。其公共轮廓集合也能满射到 $h$，因为它整体满足 FixPar，且轮廓下界 §2 的后复合同时保留每一份见证，§3–4 原样适用。

这一区分影响后续反证目标。对某条真实序列，若只需要找到一份可用见证，可以继续研究其有无 $\mathcal L$ 内实现。若要求对每份给定见证证明 $(CW_\alpha)$，则仅检验 $\mathcal L$ 内整图一定会漏掉需要处理的轮廓。此处没有证明这些轮廓在另一格中缺失。
