# 第 49 轮　公共闭点的共尾度与函数商序型有相同的固定条件

2026-12-29　[方向 CL1、CM1、CN1](../work/49_directions.md) · [任意候选的缺口](CandidateBound49.md) · [短行构造](RowQuotient49.md) · [序型与允许求值](QuotientEdge49.md)

## 1　公理、选择及范围

**完整目标下的必要条件。** 用 ZF、含 $j$ 的分离与替代、临界点及带集合参数的纯公式初等性，调用指定层、单个见证、[全部闭无界测度的小编号](AllClubMeasures49.md)、短行构造及允许秩与实际值之间的序同构。不用 AC、DC、可数选择、序数族选择或商截面。下面只在同一个指定层的 $\beta>\kappa$ 分支证明。没有为任意有限片段建立全部输入。

令 $s\le y\in D_0$，$F=E_y$，$\tau=\operatorname{cf}(y)$，$\Lambda=\Lambda_y$。令 $L$ 为[候选上界 §2](CandidateBound49.md)所用的充分高固定极限高度。$e$ 为 $V_L$ 的纯初等自嵌入，固定各 $\eta_n$ 和 $C$。**无需预先假定 $e$ 允许。** 结论是
$$
                 \boxed{\quad e(\tau)=\tau
                        \quad\Longleftrightarrow\quad
                          e(\Lambda)=\Lambda .\quad}                 \tag{1}
$$
若 $e$ 允许，还等价于 $e(y)=y$。这里不声称 $y$ 本身允许。

## 2　一个秩在全部闭无界测度中同时实现

令 $\mathscr B$ 为 $C$ 上所有 $C$ 完备且含全部闭无界集的超滤子。给定一个 $t\in\mathcal O$，有一张**允许**函数表 $G$，其域是 $\mathscr B$，各值为 $C\to C$ 的函数，并满足
$$
 \forall H\in\mathscr B\qquad
             t<\Lambda(H)\ \Longrightarrow\ q_H(G(H))=t.           \tag{2}
$$
确实，$\mathscr B$ 可按一个长度小于 $\delta=\eta^+$ 的序数枚举，故可重排为至多 $\eta$ 行。对每个合格行，秩 $t$ 的等价类由该行及 $t$ 唯一指定。由[短行构造引理 1 及其长度 $\eta$ 版](RowQuotient49.md)取得一张同时实现表，其他行填零函数。这里也可仅对所需的少于 $\eta$ 个共尾度层逐次检验 (2)，全族版本使用了 $\delta$ 不注入 $V_{\eta+1}$。

所以含 $C,t$ 等参数的纯公式“存在满足 (2) 的表”成立。二者都有序数输入表示，$\mathscr B$ 由 $C$ 唯一确定。由[单个见证引理](ClubWitness49.md)可取允许的 $G$。对每个 $H\in\mathscr B$，$H$ 本身有序数输入表示，故 $G(H)$ 都允许。只为固定的一个 $t$ 取得一张表，未给出 $t\mapsto G_t$ 的选取。

## 3　允许候选移动公共闭点时的秩界

若 $e$ 允许且 $e(\tau)>\tau$，则
$$
             y<e(y)<u(y),\qquad
             a(F)<t_*:=q_F(e\restriction C)<\Lambda.               \tag{3}
$$
首个严格不等式来自共尾度的纯定义，第二个由 $e\restriction C$ 允许、$J_y$ 无最大元和 $\sup J_y=u(y)$ 得到。后两项用 $a(F)=q_F(\mathrm{id}_C)$ 和点判据。特别地 $t_*\in\mathcal O$。

对每个 $t\in\mathcal O$，有严格界
$$
                e(t)<\Lambda\quad\Longrightarrow\quad e(t)<t_* ,
                   \qquad (t<L).                                    \tag{4}
$$
为证此界，只为当前 $t$ 使用 (2)。$y$ 是各个允许 $G(H)$ 的闭合点，因而在 $V_L$ 内有
$$
            \forall H\in\mathscr B\qquad G(H)\,''y\subseteq y .
$$
用 $e$ 取像，$e(\mathscr B)=\mathscr B$。由 $F\in\mathscr B$、$y<e(y)$ 得 $e(G)(F)(y)<e(y)$。若 $e(t)<\Lambda$，(2) 取像给出 $q_F(e(G)(F))=e(t)$。$e,G,F$ 均允许，故可用点判据比较 $e(G)(F)$ 与 $e\restriction C$，即得 (4)。特别地，令 $t=t_*$，由序数不减得
$$
                       t_*<\Lambda\le e(t_*) .
$$
因此 $e(\Lambda)>\Lambda$。这个推理不需要 $e$ 的完整低输入序数域包含 $\Lambda$，也没有从 $e(\mathscr B)=\mathscr B$ 推出 $F=e(H)$ 对某个 $H$ 成立。

## 4　去掉候选的允许性

若有任一候选固定 $C,\Lambda$ 却移动 $\tau$，以 $L,\langle\eta_n:n<\omega\rangle,C,\Lambda,\tau$ 为参数断言存在这样的候选。前两个参数为像，$C,\Lambda$ 有序数输入表示，$\tau$ 为小于 $C$ 的正则基数，故 $\tau<s$ 也有序数输入表示。由单个见证引理取得一张允许候选，与第 3 节冲突。这证明 (1) 的反向。本步骤只转移候选的纯集合条件，没有使用含 $y$ 的存在公式。

正向对任一候选直接成立。若 $e(\tau)=\tau$，则 $F$ 与 $e(F)$ 均集中于共尾度 $\tau$ 的层，均含 $e\restriction C$ 的闭合点集。该交中的点全被 $e$ 固定，因为在每点取一条共尾列，使用 $e\,''\tau$ 在 $\tau$ 中共尾即可。于是两测度均含 $e$ 的固定点集。对每个 $A\subseteq C$，$A$ 与 $e(A)$ 在固定点集上一致，又 $A\in F\iff e(A)\in e(F)$，所以 $e(F)=F$。商序型的纯定义给 $e(\Lambda)=\Lambda$。若 $e$ 允许，$y$ 本身在闭合点集上，故还得 $e(y)=y$。反向由固定 $y$ 必固定其共尾度而得。

**限制。** 当 $Q=j(C),\ y=z$，(1) 要求在同一高度固定 $C$ 的候选固定 $\kappa_1$ 当且仅当其固定 $j(C)$。现成的 $k=j(j\restriction V_L)$ 同时移动两者，因而并无矛盾。仅有秩 Berkeley 的有限标记结论也只保证某个临界点在给定上界之下，不能由此指定它恰为 $\kappa_1$。
