# 第 49 轮　任意候选秩段嵌入的缺口上界

2026-12-29　[方向 Z、BA1 至 BD1、BF1](../work/49_directions.md) · [允许见证](ClubWitness49.md) · [复合二分](CompositeClosure49.md) · [整张分量表](CompositeTable49.md)

## 1　公理、范围、结果

**完整理论的必要条件。** 以 $T_{\rm set}^j$ 中的 ZF、含 $j$ 分离与替代、初等性、非平凡性及临界点为原始输入，调用指定层、低秩命中、商序同构、全部闭无界测度的小编号和公共闭集有界性。无 AC、DC、可数选择、序数族选择、商截面。候选 $e$ 是集合嵌入。对它只使用秩段内部的纯初等性及秩段包含的实际集合见证，没有假定任一候选可扩张至整个宇宙。

仍用 $\eta=\sup_n\eta_n$、$\delta=\eta^+$、$s<C=r_\beta<j(M)$、$z=\max D_0$ 和 $\operatorname{otp}(D_0)=\alpha+1$。$Q$ 满足 $p(Q)=C$，$C<Q\le j(C)$。本文的关键结论为
$$
\begin{gathered}
 y\in D_0,\quad \tau=\operatorname{cf}(y),\quad e(C)=C,\quad e(\tau)>\tau\\
 \Longrightarrow\quad \text{有某个 }t<\Lambda_y
             \text{ 不能写为 }e(f)(u)
             \text{，其中 }\operatorname{dom}f<\eta\text{ 为序数}.
\end{gathered} \tag{1}
$$
候选 $e$ 还须满足第 2 节指定的高度与固定条件。这里 (1) 适用于所有满足条件的候选，包括本来不允许的那些。若 $Q=j(C)$，可得在同一高度和固定条件下，所有临界点为 $\kappa$ 的候选的**首个未支撑序数均小于 $C$**。原 $j$ 给出的 $C$ 因而是这些候选的首个未支撑序数之上的首个正则基数的最大值。

## 2　候选和一族小见证

取充分大的、由 $j$ 固定的极限高度 $L$。要求 $V_L$ 正确容纳所用的所有序数界、$C$ 上的全部函数和超滤子、商序型、表示它们的秩函数、所有相关幂集与低秩命中表。具体可先对 $C^C$ 的等价类集合的 Hartogs 数和所用图给出一个集合界，再取远高于该界及所需有限次像的固定极限高度。令候选为满足
$$
 e:V_L\to V_L\text{ 纯初等},\qquad e(\eta_n)=\eta_n\quad(n<\omega)
$$
的集合。因而 $e$ 还固定 $\eta,\delta$。这个定义是带 $L,\langle\eta_n:n<\omega\rangle$ 的纯集合谓词，两个参数都是像。定义 $\mathcal O_e$ 为由 $e(f)(u)$ 给出的序数，其中 $f\in V_L$ 是非零序数 $\nu<\eta$ 上的序数值函数，$u<e(\nu)$。只比较足够低的界，需要时把源表截到相应固定界以下。无须在 $V_L$ 内将 $e$ 当作段内元素。

**小见证族。** 给定有序数输入表示的参数 $p$，若 $\exists x\,\varphi(x,p)$ 为真，则不但有一份允许见证，还存在一个非空的见证集 $T$，它有序数输入表示，且有一份允许的部分满射 $V_{\eta_n}\rightharpoonup T$。特别是 $T$ 的每一项都允许。

确实，写 $p=j(F)(u)$，在源端对每个有效序数输入取最小见证秩的全部见证，按行号做[一次命中](ClubWitness49.md)得到一张表 $S$。取像后只保留行号恰为 $u$ 的输出，取第二分量的全体作为 $T$。$T$ 和相应部分满射均由 $j(S),u$ 唯一确定，因此本身有序数输入表示。任一项通过一个低秩参数取得，但不必仍有序数输入表示。这个区别用于下面的第二次取见证。

## 3　候选处的秩见证

设 $e(C)=C$。给定 $F\in\mathscr B$ 和 $t\in\mathcal O_e\cap\Lambda(F)$，有某个 $n$、$R:V_{\eta_n}\to C^C$、$v\in V_{\eta_n}$ 满足
$$
                           q_F(e(R)(v))=t. \tag{2}
$$
先看 $F$。用[全部闭无界测度 §2–3](AllClubMeasures49.md)的良序按共尾度重排，固定无重复枚举 $d:t_0\to\mathscr B$，其中 $t_0<\delta$。$e(d)$ 枚举同一个 $\mathscr B$。为保证低于 $\eta$ 的序数输入，先用 $|t_0|\le\eta$ 改为 $\eta$ 长的有重复枚举。仍枚举同一集合，且其像在 $e(\eta)=\eta$ 上满。对所需的一个位置缩到某个 $\eta_m$ 即得 $F$ 的 $e$ 序数输入表示。

把这一表示与 $t$ 的表示合并，源秩无效处略过。对每个有效序数输入考虑所有模相应源测度、秩为相应源序数的 $C$ 值函数，取一次低秩命中。相关函数都在 $C^C$ 中，故命中表和所需检验图的秩都在 $V_L$ 内。用 $e$ 转移存在命中的纯集合式，在目标位置取一份表输出，补齐无效输入即得 (2)。此步不要求 $e$ 允许，也没有使用关于 $V_L$ 的外部真值反射。

## 4　移动共尾度的候选必须失去一个秩

固定 $y\in D_0$。此时 $F=E_y\in\mathscr B$，$\tau=\operatorname{cf}(y)<s$，且 $C,F,\tau,\Lambda_y$ 都有序数输入表示。设 (1) 失败，故有至少一个候选
$$
        e(C)=C,\qquad e(\tau)>\tau,\qquad \Lambda_y\subseteq\mathcal O_e .
        \tag{3}
$$
这里使用的是初段包含，尚未把序数 $y$ 当作参数。用第 2 节小见证族，取得非空的 $T$，其中每个候选都满足 (3)，且 $T$ 有序数输入表示，具有一份上述部分满射。

记 $w=u(y)=\sup J_y$。若 $y<z$，则 $w$ 是右邻公共闭点，$\operatorname{cf}(w)\ge\delta$。若 $y=z$，则 $w=C$。对每个 $e\in T$，$y$ 在 $e\restriction C$ 的闭合点集中，因为 $e$ 允许。且 $e(y)>y$，否则它会固定 $\tau$。当 $w<C$ 时无需假定 $e$ 固定 $\operatorname{cf}(w)$。只用 $w$ 是 $e\restriction C$ 的闭合点，即有 $e(y)<w$。当 $w=C$ 时用 $e(C)=C$。故全体 $e(y)$ 属于 $(y,w)$。这些值是某个 $V_{\eta_n}$ 子集的满射像，序型小于 $\eta$，因而
$$
                         \sup_{e\in T}e(y)<w. \tag{4}
$$
这是对一份已经取得的低秩族在一个点处的界，未涉及任意嵌入族的同时选择。

现在按 $\sup J_y=w$ 取一张允许函数 $g:C\to C$，使 $g(y)$ 严格超过 (4) 的左侧，记 $t=q_F(g)$。$t\in\mathcal O\cap\Lambda_y$。由 (2)、(3)，下面这一个存在命题为真，
$$
 \exists e\in T\ \exists n,R,v\quad
 R:V_{\eta_n}\to C^C,\quad v\in V_{\eta_n},\quad q_F(e(R)(v))=t .
 \tag{5}
$$
**第二次**对参数 $T,C,F,t,\langle\eta_n:n<\omega\rangle$ 用[单个见证引理](ClubWitness49.md)。这些参数均有序数输入表示。得到一个允许的元组 $(e,n,R,v)$，特别是 $R$ 本身允许。没有先固定一份任意 $e$ 再把它当作有序数输入的参数使用。

对所有 $a\in V_{\eta_n}$，$R(a)$ 均为允许函数，$y$ 是其闭合点，即 $R(a)\,''y\subseteq y$。把这条对全体 $a$ 的纯公式在 $V_L$ 内用 $e$ 转移，得 $e(R)(v)\,''e(y)\subseteq e(y)$。由 $y<e(y)$，
$$
                      e(R)(v)(y)<e(y)<g(y).
$$
但 $e(R)(v)$ 允许，且与 $g$ 模 $E_y$ 同秩，点判据强制二者在 $y$ 处相等，矛盾。证得 (1)。

同一证明只需 (3) 中所有候选共同覆盖在 $\mathcal O\cap\Lambda_y$ 内共尾的一组秩，并使所取的 $t$ 在该组中。若只知每项分别有某个覆盖族，未必能在取 (4) 的界之前确定一个统一的小族。

## 5　端点栏的最大性

假设 $Q=j(C)$，则 $\operatorname{cf}(z)=\kappa_1$。由 (1) 不存在临界点 $\kappa_1$ 的候选 $e$ 满足 $j(C)\subseteq\mathcal O_e$，因为它会固定 $\beta<\kappa_1$ 及 $C=r_\beta$，并移动 $\kappa_1$。若有一个临界点 $\kappa$ 的候选 $d$ 满足 $C\subseteq\mathcal O_d$，取整句的像，由 $L$ 和指定序列固定，$j(d)$ 就是刚排除的候选。因此
$$
 \boxed{\quad Q=j(C)\quad\Longrightarrow\quad
 \forall d\ \bigl(\operatorname{crit}(d)=\kappa\text{ 且 }d\text{ 为候选}
        \Longrightarrow C\nsubseteq\mathcal O_d\bigr).\quad} \tag{6}
$$
每个这种 $d$ 都有严格小于 $C$ 的最早失去位置 $s_d$，所以其上方首个正则基数不超过 $C$。$J=j\restriction V_L$ 仍是一份候选，$\mathcal O_J\cap C=s$。因此最大值就是 $C$。特别地，$C,\beta$ 可从 $L,\kappa,\langle\eta_n:n<\omega\rangle$ 由纯公式定义。没有证明任意两份见证的 $s_d$ 相等，也没有给出达到最大值的最小嵌入。

若要只谈低秩投影，可把 (6) 读作一个排除端点的**充分条件**。在某个合格固定高度，若找到同临界点且覆盖 $C$ 以下所有序数的另一候选，则端点不可能。此文没有构造这样的候选。

## 6　内部栏的一个严格界

定义
$$
 S=\{c<\kappa_1:\ \exists e\text{ 候选},\
       \operatorname{crit}(e)=c,\quad r_c\subseteq\mathcal O_e\}.
$$
则 $S\in j(U_\kappa)$。先在 $\kappa$ 以下按同一谓词定义 $S^-$，有 $S=j(S^-)$。因 $J$ 满足 $\operatorname{crit}(J)=\kappa$ 且 $R=r_\kappa<s$，$\kappa\in j(S^-)$，故 $S^-\in U_\kappa$。取像得所述结论。$j(U_\kappa)$ 是 $\kappa_1$ 完备均匀超滤子，$S$ 在 $\kappa_1$ 无界。集合 $S$ 的成员均为不可数正则基数，因为候选在足够高秩段初等，任何使其临界点奇异的共尾列或非基数的双射都能在段内直接检验。

若 $\beta<c\in S$ 且 $c\le\alpha$，则 $D_0$ 中第 $c$ 点 $y_c$ 的共尾度正好为 $c$。见证 $e$ 固定 $C$ 并移动 $c$。由 (1)，
$$
                         \Lambda_{y_c}>r_c . \tag{7}
$$
否则由 $r_c\subseteq\mathcal O_e$ 就覆盖了 $\Lambda_{y_c}$ 的全部秩。当 $Q=r_b<j(M)$，$\beta<b<\kappa_1$，有
$$
                  \boxed{\quad \alpha<\min(S\setminus b).\quad} \tag{8}
$$
确实若 $c$ 为右侧最小值且 $c\le\alpha$，则 (7) 给 $\Lambda_{y_c}>r_c\ge Q$，违反共同上界。这里 $S\setminus b$ 包括 $c=b$ 的可能性。该界没有把 $\alpha$ 压到零，也没有排除内部栏。
