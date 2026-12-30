# 第五轮　有限参数强制固定的序数与临界点

[项目索引](../README.md) · [原始递归](AdaptiveCover.md) · [两个投影](../03_辅助/Marginal.md) · [统一函数商](LimitOrder.md)

仍在 $\mathsf{ZF}(j)$ 中，允许含 $j$ 的分离和替代，初等性只针对纯集合语言。以下依赖[上游引理 3](../../large-cardinal-research/berkeley/No-Berkeley.md)的比较秩保护及第三轮的两图构造。本篇给出条件推导，尚未得出不一致。

## 1　共同固定的序数只有短短一列

沿用 $\delta=\sup_i j^i(\operatorname{crit}(j))$ 和封闭高度 $h>\delta$。写 $H=H(h)=\operatorname{ran}\rho_h$。它是序数且 $H\ge h$，因为所有主超滤子按底点严格递增。每个 $D\in\mathcal W_h$ 的商长 $o(D)\le H$，由[定理 D](Fibre.md)把 $o(D)$ 保序嵌入 $H$ 即得。

预先固定足够大的极限序数 $R$ 和有限序数元组 $a$，各项小于 $R$。要求 $R$ 超过 $h+\omega,H+\omega$，且包含秩、商、投影及下文在 $V_h$ 上的测试计算并留有余量。取 $\gamma<\delta$，有限 $B\subset h$。对有限 $A\subset H$，令 $\mathcal P(A)$ 为所有满足下列条件的初等自嵌入 $p$ 的集合：

* 定义域和靶均为 $V_R$，$\gamma<\operatorname{crit}(p)<\delta$。
* $p$ 固定 $\delta,h$ 和 $a,B,A$ 的每一项。

定义
$$
C(A)=\{\xi<H:\forall p\in\mathcal P(A)\ p(\xi)=\xi\}.
$$
未标出的参数 $R,a,\gamma,B$ 一律保持相同。$C$ 保序，包含输入。若有限 $A'\subseteq C(A)$，则 $\mathcal P(A)\subseteq\mathcal P(A')$，故 $C(A')\subseteq C(A)$。整套定义可以在 $V_{R+\omega}$ 内计算，包括 $V_R$ 的满足关系。具体可把有限赋值编码成有限元组，元素秩有界于 $R$，满足关系及其按公式复杂度的递归只需在 $R$ 上再留有限层。

**引理 1。** 若 $q:V_{R+\omega}\to V_{R+\omega}$ 初等，固定 $R$，且 $q\restriction V_R\in\mathcal P(A)$，则
$$
\operatorname{otp} C(A)<\operatorname{crit}(q).
$$
特别地对每个有限 $A$ 都有 $\operatorname{otp} C(A)<\delta$。

证明。$q$ 固定定义参数，包括低于其临界点的 $\gamma$，因而固定集合 $C(A)$。同时它的限制逐点固定这个集合。设 $c=\operatorname{crit}(q)$，$\theta=\operatorname{otp} C(A)$，$f:\theta\to C(A)$ 是递增枚举。$q$ 固定 $\theta,f$。若 $\theta>c$，则 $f(c)=q(f(c))=f(q(c))$，违反单射性。若 $\theta=c$，则 $q(c)=c$，亦矛盾。这里需用高一层的 $q$ 来保证集合本身固定。

最后取充分高的 $j$ 不动极限 $\Gamma$。由[第二轮 §§2、5](TestChain.md)，$Q_i=j^i(j\restriction V_\Gamma)$ 最终固定每个给定序数，临界点趋于 $\delta$。选一项固定全部有限标记和 $R,h,\delta$，临界点超过 $\gamma$，再限制到 $V_{R+\omega}$ 即可。证毕。

## 2　对原递归把这个长度夹在相邻的两个临界点之间

取[第三轮 §3](AdaptiveCover.md)为同一 $R,a$ 构造的两张嵌入 $d,e$。用 $z$ 打包 $R,a$，$k=d(h)<L=e(h)$，$b_0=\pi(k,d(z))$，$E_n=\{X\subseteq h:b_n\in e(X)\}$，$u_n=\rho_h(E_n)$，$b_{n+1}=\pi(b_n,d(u_n))$。后继规则保持原样。令 $P_n=r_*E_{n+1}$，$w_n=\rho_h(P_n)$。

对同一组 $\gamma,B$，令 $Z_m$ 为 $V_h$ 的初等自嵌入 $t$ 中固定 $\delta$ 和 $B$ 各项、临界点在 $(\gamma,\delta)$、且满足
$$
\forall i<m\quad F_t=\{\xi<h:t(\xi)=\xi\}\in E_i
$$
的全体。记 $\mu_m=\min\{\operatorname{crit}(t):t\in Z_m\}$。由第三轮尾交论证，所有 $Z_m$ 非空。设
$$
C_n=C(\{u_n\}),\qquad
c_n=\min\{\operatorname{crit}(p):p\in\mathcal P(\{u_n\})\},\qquad
\theta_n=\operatorname{otp} C_n .
$$

**定理 I。** 对每个 $n<\omega$ 和每一组有限低标记 $B$、下界 $\gamma<\delta$，都有
$$
\boxed{\qquad \mu_{n+1}<c_n\le\theta_n<\mu_{n+2}<\delta .\qquad} \tag{I}
$$
并且 $c_n=\min(H\setminus C_n)$。因此 $C_n$ 严格递增，连序型也严格递增。

**左端。** 若 $p\in\mathcal P(\{u_n\})$，秩保护给 $p(E_n)=E_n$。反复取左投影得 $p(E_i)=E_i$ 对所有 $i\le n$ 成立。对每个固定的超滤子用[对角论证](TestChain.md)，得 $p\restriction V_h\in Z_{n+1}$。所以 $\operatorname{crit}(p)\ge\mu_{n+1}$。又 $p$ 固定定义 $Z_{n+1}$ 的所有参数，连同 $\gamma$ 和有限前缀，因此固定 $\mu_{n+1}$。这排除了等号。所有小于 $c_n$ 的序数均被逐点固定，而达到最小值的图移动 $c_n$ 本身，故 $c_n$ 是首个缺口，$c_n\le\theta_n$。

**右端。** 取达到 $\mu_{n+2}$ 的 $t\in Z_{n+2}$。$e(t)$ 固定 $b_{n+1}$，解码得它固定 $k,d(R),d(a)$ 以及 $d(u_n)$。由 $d,e$ 在 $V_h$ 上相同，$e(t)$ 也固定 $d[B]$ 中的每个点、$d(\gamma)$ 和 $\delta$，临界点正是 $e(\mu_{n+2})=d(\mu_{n+2})$。限制到 $V_{d(R)+\omega}$ 后沿 $d$ 拉回**存在断言**，得到
$$
q:V_{R+\omega}\to V_{R+\omega},\quad q(R)=R,\quad
q\restriction V_R\in\mathcal P(\{u_n\}),\quad
\operatorname{crit}(q)=\mu_{n+2}.
$$
这是第三轮可移动性证明保留临界点等式的一步。限制图本身和满足检验均在 $d$ 的靶内，选择两图时给 $R+\omega\cdot3$ 留足余量即可。引理 1 给所需严格上界。

由左投影得 $C_n\subseteq C_{n+1}$，再用 $\theta_n<\mu_{n+2}<c_{n+1}\le\theta_{n+1}$ 得严格性。特别地 $\mu_{n+2}$ 是 $C_{n+1}$ 中一个显式的新点，因上述 $q$ 移动它。证毕。

**能推出的共尾性。** 固定 $\gamma,B$ 后，$\sup_n\mu_n=\sup_n c_n=\sup_n\theta_n\le\delta$。没有证明这个共同上确界等于 $\delta$。而且 $\theta_n$ 控制的是枚举长度，$C_n$ 中完全可以有大于 $\delta$ 的点。


## 3　给定两边的秩，完整秩只剩少于 $\delta$ 个位置

对 $\alpha,\beta,\eta<H$ 令
$$
\begin{aligned}
J(\alpha,\beta)&=\{\rho_h(W):W\in\mathcal W_h,\
\rho_h(l_*W)=\alpha,\ \rho_h(r_*W)=\beta\},\\
M(\eta)&=\{\rho_h(r_*W):W\in\mathcal W_h,\ \rho_h(W)=\eta\},\\
T(\alpha,\beta)&=\{[q]_D:D\in\mathcal W_h,\ \rho_h(D)=\alpha,\
q:h\to h,\ \rho_h(q_*D)=\beta\}.
\end{aligned}
$$

**定理 J。** 以上三个集合的序型分别严格小于 $\delta$。允许同时改变所有超滤子，$J,M$ 都无需恢复假设。

证明。由[引理 G](../03_辅助/Marginal.md)，$J(\alpha,\beta)\subseteq C(\{\alpha,\beta\})$，$M(\eta)\subseteq C(\{\eta\})$。若 $[q]_D\in T(\alpha,\beta)$，置 $W=(i\mapsto\pi(i,q(i)))_*D$。任何固定 $\alpha,\beta$ 的图固定 $W$，因 $W$ 的两个投影是 $D,q_*D$。由[定理 D](Fibre.md)的保序同构有 $[q]_D=[r]_W$，从而也固定此位置。即 $T(\alpha,\beta)\subseteq C(\{\alpha,\beta\})$。由引理 1 完成。注意并未断言图固定函数 $q$。

**沿真实序列的精确关系。** 每一步有
$$
C_{n+1}=C(\{u_n,w_n\})=C(\{u_0,w_0,\ldots,w_n\}).
$$
若可恢复，写 $x_n=[r]_{E_{n+1}}$，则还有
$$
C_{n+1}=C(\{u_n,x_n\}).
$$
前两式由引理 G 逐图给出。最后一式由 $E_n$ 和 $x_n$ 唯一确定截面超滤子，反向由投影与商序号可定义。若不可恢复，$x_n$ 在新商中，以上截面论证失效。

于是 $w_n\notin C_n$，可恢复时还有 $x_n\notin C_n$，否则违反定理 I 的严格增长。这些结论对每种有限 $B$ 同时成立。更具体地，给定真实的 $u_n,w_n$ 后，$J(u_n,w_n)$ 及 $T(u_n,w_n)$ 的序型均至多 $\theta_{n+1}<\mu_{n+3}$，因为整个集合都包含于 $C_{n+1}$。

## 4　把任意整段超滤子输入换成最后一个秩

这里给出一个全宇宙版本，它不需要给预测器预先指定 $R$。记 $\mathcal V_n$ 为所有长度 $n+1$、满足 $l_*D_{i+1}=D_i$ 的 $\mathcal W_h$ 元组 $v$，记 $u(v)=\rho_h(D_n)$。允许 $n$ 变化。

**定理 K（预测器消去超滤子参数）。** 设 $G(v,x)$ 是序数可定义的部分函数，$v\in\mathcal V_n$，$x\in V_h$，输出为序数。存在一个序数可定义的部分函数 $g(n,\alpha,i)$，$i<h$，满足
$$
\boxed{\quad \operatorname{ran}_{i<h}g(n,\alpha,i)
=\bigcup_{v\in\mathcal V_n,\ u(v)=\alpha}
\operatorname{ran}_{x\in V_h}G(v,x).\quad} \tag{K}
$$
记号中只收集有定义的值。若只想对某个序数可定义的前缀族求并，先将 $G$ 限制到该族。无须选出每个秩的代表超滤子。

**证明。** 先按[分支篇 §1](../03_辅助/Branching.md)把 $G$ 换成 $G'(v,i)$，$i<h$。具体地，列出 $x\in V_\xi$ 时的输出集合，按 $\zeta$ 取第 $\zeta$ 项。每层序型小于 $h$，否则由 $V_\xi$ 的子集满射到 $h$。把 $\xi,\zeta$ 打包即可，这一步对 $v$ 一致。

现在固定 $n,\alpha,i$，作序数集
$$
Y=\{G'(v,i): v\in\mathcal V_n,\ u(v)=\alpha,\ G'(v,i)\downarrow\}.
$$
断言 $\operatorname{otp}Y<\delta$。由纯 ZF 反射，取足够高的 $V_\tau$，正确计算整个集合函数 $G'$、$\mathcal V_n$、比较秩及 $Y$，并包含其枚举。再取更高的 $j$ 不动极限 $\Gamma$，选一张 $Q_s$ 固定 $\tau$、定义参数及 $h,\delta,\alpha,i$。限制到 $V_\tau$。这张图固定 $Y$，也固定每个参与计算的 $v$，因为固定 $\alpha$ 即固定每一个相应的 $D_n$，其他分量从左投影读出。于是每个有定义的 $G'(v,i)$ 都固定。按引理 1 的枚举论证，$\operatorname{otp}Y<\operatorname{crit}(Q_s)<\delta$。对不同的 $i$ 可以使用不同的图，无须统一的反射高度或图序列作为 $g$ 的参数。

最后用 $h$ 中一个序数编码 $i$ 和 $\zeta<\delta$，输出相应 $Y$ 的第 $\zeta$ 项。$Y$ 的定义只用原规则、序数参数和 $n,\alpha,i$，两边值域逐项相等。证毕。

**推论。** 在序数可定义的实际序列族上，寻找一个每条序列至少命中一次的统一预测器，以下三种做法等价。空前缀一律预测 $u_0$，非空前缀处允许 $h$ 个输入。

1. 读取整个超滤子前缀，预测 $u_{n+1}$。
2. 只读取 $n,u_n$，预测 $u_{n+1}$。
3. 只读取 $n,u_n$，预测 $w_n$。

由 (K) 得第一种推出第二种，反向直接。把第二种的每个候选 $\eta$ 换成 $M(\eta)$，把第三种的每个候选 $\beta$ 换成 $J(u_n,\beta)$，用小于 $\delta$ 的附加序号展开即可。无效候选略去。若希望只输出实际可能值，可与相应的序数可定义值域取交。这里保留了原先的命中保证，换成较少参数后可能新增命中。

## 5　这对分支上界意味着什么

对任意序数可定义的前缀族 $\mathcal A\subseteq\mathcal V_n$ 和统一由 $v$、序数参数定义的序数集 $S(v)$，令
$$
S_\alpha=\bigcup_{v\in\mathcal A,\ u(v)=\alpha} S(v).
$$
若对相应的每个 $v$ 都存在从 $V_h$ 到 $S(v)$ 的、用 $v$ 及序数参数定义的部分满射，则 $S_\alpha$ 有序数可定义的 $h$ 上部分满射。先按[分支篇 §1](../03_辅助/Branching.md)取每个 $v$ 的首个有效定义代码，再应用 (K)。反向只需按 $S(v)$ 过滤。因此这两种覆盖检验等价，分别对每个固定的 $\alpha$ 成立。若所有 $v$ 都满足 $\operatorname{otp} S(v)<(h^+)^{\mathrm{HOD}}$，上述前提自动成立。

**缺口。** 定理 J 允许把一个右秩展开成一小列完整秩。定理 K 消除了前缀中不由最后一个秩直接表示的输入。两者都没有限制在固定 $n,u_n$ 后可出现多少个不同的 $w_n$。[定理 H](../03_辅助/Marginal.md)已经在一个子族上给出很大的下界。要继续走覆盖反证，仍须利用同一对 $d,e$ 同时实现无穷多步的要求。


## 6　补充核查，固定一个秩的超滤子族本身有多大

设 $X_\alpha=\{D\in\mathcal W_h:\rho_h(D)=\alpha\}$，$\Theta(X)$ 为不能从 $X$ 的子集满射到的最小序数。这个界在 ZF 中存在，例如任一这样的满射都给出从目标序数到 $\mathcal P(X)$ 的单射。事实上
$$
\Theta(X_\alpha)<\delta.
$$
这里不要求编码、预良序或满射可定义。

证明。选一次足够高的 $j$ 不动极限 $\Gamma$，包含 $X_\alpha$ 上的所有二元关系、它们的预良序长度与相应商序号函数，并超过 $\Theta(X_\alpha)+\omega$。取固定 $\alpha,h$ 的一张 $Q_i$。由秩保护，它固定 $X_\alpha$ 并逐点固定其中每个对象。故 $X_\alpha^2$ 的每个子集都固定，理由是底集本身与每个有序对均固定。对任一 $X_\alpha$ 子集上的预良序，取唯一的商序号函数。此函数和它的定义域都固定，于是其值域中每个序数固定。特别地，不能从该族的子集满射到 $\kappa_i+1$，否则按满射值排序就会固定 $\kappa_i$。所以 $\Theta(X_\alpha)\le\kappa_i+1<\delta$。

同理，把 $X_\alpha$ 换为具有给定两个投影秩的全部联合超滤子也成立。这个结论并未给出超滤子本身的良序。尤其当对象不可良序时，不能把“小的可满射序数界”解释为能用少于 $\delta$ 个序号列出全部对象。定理 K 只对序数输出作枚举，避开了这个问题。


**回到定理 K。** 现在还能统一其中各个 $Y$ 的界。固定 $\alpha$，由 $D_n\in X_\alpha$ 反复左投影至多给出一个指定长度的前缀。因此每个 $Y$ 都是 $X_\alpha$ 的子集的满射像，接上递增枚举的逆就得到
$$
\operatorname{otp}Y<\Theta(X_\alpha)<\delta .
$$
这一界只依赖 $h,\alpha$，同时适用于所有 $n,i$ 及所有规则。即使规则本身不可定义，单个输出集合的序型估计也成立。要得到序数可定义的 $g$，仍需规则或相应值域族的统一可定义性。

