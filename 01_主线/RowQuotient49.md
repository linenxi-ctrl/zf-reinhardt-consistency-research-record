# 第 49 轮　命中表在高完备行上的用途与普通求值

2026-12-29　[方向 BI1、BJ1、BK1、BN1](../work/49_directions.md) · [原始分解](SeedDisintegration.md) · [尾段投影](TerminalProjection49.md) · [测度商](CanonicalLift48.md)

## 1　公理、范围和限制

**第 2 节为 ZF 加所列命中和大小界下的引理。其余为完整目标的必要条件。** 使用 $T_{\rm set}^j$ 中的 ZF、临界点、含 $j$ 的分离替代和带集合参数的纯公式初等性，调用指定层、低秩命中、分解、点判据和已证的公共闭集有界。均不用 AC、DC、可数选择、序数族选择或商截面。没有假定逐行选择。引理的结论由命中及等值集合的大交单独证明，且只处理**少于 $\eta$ 行，每行指定一个秩，行内的测度至少 $\delta$ 完备**的情形。

记 $C=r_\beta=|s|^+$，$M=\sup_{i<\kappa}r_i$，$s\le z=\max D_0<C<j(M)$，$\eta=\sup_n\eta_n$，$\delta=\eta^+$。以下把带低秩参数的 $J_y$ 与不带低秩参数的
$$
                  L_y^0=\{j(f)(y):f:M\to M\}\cap C
$$
分开。所用 $y$ 满足 $s\le y<C$。

## 2　给定的少量高完备行可精确合并

设 $I$ 可由某个序数 $\nu<\eta$ 枚举，已给每个 $i\in I$ 的序数底集 $B_i$、其上的 $\delta$ 完备超滤子 $G_i$、序数值函数空间 $X_i$ 及其中一类 $A_i$。要求 $X_i$ 是逐点的非空序数值域的全乘积，$A_i$ 是模 $G_i$ 相等的一个非空等价类。这里各个 $A_i$ 组成的族是给定数据，**没有**给其中的代表。

**引理 1。** 由该族的一份低秩命中表，能唯一构造一张函数表 $i\mapsto g_i\in A_i$。

给各行输出加标签，按[命中引理](SmallProjection.md)取一张域 $L\subseteq V_{\eta_n}$ 的表 $T$，命中每个 $\{i\}\times A_i$，只留合格输出。令 $L_i=\{w\in L:T(w)\text{ 的标签为 }i\}$，在位置 $w\in L_i$ 的函数记为 $f_w$。定义
$$
                    g_i(x)=\min\{f_w(x):w\in L_i\}.
$$
这份定义逐点取非空序数集的最小元，所以给出 $g_i\in X_i$，无须选择某个 $w$。

为核对一个给定 $i$，只在证明中取一个 $h\in A_i$。对 $x<B_i$ 记
$$
                    d(x)=\{w\in L_i:f_w(x)\ne h(x)\}.
$$
实际出现的模式都在 $V_{\eta_n+1}$ 中。按第一个出现的 $x$ 良序后序型小于 $\Theta(V_{\eta_n+1})<\eta$。每个非空模式的整个纤维都避开一个 $G_i$ 成员，因为其中任一 $w$ 给出 $\{x:f_w(x)=h(x)\}\in G_i$。直接交非空模式的纤维补集，不为不同模式选择 $w$。由完备性得到 $\{x:d(x)=\varnothing\}\in G_i$。所以 $g_i=_{G_i}h$，即 $g_i\in A_i$。构造里没有 $h$ 这一参数。$\square$

也可处理长度至多 $\eta$ 的行列。此时按[长度 $\eta$ 的命中](SmallProjection.md)取 $L\subseteq V_\eta$，模式在 $V_{\eta+1}$ 中。由同篇 §1 的“$\delta$ 不注入 $V_{\eta+1}$”，按首次出现的模式序型小于 $\delta$，仍可交。这个推广另需该无单射引理，以下的原始分解并不需要推广。

**不能外推的情形。** 若每行只是某个没有相等关系保证的非空函数集，逐点最小值未必属于它。若是外层 $U_b$ 或 $W$ 的等价类，其完备性未必足够交所有模式。若要求在 $C$ 个秩上同时实现，也超出了这里的命中规模。故本引理不提供 $P/U_\beta$ 的商截面或共尾商类列的同时代表。

## 3　原种子商与展开的行商

令 $B(x)=|x|^+$（$x<M$），则 $0<B(x)<M$，且 $j(B)(y)=C$。置
$$
       P^0=\prod_{x<M}B(x),\qquad
       U^y=\{X\subseteq M:y\in j(X)\},\qquad
       \Xi_y=\operatorname{otp}(P^0/U^y).
$$
取 $f\in P^0$ 时 $j(f)(y)<C$。反向给定一张 $M\to M$ 的表，将不满足 $f(x)<B(x)$ 的位置改为零，只要 $j(f)(y)<C$ 就未改变该点的求值。所以
$$
 \ell_y^0:P^0/U^y\longrightarrow L_y^0,\qquad [f]\longmapsto j(f)(y)
$$
是序同构。也用 $\ell_y^0$ 表示从 $\Xi_y$ 出发的同构。记 $q_y^0$ 为商秩函数，$a_y^0=q_y^0(\mathrm{id}_M)$，恒等函数确在 $P^0$ 中。

固定 $U^y$ 的一份[分解](SeedDisintegration.md)，记 $\pi:M\to\mu$，$u=j(\pi)(y)$，$W=\pi_*U^y$。在一份 $I\in W$ 上，行超滤子 $D_i$ 集中于 $\pi^{-1}\{i\}$、$B(x)=b_i$ 及 $x<b_i$，$b_i=r_{a(i)}<M$。令 $G_i=D_i\restriction b_i$，为 $b_i$ 完备均匀超滤子，$j(\vec G)(u)=E_y$。用[良序证明](CanonicalLift48.md)取
$$
           \lambda_i=\operatorname{otp}(b_i^{b_i}/G_i),\qquad
           d_i=q_{G_i}(\mathrm{id}_{b_i}).
$$
无效行的 $\lambda_i$ 置为 $1$，$d_i=0$。令 $q_W$ 是 $\prod_{i<\mu}\lambda_i/W$ 的商秩。此商嵌入 $j(\vec\lambda)(u)=\Lambda_y$，因为 $W=\{A\subseteq\mu:u\in j(A)\}$。记其求值为 $e_W$。对 $f\in P^0$，把 $f$ 限于每个有效行的大集，行外补零成 $b_i\to b_i$，取其 $G_i$ 秩作 $r_f(i)$，例外行补零。

**定理 2。** 有严格的等式
$$
 \begin{gathered}
 \Xi_y=\operatorname{otp}\left(\prod_{i<\mu}\lambda_i/W\right),\qquad
 q_y^0(f)=q_W(r_f),\quad a_y^0=q_W(\vec d),\\
 e_W(q_y^0(f))=q_{E_y}(j(f)\restriction C\text{ 经宽度修正后的函数}),\qquad
 e_W(a_y^0)=a_y=q_{E_y}(\mathrm{id}_C).
 \tag{1}
 \end{gathered}
$$
宽度修正指在 $x<C$ 将 $j(f)(x)\ge C$ 的值置零。在 $E_y$ 大集上 $j(B)(x)=C$，所以不影响实际点及商。

保序和反映等号由分解直接给出。满性必须再证明。给一张实际的序数表 $t\in\prod\lambda_i$，各个 $i\in I$ 处秩为 $t(i)$ 的等价类按行唯一指定。对这份短行族用引理 1，得到 $g_i:b_i\to b_i$，秩为 $t(i)$。在 $\pi(x)=i\in I$ 且 $x<b_i,B(x)=b_i$ 时定义 $f(x)=g_i(x)$，其他位置填零。则 $f\in P^0$ 且 $r_f=_Wt$。这证明了两商的序同构，得到第一行。对各行的秩计算作纯公式转移，在 $u$ 处取值即得第二行。这里的满性只为一个输入表构造一张 $f$，未对所有外层商类选择输入表。

## 4　最大公共闭点不需要额外低参数

**引理 3。** 对所有 $s\le y<C$，
$$
          \sup L_y^0=u(y)=\sup J_y,\qquad v(y)=\max(D_0\cap(y+1))\in L_y^0 .
          \tag{2}
$$
特别是 $y\ge z$ 时 $z\in L_y^0$，所以 $L_z^0\subseteq L_y^0$，且有一张 $f:M\to M$ 满足 $f_*U^y=U^z$。

对任意允许函数 $g:C\to C$，把图延长到 $j(M)$，写成 $j(T)(v)$，$T:V_{\eta_n}\to M^M$。在源端取
$$
       f(x)=\sup\{T(w)(x)+1:w\in V_{\eta_n},\ T(w)(x)<B(x)\}
$$
若此值达到 $B(x)$ 则填零。目标处宽度为正则的 $C$，值的序型小于 $\eta$，所以 $g(y)<j(f)(y)<C$。这给出第一式。

对第二式，在 $L_y^0\cap[v(y),y]$ 取最小元 $x$。若 $x>v(y)$，有允许闭无界集 $D$ 遗漏 $x$。写 $D=j(T)(v)$，$T:V_{\eta_n}\to\mathcal P(M)$。对每个 $\sigma<M$ 让 $A_\sigma$ 是所有在 $\sigma$ 中闭无界的 $T(w)$ 的交，无此项则取 $\sigma$。目标端代入 $C$ 后，即 $D^* = j(\vec A)(C)$，它包含在 $D$ 中，且仍闭无界。闭性直接成立。无界性可把各个有效行在同一输入处的严格下一点同时取上确界，所得值低于 $C$，因为低域的序数值域有界。这个 $C$ 值函数的非零极限闭合点都在每个有效行中。未在不可良序的输入域上作选择。

在源端定义 $p(x')=\sup(A_{B(x')}\cap x')$。因 $x\ge s$，有 $j(B)(x)=C$，所以 $j(p)(x)=\sup(D^*\cap x)$。$D^*$ 允许，含 $v(y)$，又遗漏 $x$，故 $v(y)\le j(p)(x)<x$。把得到 $x$ 的源表与 $p$ 复合，违反最小性。得第二式。若 $j(f)(y)=z$，对任意 $A\subseteq M$ 用 $j(f^{-1}[A])$ 检验，即有 $f_*U^y=U^z$。

## 5　无低参数的恒等秩也达到实际点

由 (2) 和正则性，
$$
              \Xi_y=C\quad\Longleftrightarrow\quad y\ge z.
$$
对 $y\ge z$，$L_z^0\subseteq L_y^0$。因此在 $\ell_z^0:C\to C$ 的非零极限闭合点集与 $(z,C)$ 的交上，有
$$
 \boxed{\quad q_y^0(\mathrm{id}_M)=y,\qquad
          \ell_y^0(y)=y,\qquad e_W(y)=a_y .\quad} \tag{3}
$$
确实 $L_y^0\cap y$ 至少含有 $\ell_z^0\,''y$，其序型为 $y$。第三式用 (1) 且对每个这样的 $y$ 的任意一份分解成立。交上不同的 $y$ 给出不同的 $U^y$，因为恒等秩直接从该测度及固定的 $P^0$ 算出。结合[带低参数的同一结论](NormalTrace49.md)，在一个闭无界集上总有 $e_W(y)=\epsilon(y)$。这里不假定整张 $e_W$ 与 $\epsilon$ 相同，也没有选择 $y\mapsto W_y$。

**额外核对。** 计算 $\sup L_y^0$、求出 $v(y)$ 以及得到恒等秩 $q_y^0(\mathrm{id}_M)=y$ 的部分，不依赖第 2 节合并引理。必须用到该引理的是两层函数商的满性及据此写出的 $e_W(y)$ 等式。
