# ReinhardtStudy 策略核查 · 真实右超滤子的固定性

## 结论与范围

上次分歧发生在一般集合编码上。这次直接使用 [RightMap](D:/SHU/ReinhardtStudy/01_主线/RightMap.md) 的 $D_x$。同一对外图适用于所有 $x\in I$。对每个 $x$，先固定一张测试图 $r$，它固定 $x$ 和 $D_x$。无论随后给定多高的 $a<h$，都有另一张测试图 $p$，满足
$$
p\restriction V_a=r\restriction V_a,\qquad
p(x)=x,\qquad p(D_x)\ne D_x .
$$
还可令两图同域、同临界点，且这种分歧在任意高的共同源域上重现。固定 $a$ 后，同一低限制下的可能像数也没有统一的有限上界。

量词是 $\exists r\,\forall a<h\,\exists p$。这里没有交换最后两个量词。若两张图在整个 $V_h$ 上相同，第 7 节证明固定性在严格超过 $(h^+)^V$ 的一个初段内必然一致。全体右秩的相应结论还带有宽度条件。这是独立的纸面核查，沿用项目的集合论前提，未得到总反证。

## 1　统一的测试高度

沿用 $\delta=\sup_n j^n(\operatorname{crit}j)$ 和 [AdaptiveCover §2](D:/SHU/ReinhardtStudy/01_主线/AdaptiveCover.md) 的 $h$。写 $I=[h,H(h))$，$R=R(h)=\max(h,H(h))+\omega\cdot4$。合格外图是极限基数高度上的初等自嵌入，固定 $\delta$，临界点小于 $\delta$。本文的测试还固定 $h$。在高度 $R$ 也允许同样的测试，虽该高度未必是极限基数。测试固定 $R$ 以上的参数时总取足够高的域。

先给出一个不涉及反射正确性的取界办法。对极限基数 $\lambda>R+\omega$，令
$$
\mathcal T_\lambda=\{p\restriction V_R:p\text{ 是 }V_\lambda\text{ 上的测试}\}.
$$
由于 $R$ 由 $h$ 正确算出，所有这些测试都固定 $R$。全部 $\mathcal T_\lambda$ 落在同一个集合中。对每个只在有界多个高度出现的取值，取它出现的高度的最小严格上界，再取一次共同界。因此在超过该界的每个 $\lambda$，同一 $\mathcal T_\lambda$ 都在任意高处原样出现。此处没有选择任何一族图。

按[源高度核查 §§1–3](Reinhardt-global-heights.md) 取
$$
d:V_\sigma\to V_\sigma,\quad e:V_\tau\to V_\tau,\qquad
d\restriction V_h=e\restriction V_h,\qquad
h<k=d(h)<\sigma<L=e(h).
$$
若 $S$ 收集移动 $h$ 的合格外图域高，可令
$$
R_0=\sup(S\cap\sigma)=F^\sigma(h)
$$
高于上述共同界和所有预定的秩余量。它是极限基数，$R_0<k$，且 $d(R_0)=F^\sigma(k)<\sigma$。可同时保留[上次第 5 节](Reinhardt-critical-spectra.md)的有限反射清单。下面只用高度读回和共同界。

令 $\mathcal T=\mathcal T_{R_0}$。以后说两个局部限制在任意高的共同源域上重现，意思是在每个 $\mathcal T_\lambda=\mathcal T$ 的高度，二者都能作为真实测试的 $V_R$ 限制实现。任意有限组都可这样同时实现。两图在有界秩上的等式及其在 $D_x$、$\Phi(x)$ 上的取值因而保留。

## 2　分歧可以逼近同一张固定图

固定 $x\in I$，令
$$
D_x=\{A\subseteq h:d(x)\in e(A)\},\qquad y=\Phi(x)=\rho_h(D_x).
$$
可另预定有限低序数标记 $B\subset h$ 和临界点下界 $\gamma<\delta$。在 $V_{R_0}$ 上所有固定 $x,y$ 和 $B$ 各项、临界点超过 $\gamma$ 的测试中，取临界点最小的一张 $r$，记此点为 $c$。非空性用 [TestChain 的尾固定论证](D:/SHU/ReinhardtStudy/01_主线/TestChain.md)，在更高的 $j$ 不动域内让一张充分晚的应用尾项固定包括 $R_0$ 在内的有限表，再限制。由比较秩保护 $r(D_x)=D_x$。

写 $t=r\restriction V_h$，$q=e(t):V_L\to V_L$。固定超滤子的对角论证给出 $F_t=\{i<h:t(i)=i\}\in D_x$，故 $q(d(x))=d(x)$。$q$ 固定 $\delta$，其临界点是 $e(c)=d(c)$。它也固定 $d[B]$ 的各项和 $d(\gamma)$。

这里特别核对 $q$ 所需的高度。$V_L$ 上每张合格自图固定 $h$，因为 $L$ 处在较早移动域高的上确界和 $\tau$ 之间的严格空隙里。由 $d(x)$ 的最大封闭高度读出 $k$。在 $V_L$ 内，严格高于 $d(x)$ 且存在合格自图移动 $h$ 的首个极限基数就是 $\sigma$，因为 $k\le d(x)<\sigma$，而每个更早的移动域高都低于 $k$。于是 $q$ 固定 $\sigma$ 和 $F^\sigma(k)=d(R_0)$。

**关键是 $q(d(y))>d(y)$。** 若 $q$ 固定 $d(y)$，就固定了定义下述最小值的全部参数。在 $V_{d(R_0)}$ 上，按搬运后的测试条件，求固定 $d(x),d(y)$ 及 $d[B]$ 各项、临界点超过 $d(\gamma)$ 的测试中的最小临界点。该值为 $d(c)$。原计算连同满足关系都在 $V_\sigma$，搬运后的计算在 $V_L$ 中也相同。于是 $q$ 固定 $d(c)$，违反 $\operatorname{crit}q=d(c)$。这里使用较大域上的 $q$ 来固定最小值，没有要求一张图在自身的域内看见全部同域图。

任给 $a<h$，有
$$
q\restriction V_{d(a)}
=e(t\restriction V_a)=d(t\restriction V_a).
$$
因为 $t\restriction V_a\in V_h$，且 $d(a)=e(a)$。于是 $q\restriction V_{d(R_0)}$ 见证一个带参数的存在句。该限制图及所需计算都在 $V_\sigma$ 中。沿 $d$ 拉回得到 $V_{R_0}$ 上的测试 $p$，满足
$$
\boxed{\ 
\operatorname{crit}p=c,\quad p\restriction V_a=r\restriction V_a,\quad
p(x)=x,\quad p(y)>y,\quad p\restriction B=\mathrm{id}_B .
\ }
$$
最后由 $p(y)=\rho_h(p(D_x))$ 得到真实超滤子上的分歧。反向比较还用到 [No-Berkeley §3 引理 3](D:/SHU/large-cardinal-research/berkeley/No-Berkeley.md) 的证明，给出 $D_x\lhd_h p(D_x)$。在此使用的图均有秩余量。

第 1 节说明，同一个 $r\restriction V_R$ 在任意高的共同域上都有实现。在其中任一高度，先取该限制的任一实现，再任给 $a<h$，都能在同一个域上找到对应的 $p$。不需同时选择所有 $a$ 的见证。

## 3　固定有限信息为何仍不够

取 $a>\delta$ 时两图在 $V_a$ 上全部相同，故它们在 $c$ 上导出的正规测度完全相同。进一步，对 $R$ 以下的每个极限序数 $b<h$，可在 $a$ 中预留 $b+\omega$ 的余量，使两图对该层集合、其所有子集、所有超滤子及这些对象的有限次幂集都给出相同的像。任何少于 $\operatorname{cf}h$ 个有界高度的检验也可一次覆盖。

对同一 $x$，任何试图只根据测试图在 $V_h$ 中逐点查询的结果来判定它是否固定 $D_x$ 的过程，只要在上述 $r$ 处结束前所查询对象的秩有界于 $h$，就会失败。即便查询可依先前答案自适应地变化，$p$ 也给出同一份记录。这里允许固定的附加资料，包括 $D_x$ 自身，条件是对两张待判定的图使用相同资料。若允许直接查询整张图对无界秩输入族的作用，这个结论不适用。

**同一个有界限制可有任意多种像。** 固定 $a<h$ 和正整数 $n$。可先找 $a<b<h$ 且 $r(b)=b$。从 $a+1$ 开始取 $r$ 的有限迭代的上确界即可，使用 $\operatorname{cf}h>\omega$ 和对可数上确界的连续性。把第 2 节用于 $b+1$，则 $p(b)=b$，两图在 $V_b$ 上相同且映入自身。取普通复合
$$
s_i=p^i\circ r^{\,n-i},\qquad 0\le i\le n.
$$
全部 $s_i$ 在 $V_b$ 上相同，固定 $x$ 和低标记，临界点同为 $c$。而
$$
s_i(D_x)=p^i(D_x),\qquad s_i(y)=p^i(y).
$$
后者严格递增，前者按 $\lhd_h$ 严格递增。因此对每个固定 $a$，在同一低限制下的候选数没有统一有限上界。此处低限制可随 $n$ 改变，未推出某一个限制已经有无穷多个像。

## 4　短序列的反向结论

令 $\chi=\operatorname{crit}d=\operatorname{cf}h$，用[源高度核查 §1](Reinhardt-global-heights.md)的计算。取非空 $A\subseteq I$，$\operatorname{otp}A<\chi$，所以 $d(A)=d[A]$。这里包括可数 $A$。假设存在一张 $V_h$ 上的初等自图 $t$，固定 $\delta$，临界点 $c<\delta$，并且
$$
\forall x\in A\qquad F_t\in D_x.
$$
那么 $q=e(t)$ 逐点固定 $d(A)$。按第 2 节读取 $d(R_0)$，对任意 $a<h$ 沿 $d$ 拉回，得到临界点为 $c$、在 $V_a$ 上与 $t$ 相同且同时固定整个 $A$ 的测试。由第 1 节，有任意高的域可以这样做。所拉回的是同一个存在句，全部 $x\in A$ 一起放进参数，未对每个 $x$ 分别挑图。

若 $t$ 来自一组在 $V_h$ 上相同的测试，每个 $x\in A$ 都有其中某张固定 $D_x$，则由对角论证自动满足这个前提。因而仅共享整个低限制就足以把对各个 $D_x$ 的分散成功，转成一张图对所有**输入 $x$** 的共同固定。若要共同固定 $D_x$ 本身，只需把假设中的 $D_x$ 改为 $D_{\Phi(x)}$，对 $\Phi[A]$ 用同一论证，再用比较秩保护。

相反，若根本没有一张 $V_{R_0}$ 测试同时固定 $A$，则任何一张 $t$ 至少在一个 $D_x$ 上不通过。特别地，无论各个测试的高处延伸能否更换，始终无法用同一张 $t$ 分别固定所有这些 $D_x$。

第 2 节的分歧也有相应的短序列版。若 $V_{R_0}$ 上确有同时固定 $A\cup\Phi[A]$ 的测试，取最小临界点的 $r$。此时 $q$ 固定 $d(A)$ 的每项，必有某个 $x_*\in A$ 使 $q(d(\Phi(x_*)))>d(\Phi(x_*))$，否则又固定最小临界点。固定好这个 $x_*$ 以后，才让 $a<h$ 变化。所拉回的 $p$ 可以同时固定 $A$，并始终移动同一 $D_{x_*}$。这里没有从任意有限子集可以固定推断整个 $A\cup\Phi[A]$ 可以固定。

## 5　整个低限制相同时，分歧需要什么条件

现单独考虑同域的高测试 $p,r$，假设
$$
p\restriction V_h=r\restriction V_h=t,\qquad r(D)=D
$$
且 $D\in\mathcal W_h$。先不要求 $D$ 来自两图。令 $F=\{\xi<h:t(\xi)=\xi\}$。两张图在 $V_{h+1}$ 上相同，因对 $X\subseteq V_h$ 有
$$
p(X)=\bigcup_{\xi<h} t(X\cap V_\xi)=r(X).
$$

对 $n<\omega$ 定义下列 $\mathcal P(h)$ 的子代数
$$
\mathcal A_n=
\{p^n(f)(v):f:V_h\to\mathcal P(h),\ v\in V_h\}.
$$
其中 $p^0$ 是恒等。尽管 $f$ 的图未必属于 $V_{h+1}$，关系 $\{(v,i):i\in f(v)\}$ 是 $V_h$ 的子集，故 $p^n(f)=r^n(f)$。由此每个 $\mathcal A_n$ 只依赖 $t$。常值函数、逐项取补以及把两个低输入配对说明这是布尔代数。把 $p(f)$ 视为新的原函数即得 $\mathcal A_{n+1}\subseteq\mathcal A_n$，且 $\mathcal A_0=\mathcal P(h)$。

写 $D_i=p^i(D)$。有
$$
\boxed{\quad i\le n\quad\Longrightarrow\quad
D_i\cap\mathcal A_n=D\cap\mathcal A_n.\quad}
$$
先取 $i=n$。给定 $f$，令 $T=\{v\in V_h:f(v)\in D\}$。则
$$
p^n(f)(v)\in D_n
\ \Longleftrightarrow\ v\in p^n(T)
\ \Longleftrightarrow\ v\in r^n(T)
\ \Longleftrightarrow\ r^n(f)(v)\in D.
$$
再对 $i\le n$ 用代数包含即可。即使 $f$ 根据 $D$ 或整张测试图事后选出，等式仍成立。

### 一个足够条件

若 $F\in\mathcal A_1$，则 $p(D)=D$。确实 $r(D)=D$ 给出 $F\in D$，上式给出 $F\in p(D)$。任一 $A\subseteq h$ 与 $p(A)$ 在 $F$ 上相同，故 $A\in p(D)$ 当且仅当 $A\in D$。更一般地，若 $\mathcal A_1$ 能区分 $D$ 与它的所有可能严格比较后继，也有同一结论。

另一种足够条件是存在一个 $\alpha<h$ 上的超滤子 $U$，一列 $\langle W_i:i<\alpha\rangle$，其中 $W_i$ 是某个 $b_i<h$ 上的超滤子，且
$$
A\in D\quad\Longleftrightarrow\quad
\{i<\alpha:A\cap b_i\in W_i\}\in U.
$$
该表示的整个资料可用 $V_h$ 的一个子集编码，因为每个带下标的 $\langle i,b_i,W_i\rangle$ 都属于 $V_h$。因此 $p,r$ 对表示资料的取像相同，进而 $p(D)=r(D)$。这允许 $b_i$ 在 $h$ 中共尾，不能单凭 $D$ 均匀就否定此表示。

### 如果固定性真的分裂

假设 $p(D)\ne D$。此时 $D_i$ 严格递增于比较关系，理由是 $D\lhd_h p(D)$ 及逐次搬运。令 $F_j=p^j(F)$，则有完全确定的分离表
$$
\boxed{\qquad F_j\in D_i\quad\Longleftrightarrow\quad i\le j.\qquad}
$$
当 $i\le j$，把式子化为 $p^{j-i}(F)\in D$，用 $p^{j-i}(F)=r^{j-i}(F)$ 及 $r(D)=D$ 即得。当 $i>j$，若 $F\in p^{i-j}(D)$，则 $p^{i-j}$ 在 $h$ 以下的不动点集恰为 $F$，所以 $p^{i-j}(D)=D$，与秩严格增长冲突。再沿 $p^j$ 搬运便得所需结论。

因此每个 $F_j$ 都属于 $\mathcal A_j\setminus\mathcal A_{j+1}$。它在前一层可用常值函数得到，在后一层若仍可得到，$D$ 和 $D_{j+1}$ 在该集合上的答案便必须一致。于是
$$
\mathcal P(h)=\mathcal A_0\supsetneq\mathcal A_1
\supsetneq\mathcal A_2\supsetneq\cdots.
$$
整条严格比较链在 $\bigcap_n\mathcal A_n$ 上有相同的限制。这个交集至少包含在共同固定的 $V_R$ 中，用 $h,\delta$ 和任意有限个 $V_h$ 参数可定义的所有 $h$ 的子集。给定公式，用 $f$ 把低参数元组送到该公式在 $V_R$ 内唯一确定的子集，无效处填空集。$f$ 的定义参数被两图固定，故其全部输出在各层中。不能把任意外部高序数参数也自动加入。

### 回到真实右超滤子

如果这样的分裂发生在第 1 节可反复实现的 $\mathcal T$ 的两个成员上，且 $D=D_x$，则链中每个 $D_i$ 也都来自真实的两张图。取一个共同源域高过原始 $d,e$ 及所需计算并留足余量，提升这两个局部限制。沿提升的 $p^i$ 搬运原见证，得到外图 $p^i(d),p^i(e)$ 及输入 $p^i(x)$。若 $p$ 固定 $x$，这里输入还可保持原值。因为原图、域高与满足关系已在共同源中，搬运后的条件也在外部有效。没有把这条链说成同一对外图的多个输出。

## 6　把求和检验化成一列固定区间，并给出秩上界

以下处理第 5 节求和条件中一个重要情形，外层取两图本身导出的正规测度。先把内层的支撑位置完全确定下来。

### 唯一可能的分层

用[源高度核查 §§1–2](Reinhardt-global-heights.md)的高度递归 $T^-=\langle T_\eta:\eta<\chi\rangle$，$T_0=\delta+1$，$T_{\eta+1}=F(T_\eta)$，极限取上确界，$\sup_{\eta<\chi}T_\eta=h$。记
$$
J_\eta=[T_\eta,T_{\eta+1}),\quad
g(z)=\eta\ (z\in J_\eta),\quad
U=\{X\subseteq\chi:\chi\in e(X)\}.
$$
在 $T_0$ 以下令 $g$ 取零。$U$ 是 $\chi$ 上的正规测度。每个右种子满足
$$
e(T^-)(\chi)=h<d(x)<\sigma\le e(T^-)(\chi+1),
$$
故 $g_*D_x=U$，所有 $x$ 的外层投影相同。

假设 $D_x$ 是沿这个 $U$ 的求和，内项 $W_\eta$ 先只要求各自集中于某个 $b_\eta<h$。把它们视为 $h$ 上的超滤子，并以最小支撑界确定 $b_\eta$。则
$$
\boxed{\qquad J_\eta\in W_\eta \quad\text{对 }U\text{ 几乎所有 }\eta.\qquad}
$$
令 $P_\eta=g_*W_\eta$，它集中在某个初段 $\beta_\eta<\chi$，且 $\sum_U P_\eta=U$。先排除 $P_\eta$ 集中在 $\eta$ 以上的情形。取函数 $\eta\mapsto\beta_\eta$ 的闭包点组成的闭无界集 $C$，则 $C\in U$。若 $P_\eta$ 集中在 $(\eta,\beta_\eta)$，它便不含 $C$。这类下标为 $U$ 零集。

若在 $U$ 测度一的下标上 $P_\eta$ 集中于 $\eta$ 以下，递归定义 $A\subseteq\chi$ 使 $\eta\in A$ 恰当 $A\cap\eta\notin P_\eta$。在那些下标上，$\eta\in A$ 等价于 $A\notin P_\eta$，违反求和等式。余下只能是 $P_\eta$ 几乎处处集中在单点 $\eta$，即得结论，下标 $0$ 可忽略。

### 不必先猜测整张分解表

任取一张同低限制的移动图 $d_0$，域高超过 $h$，记 $k_0=d_0(h)$。它在 $\chi$ 处给出的测度同样为 $U$。令
$$
J^*=d_0(\langle J_\eta:\eta<\chi\rangle)(\chi).
$$
上述沿 $U$ 的有界支撑求和存在，当且仅当有一个 $J^*$ 上的超滤子 $W^*$，满足
$$
W^*=d_0(w)(\chi)\quad\text{对某个 }w:\chi\to V_h,
\qquad
\forall A\subseteq h\quad
A\in D_x\ \Longleftrightarrow\ d_0(A)\cap J^*\in W^* .
$$
正向用前一段把内项限制在 $J_\eta$，无效处用 $T_\eta$ 上的主超滤子，再取像。反向由第一式知 $w(\eta)$ 对 $U$ 几乎所有 $\eta$ 都是 $J_\eta$ 上的超滤子，按第二式取回求和等式。这里每项取值虽未必有共同的低秩界，函数 $w$ 本身仍在 $d_0$ 的域内。只在外部找到一个任意延长这些检验答案的超滤子，不足以省去第一式。

### 适用于整族右种子的同一个上界

以下上界另要求分层后的每个内项 $W_\eta$ 在所有小于 $h$ 的序数值函数上商良序，允许在 $U$ 零集上修正。这个附加条件在 ZF 中须单列。

记 $[u]_U$ 为 $u$ 在 $h^\chi/U$ 中的序号。该商良序可经 $\chi$ 处的 $e$ 求值验证。令 $\Theta(X)$ 为不能从 $X$ 的子集映满的最小序数，并取
$$
v_\eta=\Theta(V_{T_{\eta+1}+\omega})+\omega,\quad
b(\eta)=\Theta(V_{v_\eta+\omega})+\omega,\qquad
\Lambda=[b]_U .
$$
$h$ 的封闭性保证各项小于 $h$。区间 $J_\eta$ 内各 $i$ 的低层比较秩值域加一，记为 $\theta(i)$，都小于 $v_\eta$。这是因为这些秩的定义域是 $i$ 上的超滤子族，属于相应有界秩段。区间外的低点也沿用同一 $\theta$ 定义。

按 [Fibre §1](D:/SHU/ReinhardtStudy/01_主线/Fibre.md)，$\rho_h(D_x)\le [\theta]_{D_x}$。对每个不超过 $[\theta]_{D_x}$ 的位置，取代表 $f$ 并逐点截为 $\min(f,\theta)$，不改变该位置。在每个 $J_\eta$ 内取截后函数在 $v_\eta^{J_\eta}/W_\eta$ 中的序号 $l_f(\eta)$。该商的序型小于 $\Theta(V_{v_\eta+\omega})$，因为函数集位于这个秩段中。求和等式给出
$$
[f]_{D_x}\longmapsto [l_f]_U<\Lambda
$$
是良定义的严格保序映射，不需要同时选择商代表。连端点 $[\theta]_{D_x}$ 也在定义域内。故
$$
\boxed{\qquad \Phi(x)<\Lambda,\qquad h\le\Lambda<H(h).\qquad}
$$
后两项由 $b(\eta)>T_\eta$、$T^-$ 共尾及 $U$ 含全部尾段给出下界，再用 $[b]_U<\operatorname{otp}(h^\chi/U)$ 和 [FixedRanks §1](D:/SHU/ReinhardtStudy/01_主线/FixedRanks.md) 的商长界给出上界。应用后者时把 $U$ 沿包含映射推到 $h$。

$\Lambda$ 不依赖 $x$ 或任何内项。若所有真实右超滤子都容许这种带良序条件的分解，就有 $\Phi[I]\subseteq[h,\Lambda)$，同时由第 5 节得到整个 $V_h$ 上一致时的固定性传递。反过来，只要找到一个 $\Phi(x)\ge\Lambda$，就排除了这个 $x$ 的全部此类分解。此处没有证明这一分解普遍存在，也没有把序数上界当作大小至多 $h$ 的覆盖。

## 7　无需分解也能判定的区间

有一个更直接的判据，连上一节的内项都不需要构造。令
$$
\Xi=\sup\{\operatorname{otp}(h^\alpha/W):
0<\alpha<h,\ W\text{ 是 }\alpha\text{ 上的超滤子且 }h^\alpha/W\text{ 良序}\}.
$$
沿包含映射把每个 $W$ 推到 $h$，由商长界有 $\Xi\le H(h)$。

假设两张同域高测试 $p,r$ 在 $V_h$ 上相同。对任意序数 $\xi<\Xi$，先取上式中的一个商长超过 $\xi$ 的 $W$，再取 $f:\alpha\to h$ 代表 $\xi$。有 $W\in V_h$，而 $f$ 的图属于 $V_{h+1}$。两图对它们的取像相同，故
$$
p(\xi)=[p(f)]_{p(W)}=[r(f)]_{r(W)}=r(\xi).
$$
各项在同一高域内计算，商使用的上界仍为 $h$。所需函数、商位置与秩的余量由 $R$ 保证。由比较秩保护得到
$$
\boxed{\quad \rho_h(D)<\Xi\quad\Longrightarrow\quad
\bigl(p(D)=D\ \Longleftrightarrow\ r(D)=D\bigr).\quad}
$$
这并未断言当两张图都移动 $D$ 时，它们给出同一个超滤子。另一方面，任意有界底集测度的可恢复函数像，其商长不超过原来的商长，故只要像超滤子在 $\mathcal W_h$ 中，其比较秩也严格低于 $\Xi$。

### 这个区间严格越过 $V$ 的后继基数

用上一节的正规测度 $U$ 和函数 $v,b$。给定 $\alpha<(h^+)^V$，只为这一个 $\alpha$ 取单射 $a:\alpha\to h$。对 $\beta<\alpha$ 置
$$
f_\beta(\eta)=\operatorname{otp}\{\zeta<\beta:a(\zeta)<T_\eta\}.
$$
此序型可从 $T_\eta$ 的子集映满，故小于 $v_\eta$。对 $\beta<\beta'$，在 $T_\eta>a(\beta)$ 后前一个集合是后一个集合的真初段。于是 $[f_\beta]_U$ 在 $[v]_U$ 之下严格递增。对每个 $\alpha$ 分别论证就给出
$$
\boxed{\qquad
(h^+)^V\le[v]_U<\Lambda<\operatorname{otp}(h^\chi/U)\le\Xi\le H(h).
\qquad}
$$
所以真实固定性若在整个 $V_h$ 一致的两图之间分裂，必有 $\Phi(x)\ge\Xi$。前面第 2 节对每个有界 $V_a$ 的分歧证明仍适用，二者的量词不同。

### 与原来的 HOD 宽度相连

令 $M=\mathrm{HOD}$，$P=I\cap\rho_h[\mathcal W^\infty]$，$\mu=|P|^M$，符号沿用 [RankCones §1](D:/SHU/ReinhardtStudy/01_主线/RankCones.md)。可在选择 $R_0$ 前把 $P$、$\mu$ 和 $M$ 的规范良序中从 $\mu$ 到 $P$ 的首个双射 $g_P$ 的定义加入反射清单。它们在 $V_{R_0}$ 中由 $h$ 正确地唯一算出，故所有该高度的测试固定 $g_P$。

也可预先保证每个 $D_x$ 的秩属于 $P$。对每个 $D\in\mathcal W_h$，若有序数值商不良序，记最小失败序数。对所有这些序数取共同界，令 $e$ 的源高越过它并留余量。对实际 $D_x$，在 $d(x)$ 处沿 $e$ 求值排除每个可能的首次失败。这个选择不使用尚未构造的右秩函数。

于是若 $\mu\le\Xi$，给定任何 $y\in P$，写成 $g_P(\xi)$，$\xi<\mu$。同低限制的两张 $V_{R_0}$ 测试对 $\xi$ 给出同一个像，所以也对 $y$ 给出同一个像。这个事实只涉及 $V_R$ 以下的序数取值，因而对第 1 节整个反复出现的 $\mathcal T$ 都有效。特别地，
$$
\boxed{\quad \mu\le\Xi\quad\Longrightarrow\quad
\text{同一完整低限制决定每个真实 }D_x\text{ 的固定性，适用于 }\mathcal T.\quad}
$$
无需预设 $\mu=(h^+)^{\mathrm{HOD}}$。这里的宽度条件只用于固定性判定，未由它推出轨道全覆盖。对不属于该批高度的任意高图，前面的逐秩判据仍有效，不能自动套用这张全局定义的枚举。

## 8　战略判断

任意有界低段都无法判定真实 $D_x$ 的固定性。整个 $V_h$ 则已经给出一个无条件的正面范围。若在第 1 节的反复出现的测试中寻找完整低限制相同的反例，可直接把目标收窄到 $\mu>\Xi$ 且 $\Phi(x)\ge\Xi$ 的情形，还须满足第 5 节的无穷严格比较链及逐层分离表。若目标是证明一致，优先检验 $\mu\le\Xi$ 或所有实际输出都低于 $\Xi$。尚未证明这些上界普遍成立，也未获得完整低限制相同的反例。
