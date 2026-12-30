# ReinhardtStudy 策略核查 · 从右种子恢复源高度

**判断。** 原先在一个固定秩段做的测试可以传回任意高的真实自嵌入。关键是从单个右种子统一读出第一张图的整个定义域高度。还不能从中读出那张图本身，也没有得到 $\mathsf{ZF}(j)$ 的矛盾。

本文是独立纸面核查。前两节使用 [AdaptiveCover §2](D:/SHU/ReinhardtStudy/01_主线/AdaptiveCover.md) 的合格图定义。后半部另用项目已有的比较秩保护、固定点对角论证、有限边缘固定性与局部测试非空性。下面用 $T$ 表示高度递归，保留 $H(h)$ 表示比较秩值域。

## 1　最初的无界外移决定临界点和源高度

合格图是极限基数高度上的初等自嵌入 $q:V_\tau\to V_\tau$，固定 $\delta$，临界点小于 $\delta$。取使 $q(h)$ 无界的最小 $h$，用项目已给出的固定低限制 $s$，其延伸 $e$ 的 $e(h)$ 无界，且 $s(a)<h$ 对一切 $a<h$ 成立。记

$$
F(b)=\sup\bigl(\{b+1\}\cup\{q(b)+1:q\text{ 合格且 }b\in\operatorname{dom}q\}\bigr)
\qquad(b<h).
$$

以 $F^\tau$ 表示在 $V_\tau$ 内按同一公式计算的值，存在时才使用。内部合格图只需检查较低的极限基数高度。图、秩段和集合满足关系在较大的极限基数高度内有充足的秩余量。

### 两项绝对性

**所有 $F(b)<h$。** 若 $F(b)\ge h$，则对每个 $\alpha<h$ 都有合格图使 $q(b)\ge\alpha$。按每个 $\alpha$ 的最小见证域高取共同界。选延伸 $e:V_\tau\to V_\tau$ 使 $e(h)$ 任意大且 $\tau$ 超过该界。于是 $V_\tau$ 验证上述全称存在句。经 $e$ 搬运后，在同一个 $V_\tau$ 中对每个 $\alpha<e(h)$ 都有合格图使 $q(s(b))\ge\alpha$。这些见证在外面仍有效，与 $s(b)<h$ 的像有界冲突。

**每个实际出现的 $q(b)=z$，其中 $b,z<h$，在 $V_h$ 内已有见证。** 令 $w(b,z)$ 为最小见证域高。对一切足够高的同限制延伸 $e$，有
$$
e(w(b,z))=w(s(b),s(z)).
$$
左边的原参数和最小见证都在源内。右边由搬运得到见证，较低秩段的绝对性保证其最小域高与外部一致。右边不随延伸改变，故 $w(b,z)\ge h$ 不可能。于是对每个极限基数 $\tau\ge h$ 及 $b<h$，都有 $F^\tau(b)=F(b)$。固定限制只用于产生无界多次的延伸，结论适用于所有合格图。

### 唯一临界点

从 $T_0=\delta+1$ 出发，后继取 $T_{i+1}=F(T_i)$，极限取上确界，首次达到 $h$ 即停。记首次到达下标为 $\chi$。它必在 $\delta$ 以内出现。否则若一直到 $\delta$ 仍小于 $h$，取任一移动 $h$ 的合格图 $q$，令 $c=\operatorname{crit}(q)$。序列在其域内由 $\delta$ 的同一递归正确计算，故
$$
q(T_c)=T_{q(c)}\ge T_{c+1}>q(T_c).
$$
第一项绝对性表明 $\chi$ 是极限序数。第二项绝对性保证任一 $\tau\ge h$ 的内部递归在 $\chi$ 以前完全一致。在 $\tau>h$ 时也正确算到 $T_\chi=h$。

若有合格图的域高 $\tau\ge h$ 而 $c<\chi$，同样有 $q(T_c)=T^\tau_{q(c)}\ge T_{c+1}$。即使 $q(c)\ge\chi$，所需的那段内部递归也由搬运前缀存在。故 $c\ge\chi$。域高恰为 $h$ 时，$\chi$ 在 $V_h$ 内由 $\delta$ 定义为首个不能把该递归做到包含该下标的位置。每个更短的前缀都属于 $V_h$。因此这种图固定 $\chi$，其临界点严格大于 $\chi$。

当 $\tau>h$ 时，$q(h)=T^\tau_{q(\chi)}$，从而
$$
q(h)>h\quad\Longleftrightarrow\quad \operatorname{crit}(q)=\chi .
$$
若 $\operatorname{cf}h<\chi$，一条这样长度的共尾列经移动图搬运后仍逐项低于 $h$，不能在 $q(h)$ 中共尾。又 $T\restriction\chi$ 共尾，所以 $\chi=\operatorname{cf}^Vh$。由 $j$ 的高处限制固定 $h$，还得 $\chi<\operatorname{crit}(j)$。

### 移动图的高度之间有空隙

令 $S$ 收集存在合格图移动 $h$ 的域高。若 $q$ 在 $V_\tau$ 上移动 $h$，把 $F:h\to h$ 的内部定义搬运，得到
$$
F^\tau(h)=q(F)(h)<q(h).
$$
假如 $\lambda=\sup_{n<\omega}q^n(h)<\tau$，则 $\lambda$ 是不动极限基数。$q\restriction V_\lambda$ 是 $V_\tau$ 内的合格图，已与该式矛盾。因此
$$
\tau=\sup_{n<\omega}q^n(h).
$$
对每个 $\sigma\in S\cap\tau$，在 $\sigma$ 上的移动图 $d$ 的全部正整数次普通复合都在 $V_\tau$ 中。用同一界得
$$
\sigma=\sup_n d^n(h)\le F^\tau(h)<q(h).
$$
故 $\sup(S\cap\tau)<q(h)$。当 $S\cap\tau$ 非空时更有 $F^\tau(h)=\sup(S\cap\tau)$，因为其余在 $h$ 上有定义的合格图只贡献 $h+1$。这些非空上确界是极限基数。此论证只分开**不同**域高，并未从两次像不同推断两域高不同。

## 2　一个右种子可以读回什么

取同低限制的两张移动图 $d:V_\sigma\to V_\sigma$、$e:V_\tau\to V_\tau$。先选 $d$，再令 $L=e(h)>\sigma$，记 $k=d(h)$。沿用 $U_z^e=\{A\subseteq h:z\in e(A)\}$。以下结论对整个 $h\le x<\sigma$ 有效。

令 $z=d(x)$。由上一节有
$$
h=T^\tau_\chi<k\le z<\sigma\le F^\tau(h)=T^\tau_{\chi+1}<L.
$$
设 $T^-=T\restriction\chi$。$e(T^-)$ 的长度为 $e(\chi)$，前缀按 $V_\tau$ 内的递归计算。由 $\chi$ 是极限序数且 $e(\chi)>\chi$，上式所需的两项均在其中。依次执行以下运算。

1. 取 $e(T^-)$ 中不超过 $z$ 的最大项，得到 $h$，其下标为 $\chi$。
2. 在 $V_L$ 中寻找大于 $z$ 的最小极限基数 $\nu$，使 $V_\nu$ 上有合格自图移动刚读出的 $h$。结果正是 $\sigma$。见证 $d$ 属于 $V_L$，而每个更早的移动域高都严格小于 $k$。
3. 在 $V_\sigma$ 中以 $\delta$ 作同一递归，读第 $e(\chi)=d(\chi)$ 项，得到 $k$。在项目的秩区间内也可用 [RightMap §1](D:/SHU/ReinhardtStudy/01_主线/RightMap.md) 的最大封闭高度直接读取 $k$。

三步都是 $h$ 上统一函数经 $e$ 搬运后的求值。原函数使用 $T^-$、$\chi$、$\delta$、$h$，内部搜索限于 $V_h$，无效处填零。没有把 $\sigma$ 或 $d$ 偷放进参数。故 $D_x=U^e_{d(x)}$ 经固定投影可给出 $U_h^e$、$U_\chi^e$ 和 $U_\sigma^e$。这里 $U_\chi^e$ 可视为 $\chi$ 上的正规测度，且 $U_h^e=(T^-)_*U_\chi^e$。反过来从 $\sigma$ 也能按第三步读回 $k$，所以 $U_\sigma^e$ 与 $D_h=U_k^e$ 可相互投影。

**相同超滤子的约束。** 若 $D_x=D_y$，则 $x,y$ 在 $V_\sigma$ 中对参数 $h$ 和任意有限组 $V_h$ 参数满足完全相同的一阶公式。给定 $\varphi$ 和低参数 $a$，在 $h$ 上的检验集合中用上述算法读出的高度和底点做集合满足关系检验。搬运后在 $d(x)$ 处检验的是
$$
V_\sigma\models\varphi(d(x),k,e(a)).
$$
因 $e(a)=d(a)$ 且 $d$ 是该秩段的自嵌入，这恰好等价于 $V_\sigma\models\varphi(x,h,a)$。对 $y$ 同理。这里只证明必要条件，没有由同型反推相等。

## 3　把固定高度的测试传回任意高处

以下用 [RightMap §§1–3](D:/SHU/ReinhardtStudy/01_主线/RightMap.md) 的 $I=[h,H(h))$、$R(h)$ 和 $\Phi(x)=\rho_h(D_x)$。固定非空有限 $A\subset I$、有限 $B\subset h$、$\gamma<\delta$。以下图都要求固定 $\delta,h$ 和指定的 $A,B$ 各项，且 $\gamma<\operatorname{crit}<\delta$。在 $R(h)$ 上称为局部测试，最小临界点写作 $c_{\rm loc}(A)$，共同固定的 $H(h)$ 以下序数集写作 $C_{\rm loc}(A)$。记号省略 $B,\gamma$。局部非空性用 [FixedRanks §1](D:/SHU/ReinhardtStudy/01_主线/FixedRanks.md) 所用的尾固定论证。

对更高的极限基数域 $\nu$ 也用同一测试条件，写作 $\mathcal P_\nu(A)$。定义
$$
C_\infty(A)=\{y<H(h):\exists b\;\forall\nu>b\;
\forall r\in\mathcal P_\nu(A)\quad r(y)=y\},\qquad
\theta_\infty(A)=\operatorname{otp}C_\infty(A).
$$
令 $c_\infty(A)$ 为在任意高的这些域上出现的最小临界点。下面的拉回也会给出它的存在性。

### 选择高度，一次适用于所有有限输入

取
$$
R_0=F^\sigma(h)=\sup(S\cap\sigma).
$$
在挑 $d$ 前先找足够高的较早移动域，再挑 $d$ 跨过它，所以可令 $R_0$ 高于任意预定集合界，且 $R_0<k<\sigma$。在 $V_\sigma$ 内搬运得
$$
d(R_0)=F^\sigma(k)<\sigma.
$$
故 $d(R_0)$ 同样可由右种子读回。

具体取界时，先给所有 $A,B,\gamma$ 及 $y\in C_\infty(A)$ 的最终固定阈值取共同界。对每个临界点 $c<\delta$ 和每个 $a<h$，还考虑要求 $r\restriction V_a=u$ 的测试，其中 $u:V_a\to V_h$。凡这种测试连同指定临界点只出现在有界多个域高上，就把所有出现高度纳入共同界。可再加入不指定 $u$ 的同类界。这些参数形成集合，取最小界再替代即可。选 $R_0$ 高过全部界及项目所需的秩余量。所有选择均先于 $\Phi$，没有按 $p$ 或 $A$ 改换图。

### 拉回

任取局部测试 $p$ 固定 $\Phi[A]$ 和 $B$，满足同一临界点下界。写 $t=p\restriction V_h$，$q=e(t)$。比较秩保护与 [TestChain 的对角论证](D:/SHU/ReinhardtStudy/01_主线/TestChain.md) 给出
$$
q(d(x))=d(x)\quad(x\in A).
$$
$q$ 是 $V_L$ 上合格自图。由第 1 节，其临界点 $e(\operatorname{crit}p)>e(\chi)>\chi$，所以它固定 $h$，也固定 $\chi$。因 $e(\chi)=d(\chi)$ 且 $\operatorname{crit}p>\chi$，$q$ 还固定 $e(\chi)$。从 $h$ 和任一固定的 $d(x)$ 可在 $V_L$ 中按第 2 节的搜索固定 $\sigma$，进而固定 $k,d(R_0)$。它也固定 $d[B]$ 和 $d(\gamma)$。

因此 $q\restriction V_{d(R_0)}$ 是对 $d(\mathcal P_{R_0}(A))$ 的真实见证。这里测试图、满足关系和参数都属于 $V_\sigma$，所以能沿 $d$ 拉回。其临界点为 $d(\operatorname{crit}p)$，且对任意指定的 $a<h$，
$$
q\restriction V_{d(a)}
=e(t\restriction V_a)
=d(t\restriction V_a).
$$
最后一步用 $t\restriction V_a\in V_h$，因为其像秩有界于 $t(a)<h$。拉回得到 $R_0$ 上的测试，临界点与 $p$ 相同，在 $V_a$ 上与 $p$ 相同。按共同界的选择，结论自动强化为

$$
\boxed{\quad\forall a<h\ \forall b\ \exists\nu>b\ \exists r\in\mathcal P_\nu(A)
\quad \operatorname{crit}r=\operatorname{crit}p,\quad r\restriction V_a=p\restriction V_a.\quad}
$$

这是逐段匹配。不同 $a$ 可以对应不同见证，不能据此宣称整张 $p\restriction V_h$ 有无界多次延伸。

还可传递对 $V_{h+1}$ 中单个对象的最终固定性。若 $X\subseteq V_h$ 且所有充分高的 $\mathcal P_\nu(A)$ 成员都固定 $X$，则上述 $p$ 固定 $X$。对每个 $\xi<h$，在 $V_{\xi+2}$ 匹配，得到 $p(X)\cap V_{p(\xi)}=p(X\cap V_\xi)=X\cap V_{p(\xi)}$，再取并即可。

## 4　对原策略的影响

同一对高源图对所有上述参数同时满足

$$
\boxed{
c_\infty(A)\le\theta_\infty(A)<c_{\rm loc}(\Phi[A])
\le c_\infty(\Phi[A]).
}
$$

确实，第 3 节给出无界高域上的实际临界点。小于最小反复出现临界点的各个临界点只在有界域高出现，取共同界可得第一项。末项由高图限制到 $R(h)$ 得出。为证中间严格号，设 $C_0$ 为 $R_0$ 上 $\mathcal P_{R_0}(A)$ 的全部共同固定序数，范围限于 $H(h)$ 以下。由所取的界，$C_\infty(A)\subseteq C_0$。上面的 $q$ 固定 $d(C_0)$ 的定义参数，且自身限制正是一个相应的测试，因而逐点固定 $d(C_0)$。其递增枚举也固定。长度大于临界点会移动临界点处的枚举值，长度等于临界点会移动长度本身。因此
$$
d(\operatorname{otp} C_0)<\operatorname{crit}q=d(\operatorname{crit}p).
$$
对 $p$ 取最小值即得严格号。

同样有
$$
y\in I\cap C_\infty(A)\quad\Longrightarrow\quad
\Phi(y)\in C_{\rm loc}(\Phi[A]).
$$
取 $y$ 在 $C_0$ 中的位置 $\xi$。在 $h$ 的有限元组上，按第 2 节的统一读法和第 3 节的域高公式，在读出的测试高度计算共同固定序数的第 $\xi$ 项，无效处填零。经 $e$ 搬运后，输入 $d[A]$ 的递增元组时，得到的是 $d(C_0)$ 的第 $d(\xi)=e(\xi)$ 项，即 $d(y)$。原函数在 $R(h)$ 中的定义只用 $h,\delta,\chi,B,\gamma,\xi$ 以及固定的有限元数。$p$ 固定这些参数，特别是 $\xi<\operatorname{crit}p$。各边缘 $D_x$ 固定，故由[有限边缘固定性](D:/SHU/ReinhardtStudy/03_辅助/Marginal.md)联合超滤子固定。其函数像 $D_y$ 随之固定。此处没有反用固定点集属于超滤子的单向推论。

**直接检验结果。** 对每个 $x\in I$，任意给定有限低标记和临界点下界后，仍有任意高的真实合格自图固定 $h,x$ 及标记而移动 $\Phi(x)$。事实上取临界点为 $c_\infty(\{x\})$ 的那些高图即可。它们若固定 $\Phi(x)$，限制到 $R(h)$ 就违反严格号。这把原来固定高度上的可移动性推进到了任意高的源域，同一对外图适用于所有 $x$。

### 源高度上的额外检验

若 $y\in I$ 在 $V_\sigma$ 中可由 $h,\delta$、$A$ 及有限低序数 $B$ 唯一定义，则 $\Phi(y)\in C_{\rm loc}(\Phi[A])$。在前一段的有限元组函数中，直接改成在读回的 $V_\sigma$ 中按原公式求唯一值即可，搬运后的值是 $d(y)$。允许任意有限个 $V_h$ 参数时，可把其秩界及输出在对应层的序号加入 $B$。该层输出的序型小于 $h$，理由是 $h$ 封闭。

特别地，$\Phi(x)$ 不能在 $V_\sigma$ 中由 $h,\delta,x$ 和任意有限组 $V_h$ 参数唯一定义。否则上段给出 $\Phi^2(x)\in C_{\rm loc}(\{\Phi(x)\})$，与 [RightMap 定理 O](D:/SHU/ReinhardtStudy/01_主线/RightMap.md) 在 $\Phi(x)$ 处的结论冲突。

## 5　用反射把任意高处的低限制精确收回来

还可以控制 $R_0$ 自身的正确性。对任一预先指定的有限批纯集合公式，可把第 3 节中的 $R_0$ 选为其同时反射点，同时保留所需的高源和同低限制条件。

事实上，先在 $S$ 的极限点和这批公式的反射闭无界类中取任意高的共同点 $\lambda$。这里只需普通 ZF 的有限公式反射。两个闭无界类交替取越过前项的最小序数再取可数上确界即可。第 1 节的严格空隙排除 $\lambda\in S$。令 $\sigma$ 为 $\lambda$ 之上的首个 $S$ 元素。于是
$$
F^\sigma(h)=\sup(S\cap\sigma)=\lambda .
$$
这些 $\sigma$ 无界，在其上的每一张移动图都有 $d(h)>\lambda$。由第 1 节，所有 $d\restriction V_h$ 都是 $V_h$ 到自身的函数，故可用集合取界，保留一种仍无界多次出现的低限制。再取同限制而 $e(h)>\sigma$ 的图。此处允许重选原来未指定的低限制，不能对任意事先钉死的 $s$ 断言这一反射性质。

### 临界点和低限制的集合

令 $E(A)$ 收集一切 $u:V_\delta\to V_\delta$，使任意高处都有 $\mathcal P_\nu(A)$ 中的图限制到 $V_\delta$ 恰为 $u$。再令
$$
K(A)=\{\operatorname{crit}(u):u\in E(A)\}.
$$
按集合取界，$K(A)$ 恰是任意高处反复出现的临界点集。两集合都是 $V_h$ 的元素。把定义 $E,K$ 的公式及其所需子公式放入反射清单，对所有有限参数同时反射。若 $p$ 是任一固定 $\Phi[A]$ 的局部测试，第 3 节已经给出 $p\restriction V_\delta\in E(A)$。还能得到
$$
\boxed{\quad p(E(A))=E(A),\qquad p(K(A))=K(A).\quad}
$$
因为 $V_{R_0}$ 准确算出这两集合，沿 $d$ 搬运后，$V_{d(R_0)}$ 用 $k,\delta,d[A],d[B],d(\gamma)$ 算出其 $d$ 像。$q=e(p\restriction V_h)$ 固定这一高度和全部所需参数，故固定两个 $d$ 像。对每个 $X\in V_h$ 有 $q(d(X))=d(p(X))$，从而得证。这里没有声称反射性质本身经 $d$ 搬到外部宇宙。

特别地，
$$
E(\Phi[A])\subseteq E(A),\qquad K(\Phi[A])\subseteq K(A).
$$
第一式只须把任意高处的图限制到局部测试高度再用拉回。对 $c\in K(\Phi[A])$ 取相应的局部测试 $p$，$\operatorname{crit}p=c$。由 $c\in K(A)=p(K(A))$ 得
$$
c\in p(K(A)\cap c).
$$
故 $K(A)\cap c$ 属于由 $p$ 在 $c$ 导出的正规测度 $U_p=\{X\subseteq c:c\in p(X)\}$。它是无主且 $c$ 完备的。正规性直接用退缩函数在种子 $c$ 处取值小于 $c$ 验证。这也适用于每个固定 $\Phi[A]$ 的局部测试的临界点。

**因此下一组的每个临界点都要求前一组在其下占正规测度一。** 两组严格包含，最小值严格上升。对 $A_0=A$、$A_{n+1}=\Phi[A_n]$ 可在同一对外图下连续使用。没有把不同临界点上的测度视为同一测度，也没有从有限次反射推出无限交非空。

### 这一步还适用于哪些参数

同样的反射清单可加入事先指定的纯公式。若它由 $h,\delta,A,B,\gamma$ 唯一确定 $X\subseteq V_h$，则同样的 $p$ 固定 $X$。先如上得 $q(d(X))=d(X)$，再对 $\xi<h$ 把 $d(X)$ 截到 $V_{d(\xi)}$。因 $X\cap V_\xi\in V_h$，可得 $p(X\cap V_\xi)=X\cap V_{p(\xi)}$，最后取并。这允许处理预定的全局定义。未处理任意事后附加的高序数参数。

## 6　仍然缺少的一步

若 [OrbitHull](D:/SHU/ReinhardtStudy/01_主线/OrbitHull.md) 的全覆盖成立，则按[上次核查](Reinhardt-strategy-audit.md)，相同超滤子的输入组序型在 $(h^+)^V$ 以下无共同界。现在这些组还必须逐组在**同一个真实的 $V_\sigma$** 中对 $V_h\cup\{h\}$ 上的所有一元公式不可区分。若能对这样的同型组给出严格低于 $(h^+)^V$ 的统一序型界，就可排除该全覆盖。单凭同型尚无此界。

另一个限制来自源高度本身。$V_\sigma$ 在参数 $h,\delta$ 下认为所有合格图的 $h$ 像有界，外部却无界。故它必然漏掉某些全局真值。后续需要利用图的额外结构，不能直接把这个秩段当成任意全局公式的反射点。以上也没有证明一般的无穷命中不可能。
