# 同一秩段内的非主纤维、恢复失败与相对 HOD

2026-12-29　｜　[秩段来源与符号](CalibrationRankFragments.md) · [第 43 轮分解](SeedDisintegration.md) · [第 44 轮恢复](RegularSeedRecovery.md)

在 $S_2$ 来源的环境 $N$ 中沿用 $\sigma,D,k,B,e,\kappa_n$，即 $D=V_{\sigma+2}$，$k:D\to D$，$B=V_\sigma$，$e=k\restriction B$。以下新函数 $t$ 的作用域是 $B$。所有底集、测度、投影、商和短支撑都在 $B$ 中，构造 $t$ 本身在 $N$ 中进行。

**要验证的命题。** 存在同一个满足 $T_\infty$ 的 $(B,\in,t)$，其中一张投影同时有非主高完备纤维分解、对小值域的模分解、临界点正规推前、无短支撑的种子、失败的反向恢复。另一个种子对同一投影可以恢复。还有临界点版的相对 HOD 判据。这里没有固定的高层 $\eta$，没有实现项目的首个缺口。

## 1　用两次取像构造所需的总函数

$e$ 的每个有序对都在极限秩段 $B$ 中，故图 $e\subseteq B$ 属于 $V_{\sigma+1}$，可令
$$
e_2=k(k(e)),\qquad t=e_2\circ e,\qquad
\rho=\kappa_1,\quad \lambda_2=\kappa_2,\quad \lambda_3=\kappa_3.
$$
因为 $k(B)=B$，$e_2:B\to B$。对每个纯公式，将“$e$ 保持该公式在 $B$ 上的真值”写为相对化后只含集合参数 $B,e$ 的句子，再用 $k$ 两次，得 $e_2$ 初等。同理 $\operatorname{crit}(e_2)=\lambda_2$，$e_2(\lambda_2)=\lambda_3$。这里没有把 $k(e)$ 误作 $e$，也没有用 $k$ 保持含 $k$ 的公式。

$t$ 纯初等，$\operatorname{crit}(t)=\kappa$，$t(\kappa)=\rho$，$t(\rho)=\lambda_3$。对每个 $\alpha<\sigma$ 都有 $t(\alpha)\ge e(\alpha)$，故 $\kappa$ 以上仍没有不动序数。$B$ 的纯 ZF 不变，含 $t$ 的分离、集合限制图及有界输出替代照[秩段证明 §2](CalibrationRankFragments.md)成立。第 3 节的七项全域命题只用这些条件与临界点性质，故仍成立。也可对 $t$ 重做双射及 $\sup t\,''\rho$ 的证明。$t$ 的有限临界轨道逐项不低于 $e$ 的轨道，故仍共尾于 $\sigma$。

## 2　一个实际种子的逐行分解

记 $U=\{X\subseteq\kappa:\kappa\in e(X)\}$，$D_1=k(U)$。由于 $e_2$ 固定 $\kappa$，对 $X\subseteq\kappa$，
$$
\kappa\in t(X)\iff\kappa\in e(X).
$$
因此 $U$ 也是 $t$ 的临界点测度。$D_1$ 是 $\rho$ 上的正规非主 $\rho$ 完备测度。将 $U$ 用图 $e$ 定义的集合等式在 $D$ 中取像两次，得
$$
k(D_1)=k(k(U))=\{Y\subseteq\lambda_2:\lambda_2\in e_2(Y)\}. \tag{1}
$$
两侧的幂集、测度都在 $B$ 中。这里用到的是一条有给定集合参数的定义等式。

在 $B$ 中固定双射 $p:\kappa\times\rho\to\rho$。取 $a(p(i,z))=i$，记
$$
u=t(p)(\kappa,\lambda_2)<t(\rho),\qquad
W=\{A\subseteq\rho:u\in t(A)\}.
$$
有 $t(a)(u)=\kappa$，从而 $a_*W=U$。对 $A\subseteq\rho$ 写
$$
A_i=\{z<\rho:p(i,z)\in A\},\qquad \vec A=\langle A_i:i<\kappa\rangle .
$$
令 $D_i^*=\{A\subseteq\rho:A_i\in D_1\}$。整列由 $p,D_1$ 给出。每个 $D_i^*$ 是行映射 $z\mapsto p(i,z)$ 的推前，非主、$\rho$ 完备，且含纤维 $a^{-1}\{i\}$。这里只对 $D_1$ 和 $U$ 使用正规性。

**分解式。** 对所有 $A\subseteq\rho$，
$$
\begin{aligned}
A\in W
&\iff \lambda_2\in t(\vec A)(\kappa)\\
&\iff \lambda_2\in e_2(e(\vec A)(\kappa))\\
&\iff e(\vec A)(\kappa)\in k(D_1)\\
&\iff \{i<\kappa:A_i\in D_1\}\in U\\
&\iff \{i<\kappa:A\in D_i^*\}\in U .
\end{aligned} \tag{2}
$$
第一步取像行定义，第二步用 $e_2(\kappa)=\kappa$，第三步用 (1)，第四步用 $e(D_1)=k(D_1)$。这直接证明了一张种子测度的分解，无需一般超幂初等性或任选一列行测度。

## 3　小函数可分解，种子却不能反解

* **模分解。** 给定 $0<\nu<\rho$ 及 $f:\rho\to\nu$，每个 $D_i^*$ 在恰一个值的纤维上集中，否则可把 $\nu$ 个补集相交。令 $q(i)$ 为这个唯一值。由 (2)，$f={}_W q\circ a$。若 $f$ 的值域只是给定可单射到某个 $\nu<\rho$，先编码再解码即可。没有给所有 $f$ 同时选表。
* **没有短支撑。** 每个大小 $<\rho$ 的子集 $A\subseteq\rho$ 在每一行都小，由 (2) 不属于 $W$。等价地 $u\notin t(A)$。因此可把短支撑界取作任意 $\kappa<\tau\le\rho$。若取 $\tau=\rho$，则每个非零 $\gamma<\rho$ 上整底集就是短支撑，首次失效长度恰为 $\rho$。这是可移动的阈值 $t(\rho)>\rho$。
* **反向恢复失败。** 若 $a$ 在 $I$ 上单射，则 $I$ 与每条纤维至多交一点，故没有 $D_i^*$ 含 $I$，$I\notin W$。由四项等价，不存在 $g:\kappa\to\rho$ 使 $t(g)(\kappa)=u$。另令 $u_0=t(p)(\kappa,0)$，同样有 $t(a)(u_0)=\kappa$，这次 $g(i)=p(i,0)$ 可恢复。$W$ 非正规也可直接验证，$[\kappa,\rho)$ 为大集，在那里 $a$ 退缩，各常值纤维却由 $a_*W=U$ 非主而都小。

因此固定的小值域分解可以和不可恢复同时出现。这里小值域要求 $\nu<\rho$。用恒等函数作测试需要 $\nu=\rho$，这正越过了适用范围。该例没有给出第 43 轮对任意底集的高层分解或唯一性，也没有满足第 44 轮已排除的正则分支前提。

## 4　低层的相对 HOD 判据

在 $(B,\in,t)$ 中取 $C=t(\kappa)$，$F=t(U)$。$F$ 是 $C$ 上的正规非主 $C$ 完备测度。允许纯公式用有限多个 $t(b)$ 及 $v\in V_\kappa$ 作参数，特别可含 $C,F$，不准把 $\kappa$ 或 $t$ 的整图额外加入。所有参数均在 $t$ 的值域内。

若 $Y\subseteq C$ 可由这些参数在 $B$ 内唯一定义，则存在 $X\subseteq\kappa$ 使 $Y=t(X)$。因为把存在唯一性的纯公式拉回到原参数，再对唯一输出取像即可。于是
$$
Y\in F\iff X\in U\iff \kappa\in Y.
$$
同理，按这些参数唯一定义的 $y<C$ 形如 $t(z)$，$z<\kappa$，故 $y=z<\kappa$。这里只对指定定义可及的测试成立。

将任意固定有限个允许参数连同 $C,F$ 编为谓词参数 $P$，在 $B$ 的纯 ZF 内取 $H=\operatorname{HOD}[P]$，按[项目谓词约定](CommutingMeasures.md)使用。$P$ 用于定义，未假定其全部成员都进 $H$。$F\cap H$ 由 $P$ 定义，成员都在 $H$，因此属于 $H$。对 $H$ 中的子集、短列、退缩函数逐项限制，$H$ 认为 $C$ 可测。

$H$ 认为 $\kappa$ 强不可达。外部 $B$ 的正则性排除了内部短共尾列。若内部某 $\xi<\kappa$ 有 $2^{|\xi|}\ge\kappa$，内模型的良序给一个从 $\mathcal P(\xi)^H$ 到 $\kappa$ 的满射，与[低层有界性](CalibrationRankFragments.md)冲突。这里的良序只用于内部幂集。

此外在 $B$ 的外部判断中有
$$
(V_\kappa^H,\in)\prec(V_C^H,\in).
$$
给定低层有限元组，它的每一项都被 $t$ 固定。若高层有某个存在见证，在 $H$ 的规范良序中取首个。该见证的秩 $<C$，在 $B$ 中由 $P$、低层元组、公式码及 $C$ 唯一定义，故 $<\kappa$。用 Tarski–Vaught 判据即可。全部论证可在来源 $N$ 内对每个标准公式进行。

与[第 43 轮的相对 HOD](SeedHOD.md)相比，这里读测试的点是临界点 $\kappa$，其在 $B$ 内已正则。原缺口 $s$ 在外部奇异，允许的低秩参数范围也大得多。这里验证的是参数判据的一个具体实例，没有把两处基数或外部共尾度等同。
