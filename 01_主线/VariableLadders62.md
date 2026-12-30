# 第62轮　高共尾支排除任意变长的严格短共尾表

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [退缩秩](RegressiveBound50.md) · [逐秩回收与左逆](ProjectionIdentity50.md) · [纤维下降](FibreCofinality57.md) · [公共点实际求值](TerminalProjection49.md)

## 1　变长命题

仍在完整 $T_{\rm set}^j$ 的指定层。$B=r_a$、$a<\kappa$，$G$ 为任一 P 见证，$A=a(G)$。称 $G$ 满足条件 $\mathsf{L}(G)$，若存在一个 $X\in G$ 及一张函数表
$$
                   x\mapsto (d_x,c_x)\quad (x\in X),
           \qquad d_x<x,\qquad c_x:d_x\longrightarrow x
                        \text{ 的值域在 }x\text{ 共尾}.
$$
允许每点的长度不同，也不要求原表各列递增。对一个给定的非零极限序数 $x$，这里“共尾”指对每个 $b<x$ 有某个值严格大于 $b$。本篇只在非零极限点组成的大集上使用这个定义。$\mathsf{L}$ 是以底集和测度为参数的纯集合条件。

**定理。**
$$
 \boxed{\quad \mathsf{L}(G)\quad\Longleftrightarrow\quad
          a(G)=M\quad\Longleftrightarrow\quad \rho_G=\kappa.\quad}\tag{1}
$$
端点 $Q=j(C)$ 时，$F=E_z$ 还满足
$$
 \boxed{\quad \mathsf{L}(F)\quad\Longleftrightarrow\quad a(F)=j(M).\quad}\tag{2}
$$
这比排除某个预先指定长度的共尾表强。高支甚至禁止在测度大集上给出**任何**长度严格低于终点的共尾表，不论长度怎样依赖于终点。没有预设每个奇异序数的共尾列可一起选取。

## 2　恢复变动的上确界

由[第50轮投影恒等](ProjectionIdentity50.md)，给定任意 $b:B\to B$ 满足 $b(x)<x$ 在 $G$ 大集上成立，存在一张允许 $v:B\to B$ 满足
$$
                  v(j(x))=b(x)\quad(G\text{ 几乎处处}).\tag{3}
$$
确实，$q_G(b)<A$，其秩在允许拉回 $I$ 的值域中。用实现此值的一张允许代表即可。不要求 $b$ 本身允许。另有
$$
 \exists d:B\to B\text{ 允许}\quad
        d(j(x))=x\quad(G\text{ 几乎处处})\quad\Longleftrightarrow\quad A=M.\tag{4}
$$
从 (3) 到 (4) 恰差一个严格不等号。

现在假定 $\mathsf L(G)$。在 $X$ 中只保留非零极限点及 $J_B=j\restriction B$ 的闭合点。每个 $d_x$ 可缩成使值域共尾的**最小初段长度** $\ell_x\le d_x$，把 $c_x$ 同步截短。这个最小长度为非零极限序数，因为单加一个值不能使有界集在极限序数中变为共尾。记截短后函数为 $u_x$，在表外用空函数补齐，得到集合 $\vec u$。于是
$$
               \ell_x<x,\qquad
          \sup\{u_x(i)+1:i<\gamma\}<x\quad(\gamma<\ell_x).\tag{5}
$$
定义集合函数
$$
                  b(x)=\sup j\,''\ell_x
$$
在合格集外补零。由于 $x$ 是 $J_B$ 的闭合点，
$$
               b(x)\le j(\ell_x)<x .
$$
故可对这个依赖于 $j$ 的**单个**退缩函数使用 (3)，得一张允许 $v$。这一步没有把 $\sup j\,''\ell_x$ 换成 $j(\ell_x)$。

构造允许函数
$$
 d(y)=\sup\{j(\vec u)(y)(r)+1:r<v(y),\
                                      r\in\operatorname{dom}(j(\vec u)(y))\}.
$$
$B$ 不可数正则，$v(y)<B$，值均在 $B$ 内，故 $d(y)<B$。整图只用像参数和允许的 $v$。对合格且 $v(j(x))=b(x)$ 的 $x$，有
$$
                      d(j(x))=x .
$$
下界用 $j(i)<b(x)$ 对每个 $i<\ell_x$ 成立，故被取上确界的值包含 $j(u_x(i))+1\ge u_x(i)+1$。上界对每个 $r<b(x)$ 取 $\gamma<\ell_x$ 使 $r<j(\gamma)$。在 (5) 给出的一个严格界 $a<x$ 上取像，得 $j(u_x)(r)+1\le j(a)<x$。这里 $j(\vec u)(j(x))=j(u_x)$，仅将给定函数及初段有界性这一纯公式取像，未对定义 $b$ 的含 $j$ 公式作初等转移。

由 (4) 得 $A=M$。反向 $A=M$ 时，[共尾表判据](LadderRanks49.md)给一张固定长度 $\kappa$ 的共尾表，去掉不超过 $\kappa$ 的点即见 $\mathsf L(G)$。结合第50轮即得 (1)。

## 3　目标端和整个原子

把 (1) 的 $\mathsf L(G)\iff a(G)=M$ 部分写成关于所有 $B,G$ 的纯蕴含式，前提为 $B=r_a,a<\kappa$ 及 P 所列全部行条件，参数取 $\delta,\kappa,C,M$。取一次普通像。端点中 $C=r_\beta,\beta<\kappa_1$，$F$ 是 $C$ 完备均匀超滤子，含全部闭无界集，集中于 $S_{\kappa_1}^C$，$\Lambda_C(F)=j(C)$。在像公式代入 $C,F$，即得 (2)。不是对任意高完备行假设有同一左逆判据。

由[第59轮修正](../04_审计/Round59Correction.md)，若 $G$ 或 $F$ 所在原子有一个平稳子集承载任一变长严格短共尾表，则该子集属于对应测度。因此高的行排除其原子上每个平稳子集有这样的表。对 $F$ 反过来也可在不选择表长的情况下得到一个检验。若 $T\in F$ 且给出在各 $x\in T$ 上的一个无界集 $Y_x\subseteq x$，则高支下
$$
                         \operatorname{otp}(Y_x)=x
                         \quad(F\text{ 几乎处处}).\tag{6}
$$
否则按各自唯一递增枚举即违反 (2)。同式在高 $G$ 上成立。这里没有说 $x$ 在外部为正则基数。

## 4　允许函数加任意有限序数参数仍不能使 $z$ 奇异

设端点成立。以下条件等价。

* $a(F)=j(M)$。
* 存在一张允许函数 $b$，以及 $C$ 以下有限个任意序数参数，其中可包括 $z$，使得 $b$ 在这些参数处的值为从某个 $d<z$ 到 $z$ 的共尾映射。
* 存在一个 $y\in[z,C)$，使得 $J_y\cap z$ 在 $z$ 内共尾。

第二项可把函数写成允许的若干元序数值表，附上允许的长度函数，或在固定集合类型内写成序列值的函数。越界输入填零或空函数即可。第一项推第二项只用一份允许的联合见证。在 $F$ 上有长度 $\kappa_1$ 的共尾表，$F,C,\kappa_1$ 有序数输入，故可取一份允许的表。其合格集允许且属于 $F$，必含 $z$。这里 $\kappa_1<z$。

反过来，按[有限联合分量](TerminalProjection49.md)将所有参数和 $z$ 编为 $y<C$。$y\ge z$，因为解码允许且 $z\in D_0$。记 $p$ 为取出 $z$ 的投影。于是 $p_*E_y=F$。把长度、目标、共尾、函数值域各项要求同时写成一个合格集 $Y\subseteq C$。因使用允许的表及投影，$Y$ 允许，且 $y\in Y$，故 $Y\in E_y$。于是在 $p\,''Y\in F$ 上，对每个 $x$ 取
$$
                \min\{v\in Y:p(v)=x\}
$$
所在行的共尾列。得到 $\mathsf L(F)$，由 (2) 得第一项。第三项与第一项等价已由[第57轮](FibreCofinality57.md)证明。注意若 $d$ 很大，不能直接把第二项整列的值都放入 $J_y$，这里先把表沿纤维下降。

因此高支下，任一用允许函数和有限个任意 $C$ 以下序数参数给出的 $z$ 的无界子集都具有序型 $z$。若有一张这样的表把某个 $b<z$ 满射到 $z$，也立即与 (2) 冲突。

本篇使用含 $j$ 分离替代形成 $b$ 及所需限制图，初等性只用于纯公式。未用 AC、DC、可数选择、任意序数族的代表截面或全域真谓词。
