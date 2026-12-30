# 第 48 轮　重复的种子测度迫使商序型处不连续

2026-12-29　[方向 M](../work/48_directions.md) · [第 45 轮商序](SingularSeedRank.md) · [首次下降的回读](SeedRecovery48.md)

## 1　范围与主要结论

**公理与状态。** 以下为完整 $T_{\rm set}^j$ 在指定层上的推论。原始输入是 ZF、含 $j$ 的分离与替代、带集合参数的纯公式初等性和临界点。第 2、3 节只另需一条已给定的正则列及其取像等式。第 4 节对任意种子排除小共尾度时另用指定层的命中引理、$\delta=\eta^+$ 及 $\Theta(V_\eta)=\delta$。若只排除 $\beta=\kappa$，可直接沿用首次下降的共尾度下界。第 5 节应用[首次下降判据](SingularSeedRank.md)和前轮已证的参数性质。全篇不用 AC、DC、可数选择、序数族选择、商截面、一般超幂的 Łoś 定理或未给出的后继正则性。$U_b$ 不要求正规。

取 $\kappa=\operatorname{crit}(j)$，$\kappa_1=j(\kappa)$。从零起列举固定的 $\delta=\eta^+$ 以上的正则基数 $r_i$。记
$$
\vec r=\langle r_i:i<\kappa\rangle,\quad
M=\sup_{i<\kappa}r_i,\quad R=r_\kappa,\quad
P=\prod_{i<\kappa}r_i .
$$
因 $\delta$ 固定，$j(\vec r)(c)=r_c$ 对所有 $c<\kappa_1$ 成立，且 $r_i$ 在 $i<\kappa$ 时固定。对 $b<\kappa_1$，置
$$
U_b=\{X\subseteq\kappa:b\in j(X)\},\qquad
q_b:P\longrightarrow\chi_b=\operatorname{otp}(P/U_b)
$$
为从零开始的商秩映射。定义
$$
L_b=\{j(f)(b):f\in P\}\subseteq r_b .
$$
值由商类唯一决定且反映严格序，所以 $\operatorname{otp}(L_b)=\chi_b\le r_b$。$q_b$ 满射且 $q_b(f)<q_b(g)$ 当且仅当 $\{i:f(i)<g(i)\}\in U_b$。

**定理。** 对每个 $\kappa\le b<\kappa_1$，
$$
\boxed{\quad \sup j\,''\chi_b<j(\chi_b),\qquad
          R\le\operatorname{cf}(\chi_b)\le\chi_b\le r_b .\quad} \tag{1}
$$
特别地，$\chi_\kappa=R$。因而在第 47 轮的二分中，$\beta=\kappa$ 被排除，剩下 $\beta>\kappa$。首次下降满足
$$
\operatorname{cf}(s)=\operatorname{cf}(\chi_\beta)
      =r_\gamma\quad\text{对某个 }\kappa\le\gamma<\beta. \tag{2}
$$
这是关于两个层次的商序的结论。没有按照共尾列取代表，亦不需要从测度中读出逐端点共尾列。

## 2　用 $j(U_b)$ 同时固定测度的判断

固定一个 $b\in[\kappa,\kappa_1)$。$U_b$ 是 $\kappa$ 上的非主 $\kappa$ 完备超滤子，含所有尾段。对任一给定长度小于 $\kappa$ 的成员列取像，它的全部下标固定，故交的像含 $b$。取像一个单点只得相应单点，而 $b\notin j\,''\kappa$。这些纯集合性质转移后，$D=j(U_b)$ 是 $\kappa_1$ 上的非主 $\kappa_1$ 完备超滤子，含所有尾段。

**引理 1。** 令
$$
B_b=\{c<\kappa_1:U_c=U_b\}.
$$
则 $B_b\in D$。

**证明。** 函数 $c\mapsto U_c$ 可以用集合参数 $j\restriction\mathcal P(\kappa)$ 形成。其值域 $\mathcal A$ 是 $\mathcal P(\mathcal P(\kappa))$ 的子集。以各值首次出现的位置良序 $\mathcal A$，得到一份已经给出的枚举。该枚举的序型小于 $\kappa_1$。理由是 $\kappa_1$ 满足对每个 $a<\kappa_1$ 都有 $\Theta(V_a)<\kappa_1$，见[低秩界](CalibrationH1.md) §5.4 或下段。若枚举至少有 $\kappa_1$ 项，将前 $\kappa_1$ 项反解就有 $V_{\kappa+3}$ 的子集满射到 $\kappa_1$，不可能。

这里甚至只需 $\kappa_1$ 不能注入 $\mathcal P(\mathcal P(\kappa))$。直接验证如下。$j$ 逐点固定 $V_\kappa$，因为在 $\kappa$ 以下按秩归纳，$j(V_\alpha)=V_\alpha$ 且逐元素检查子集即可。对 $i<\kappa$，若 $\kappa$ 能注入 $\mathcal P(\mathcal P(i))$，逆映射给从 $V_\kappa$ 中一个固定且逐点固定的集合满射到 $\kappa$ 的函数。其像在同一域逐点值不变，却满射到 $\kappa_1$，矛盾。这里 $i$ 以上有有限秩余量，因 $\kappa$ 为极限序数。把“每个 $i<\kappa$ 都没有这种单射”作为纯公式取像，在 $i=\kappa<\kappa_1$ 即得所需断言。

由 $D$ 的 $\kappa_1$ 完备性，枚举中有一个值 $E$ 使 $A=\{c:U_c=E\}\in D$，否则所有纤维补集取交将是空集。任给 $X\subseteq\kappa$，
$$
X\in U_b\iff j(X)\in j(U_b)=D .
$$
在 $A$ 上，$c\in j(X)$ 当且仅当 $X\in E$。因此 $X\in E$ 当且仅当 $X\in U_b$。由外延，$E=U_b$。这没有在不可良序的 $\mathcal P(\kappa)$ 上对 $D$ 取交。$\square$

## 3　像乘积中一张严格上界函数

取 $I=B_b\cap(b,\kappa_1)\in D$。对每个 $c\in I$，
$$
\operatorname{otp}(L_c)=\chi_c=\chi_b\le r_b<r_c .
$$
中间等式仅由同一源乘积、同一超滤子得到。$r_c$ 正则，故 $L_c$ 的全体元素在 $r_c$ 内有一个严格上界。定义
$$
t(c)=\begin{cases}
\sup\{v+1:v\in L_c\},&c\in I,\\
0,&c\notin I .
\end{cases} \tag{3}
$$
对每个 $c\in I$ 用 $L_c$ 的唯一递增枚举检验这个上界，不选取任何 $v$ 的代表。$r_c$ 为无限初始序数，故所有 $v+1<r_c$；枚举长度小于 $r_c$，故 $t(c)<r_c$。从而 $t\in j(P)$。式 (3) 只需集合 $j\restriction P$、分离和替代。

对任一 $f\in P$ 和同一个 $I$ 中的每个 $c$，有 $j(f)(c)<t(c)$。对商秩的纯集合特征取像，得到
$$
j(q_b)(j(f))<j(q_b)(t)<j(\chi_b).
$$
左项为 $j(q_b(f))$。因为 $q_b$ 满射，逐个 $\xi<\chi_b$ 便有 $j(\xi)<j(q_b)(t)$。因此
$$
\sup j\,''\chi_b\ \le\ j(q_b)(t)\ <\ j(\chi_b). \tag{4}
$$
这里只需证明每个 $\xi$ 满足同一不等式。量词顺序是先固定 $t$，后给定任意 $\xi$，再对该 $\xi$ 的非空纤维作一次存在消去。

## 4　由不连续性确定下界

$\chi_b$ 是非零极限序数。恒零函数存在，逐点取后继仍在 $P$ 中且严格提高商秩。令 $\tau=\operatorname{cf}(\chi_b)$。若 $j(\tau)=\tau$，固定一张严格递增共尾映射 $h:\tau\to\chi_b$。$j(h)$ 共尾于 $j(\chi_b)$，$j\,''\tau$ 在 $\tau$ 中共尾，故 $j\,''\chi_b$ 在 $j(\chi_b)$ 中共尾，违反 (4)。所以 $j(\tau)>\tau$。

还需排除 $\tau$ 是小的移动正则基数，不能只从移动性跳到 $\tau\ge R$。以下给出独立证明。若 $\tau<\delta$，一条到 $\chi_b$ 的共尾映射可重排为长度 $\eta$，因 $\delta=\eta^+$。利用[命中引理](SmallProjection.md) §2，对相应的 $\eta$ 个秩纤维取一张以 $V_\eta$ 的子集为定义域的表，命中每个纤维。保留合法函数输出。对每个 $i<\kappa$，全部输出在 $i$ 处的后继值的序型小于 $\Theta(V_\eta)=\delta<r_i$，故其上确界小于 $r_i$。取这些上确界组成 $g\in P$，它逐点严格超过全部输出。于是 $q_b(g)$ 超过共尾秩集，矛盾。该步只使用命中表的整个值域，不需要抽选函数。于是 $\tau\ge\delta$。

若 $\delta\le\tau<R$，由 $\tau$ 正则，它是 $\delta$ 或某个 $r_i$（$i<\kappa$）。这些正则基数全被 $j$ 固定，亦与上段的 $j(\tau)>\tau$ 矛盾。这就证明了 (1)。对首次下降本身，$\operatorname{cf}(\chi_\beta)\ge\delta$ 已由[首个缺口](FirstUnsupportedSeed.md)及[第 45 轮](SingularSeedRank.md)得到，可直接使用，无须上述一般小共尾度论证。

## 5　对原分支的判定

把 (1) 应用于 $b=\kappa$ 即得 $\chi_\kappa=R$，由[第 47 轮二分](Round47Summary.md)得 $\beta>\kappa$。把它应用于 $b=\beta$，由 $\chi_\beta<s<r_\beta$ 得 (2)。另由[回读定理](SeedRecovery48.md) §5，有 $R<\chi_\beta$ 且 $U_\beta$ 不正规，并存在一个投影 $a_*U_\beta=U_\kappa$。不能由 (2) 推出 $\gamma=\kappa$，也不能从大共尾度得到一批代表。

整个论证可压缩为首次下降处的一次反证。若 $\beta=\kappa$，旧结果给 $\delta\le\operatorname{cf}(\chi_\kappa)<M$，故该共尾度固定。引理 1 与 (3)–(4) 却迫使它移动。这是与逐端点统一化独立的新矛盾，仅排除了这个分支。


## 6　像商中的精确位置

**范围。** 方向 N 的前半只用第 1 至 4 节，不增添任何选择原则。此处仍取任意 $b\in[\kappa,\kappa_1)$。记 $\chi=\chi_b$，$\tau=\operatorname{cf}(\chi)$，$D=j(U_b)$。

**命题。** 式 (4) 的第一处不等号可加强为等号，
$$
j(q_b)(t)=\sup j\,''\chi . \tag{5}
$$
对 $c\in I$，$t(c)$ 是 $L_c$ 的上确界，且 $\operatorname{cf}(t(c))=\tau$。

**证明。** $L_c$ 的序型是非零极限 $\chi$，所以无最大元，式 (3) 在这些位置正好取到上确界。其唯一递增枚举 $\ell_c$ 是从 $\chi$ 到 $t(c)$ 的共尾序嵌入，因而共尾度相同。这里可以按 $c$ 同时收集所有 $\ell_c$，它们不以代表列为值。

任给 $\zeta<j(q_b)(t)$，由 $j(q_b)$ 满射，只取一个 $g\in j(P)$ 使 $j(q_b)(g)=\zeta$。在 $A=I\cap\{c:g(c)<t(c)\}\in D$ 上令
$$
\xi_c=\min\{\xi<\chi:g(c)<\ell_c(\xi)\}.
$$
因 $\kappa_1<R\le\tau$，$\xi_*=\sup_{c\in A}\xi_c<\chi$。此时才取一个 $f\in P$ 满足 $q_b(f)=\xi_*$。在 $A$ 上由 $U_c=U_b$，有
$$
g(c)<\ell_c(\xi_*)=j(f)(c).
$$
故 $\zeta<j(\xi_*)$，配合 (4) 得 (5)。$\square$

特别地，若 $h:\tau\to\chi$ 递增、连续、共尾，令 $d_\tau=\sup j\,''\tau<j(\tau)$，则
$$
j(h)(d_\tau)=\sup j\,''\chi=j(q_b)(t). \tag{6}
$$
严格界来自 $\tau\ge R$ 为正则且 $\tau<j(\tau)$，后者已由 §4 证明。$h$ 可取给定严格递增共尾列的连续化，非零极限下标取前段之并，零及后继下标保留原值。由 $\tau=\operatorname{cf}(\chi)$ 各项仍低于 $\chi$。式 (6) 对比的是两个序数下标。它没有把 $h$ 化成坐标函数间的变换。


## 7　不计数超滤子值域的第二个证明

**方向 R。** 本节只对种子 $U_b$ 证明引理 1。使用 ZF、集合限制图、纯公式初等性及临界点，不调入额外选择或一般超积。若改用任意完备超滤子，保留 §2 的原证明。这个证法将大集的产生缩为一个纯公式的转移。

对任意 $i<\kappa$ 及 $F:\kappa\to\mathcal P(\mathcal P(i))$，$E=j(F)(b)$ 属于 $\mathcal P(\mathcal P(i))$，因而由 $j$ 固定。转移等值纤维的定义可得
$$
\{v<\kappa:F(v)=E\}\in U_b .
$$
所以带参数 $\kappa,U_b$ 的纯公式
$$
\forall i<\kappa\ \forall F:\kappa\to\mathcal P(\mathcal P(i))\
\exists E\in\mathcal P(\mathcal P(i))\
     \{v<\kappa:F(v)=E\}\in U_b
$$
成立。对整句取像，代入 $i=\kappa<\kappa_1$ 和实际集合函数 $F(c)=U_c$，直接得到一个 $D=j(U_b)$ 大的常值纤维。逐个 $X\subseteq\kappa$ 检验常值正是 $U_b$，同 §2。这里 $F(c)=U_c$ 在转移**之后**代入，不主张它是某个源表的像。这个顺序使证明既不依赖超滤子计数，也不要求从一个像集合的成员反求点像。
