# 第 49 轮　正规测度上的恒等秩与共同初段

2026-12-29　[方向 AC1、AQ1、AR1、AU1 至 AY1](../work/49_directions.md) · [尾段投影](TerminalProjection49.md) · [普通复合](CompositeClosure49.md)

## 1　公理与范围

**完整理论在指定层的必要条件。** 使用 ZF、含 $j$ 的分离替代、临界点与带集合参数的纯初等性。用指定层，$N=E_s$ 正规，$C$ 不可数正则且 $C$ 完备性只对长度严格小于 $C$ 的列，允许函数值与商秩的同构及最大公共闭点定理。无 AC、DC、可数选择、序数族选择或商截面。第 2、3 节只要求给定的这些参数和 ZF 的集合运算。第 4、5 节明确加入端点条件 $Q=j(C)$，不将它预设为真。

令 $z=\max D_0$。记 $p(\alpha)=\operatorname{otp}(\mathcal O\cap\alpha)$，$\epsilon:C\to\mathcal O\cap Q$ 是唯一递增枚举，故 $p(\epsilon(\xi))=\xi$。对 $y\ge z$，$J_y\subseteq C$ 共尾，序型恰为 $C$。记 $l_y:C\to J_y$ 为其唯一递增枚举。由[商序同构](QuotientEdge49.md)，
$$
       l_y(\xi)=g(y)\quad\text{只要 }g\text{ 允许且 }q_{E_y}(g)=\epsilon(\xi).
       \tag{1}
$$
整张 $l_y$ 由唯一序同构给出。没有选择右侧的函数。下文把所有 $y<z$ 的辅助函数任意统一补零或补空，在尾段上陈述等式。

## 2　位置达到实际点本身

记 $a_y=q_{E_y}(\mathrm{id}_C)$。对每个正规、非主、$C$ 完备超滤子 $F$，特别是 $N$，都有
$$
 \boxed{\quad F\text{ 几乎处处}\qquad
       \operatorname{otp}(J_y\cap y)=p(a_y)=y,\qquad
                 a_y=\epsilon(y).\quad} \tag{2}
$$
这里 $F$ 可以与不断变化的 $E_y$ 不同。

对所有 $y\ge z$，(1) 给 $l_y(p(a_y))=y$，故 $p(a_y)\le y$。由[尾段投影式 (1)](TerminalProjection49.md)有 $J_z\subseteq J_y$。取 $J_z$ 的递增枚举 $l_z:C\to J_z$。其非零极限闭合点集是闭无界集，故在 $F$ 中。对每个这样的 $y\ge z$，
$$
        l_z\,''y\subseteq J_y\cap y,\qquad
        y\le\operatorname{otp}(J_y\cap y)\le y .
$$
这证明 (2)。因此 (2) 实际对一个闭无界集上所有点成立，也适用于任何包含全部闭无界集的超滤子。无需在一张长表上反复使用正规性。

## 3　同时确定的一张序数表

对每个上述正规 $F$，有唯一严格递增 $L_F:C\to C$ 满足
$$
 \boxed{\quad F\text{ 几乎处处}\qquad
            l_y\restriction y=L_F\restriction y,\qquad l_y(y)=y.\quad} \tag{3}
$$
给定 $\xi<C$，由 (2) 当 $y>\xi$ 在该闭无界集上时，有 $l_y(\xi)<y$。正规性使该函数在一个 $F$ 大集上为常值，常值唯一。以此值作 $L_F(\xi)$，经唯一性替代得一张表。任意两处在对应两个大集之交上比较，得严格递增。对由表唯一定义的相等集作正规对角交，再与 (2) 的闭无界集相交，得到 (3)。对角交的证明是在失败点处取最小失败下标，不能将它改写为 $C$ 完备性允许 $C$ 项普通交。

紧接着有
$$
    J_z\subseteq\operatorname{ran}(L_F),\qquad
    \operatorname{ran}(L_F)=
    \{t<C:\{y\ge z:t\in J_y\}\in F\}.
    \tag{4}
$$
右侧等式可在 (3) 的大集上、限制 $y>t$ 后逐点检验。$J_z$ 的包含由每个 $J_y$ 都包含它。值域对任意允许 $g:C\to C$ 封闭，因为 $J_y$ 逐个对 $g$ 封闭。对每个 $\xi<s$ 有 $L_F(\xi)=\xi$，因 $s\subseteq J_y$。不声称 $L_F$ 本身允许，也不声称其值域在 $F$ 中。

令 $t(y)$ 为[尾段投影的唯一秩](TerminalProjection49.md)式 (5)。由 (3) 或由 $p(t(y))\le z<C$ 及 $F$ 的 $C$ 完备性，得唯一 $t_F\in\mathcal O\cap Q$，使
$$
             \{y>z:t(y)=t_F\}\in F,\qquad L_F(p(t_F))=z .
             \tag{5}
$$
给定任意一个固定允许函数 $g:C\to C$，若 $F=N$，则
$$
                    \{y>z:g(y)=z\}\notin N .
                    \tag{6}
$$
否则该函数在 $N$ 大集上退缩，允许的退缩集必须含 $s$，所以 $g(s)<s$。这是允许序数，允许集 $\{y:g(y)=g(s)\}$ 含 $s$ 因而属于 $N$，与 $z\ge s$ 冲突。即使 $z=s$ 也一样。故 (5) 不给出一张在大集上都实现这个秩的 **允许函数**。本论证没有排除非允许函数在不同测度下有同一秩。一个固定非允许函数即使实现了秩，也不能随意对它套用 (1)。

## 4　当 $Q=j(C)$ 时，恒等秩等于实际点的像

**另假定端点栏。** 这时 $h(x)=p(j(x))$ 对 $x<C$ 是严格递增的 $C\to C$ 映射，且 $h(x)\ge x$。若 $x<C$ 是共尾度至少 $\delta$ 的极限序数，便有
$$
           h(x)=\sup_{v<x}h(v). \tag{7}
$$
任取 $t\in\mathcal O\cap j(x)$，将表示它的源表限在 $x$ 内，得到 $t\in j(A)$，$A\subseteq x$ 大小小于 $\eta$。由共尾度条件 $A$ 在 $x$ 中有界，故 $t<j(v)$ 对某个 $v<x$ 成立。$j\,''x$ 因而在 $\mathcal O\cap j(x)$ 内共尾。对序型计算即得 (7)，无需假设 $j$ 在 $x$ 连续。

在 $h$ 的非零极限闭合点集与 $S_\theta^C$ 的交上，由 (7) 得 $h(y)=y$。$\theta=\operatorname{cf}(s)=r_\gamma>\delta$，该交属于 $N$。结合 (2)，
$$
 \boxed{\qquad
       Q=j(C)\ \Longrightarrow\
       \{y>z:q_{E_y}(\mathrm{id}_C)=j(y)\}\in N .
       \qquad} \tag{8}
$$
更精确地，(8) 的等式在某个闭无界集与 $\{\operatorname{cf}\ge\delta\}$ 的交上成立。注意 $h$ 并非允许函数，因为 $j(s)>C$，$p(C)=s$，且 $C\in\mathcal O$，故 $h(s)>s$。若 $h$ 允许，则其闭合点集含 $s$，再用 (7) 便有 $h(s)=s$。

固定一个 $\nu_n=\eta_n>\kappa_1$，令
$$
  \mathcal O_n=\{j(f)(u):f:\nu_n\to C,\ u<\nu_n\},\qquad
  h_n(x)=\operatorname{otp}(\mathcal O_n\cap j(x)).
$$
因 $j\,''C\subseteq\mathcal O_n\subseteq\mathcal O\cap j(C)$，$\operatorname{otp}(\mathcal O_n)=C$。$h_n:C\to C$ 的图由 $C,\nu_n$ 及低秩 $d_n=j\restriction V_{\nu_n+\omega}$ 定义。在源表和位置对上用 $d_n$ 作用于两表的比较关系，标记常值 $x$ 即可，详见[逐层比较](SeedCardinality.md)。所以单个 $h_n$ 允许。与 (7) 同样，每个 $h_n$ 在高共尾度处连续，因此
$$
         h_n(s)=s,\qquad h(s)>s .
$$
这些事实直接排除了由单层等式推断总层等式。只要每个 $x\in D_0$ 具有高共尾度，所有 $h_n(x)=x$ 都成立。未将严格直增的总 $h$ 或序列 $\langle d_n:n<\omega\rangle$ 当作允许参数。

## 5　源端的单一宽度与许多恒等秩

仍假设 $Q=j(C)$。任选 $a_0<\kappa$。下面的结论中有一个 $a\in(a_0,\kappa)$，$b=r_a$ 是可测后继基数。对 $N$ 几乎所有 $y$，在 **同一个** $b$ 上有 $b$ 完备均匀超滤子 $G$ 满足
$$
 \begin{gathered}
  \Lambda_b(G)=C,\qquad q_G(\mathrm{id}_b)=y,\qquad
  \operatorname{Fix}_j(b)\in G,\qquad S_{r_h}^b\in G\ \ (h<a),\\
  \exists t<y\quad P_G(t)\text{ 含全部闭无界集},\
               \Lambda_b(P_G(t))=C,\ S_\kappa^b\in P_G(t).
 \end{gathered} \tag{9}
$$
这里 $P_G$ 用底集 $b$ 定义。对每个 $y$ 可单独指定 $G$，并不预设已有一列投影函数。

证明如下。取一个同时满足 (5)、(8)、$\operatorname{cf}(y)=\theta$、$k(y)=y$ 的 $y>z$。这些要求的交属于 $N$，因 $k$ 的固定点集包含其闭合点与 $S_\theta^C$ 的交。对这一个 $y$ 取原始分解。在目标处 $E_y$ 宽度 $C$，$\Lambda_y=j(C)$，恒等秩 $j(y)$。$E_y$ 含 $P_k$ 因为它是含 $y$ 的允许测试。投影存在性在目标处由 $t(y)<a_y$ 和 $P_{E_y}(t(y))=E_z$ 见证，$E_z$ 属于 $\mathscr B$、集中在 $S_{\kappa_1}^C$，且 $\Lambda_z=j(C)$。在这些条件中，关于源端的常数 $C,y,\kappa$ 在目标分别使用 $j(C),j(y),\kappa_1$；固定点集由 $J=j\restriction V_L$ 取像为 $k$ 得到。底集宽度另按 $j(\vec b)(u)=C$ 读取，勿把 $C$ 与 $j(C)$ 混同。

由[源行读回](FixedComparison49.md) §5 同一等值纤维论证，$W$ 大集的有效行同时满足 (9)，并可要求宽度大于 $r_{a_0}$。这是一个有限交。于是对 $N$ 几乎所有 $y$，有某个 $a_0<a<\kappa$ 使 (9) 成立。逐 $y$ 取满足该纯集合条件的最小 $a$，再用 $N$ 的 $C$ 完备性得一个常值纤维。若需要，还可把 $h$ 限制为常数，因 $h<a<C$。没有要求原分解或其行族能同时选取。

删去 (9) 中的 $\operatorname{Fix}_j(b)\in G$，保留其他条件。所得定义中用 $C,\kappa,b$ 和 $h$ 作参数，均允许，因此满足该定义的 $y$ 集合属于 $N$ 蕴含它含有 $s$。所以同一 $b$ 上也有满足删减条件且恒等秩恰为 $s$ 的测度。若保留 $\operatorname{Fix}_j(b)$，本证明未给它的允许性，不能直接下传。

由于每个 $G$ 的恒等秩唯一，(9) 在一个固定 $b$ 上给出至少 $C$ 个不同的高完备测度。确实 $N$ 大集有序型 $C$，在一份既有的[高完备测度良序](MeasureCodes48.md)中取满足条件的最早一项即可。这并非 $C$ 到 $b^b$ 的单射。测度是 $\mathcal P(b)$ 的子集，不能把它降一级当作 $b$ 的子集。
