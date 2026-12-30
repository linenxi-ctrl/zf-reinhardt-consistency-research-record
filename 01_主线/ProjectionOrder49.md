# 第 49 轮　推前的秩顺序和闭无界测度的投影

2026-12-29　[方向 CY1、DN1 至 DR1](../work/49_directions.md) · [单个推前与序嵌入](TerminalProjection49.md) · [移秩](ClubTransfer49.md) · [高完备乘积](ProductPullback49.md)

## 1　公理与范围

**第 2 至 4 节为 ZF 中有明确输入的结构定理。第 5 节以后用于完整目标。** 前半部分只用 ZF、所给底集的正则性、超滤子的完备性及函数商良序性。后半部分另用 $T_{\rm set}^j$ 的临界点、纯公式初等性、含 $j$ 的分离和替代、指定层和完整目标此前的推论。均不用 AC、DC、可数选择、序数族选择或商截面。下文不假定包含全部闭无界集的超滤子必正规。

设 $B$ 是正则不可数基数，$G$ 是 $B$ 上 $B$ 完备超滤子。设 $B^B/G$ 为良序，写 $\Xi=\Lambda_B(G)$，$a(G)=q_G(\mathrm{id}_B)$。对 $t<\Xi$ 定义
$$
 P_G(t)=g_*G,\qquad T_f^G(t)=q_G(f\circ g)
        \quad(q_G(g)=t),\qquad
 \mathcal B_G=\{t<\Xi:P_G(t)\text{ 含全部闭无界集}\}.
$$
同秩的 $g$ 逐项给相同结果，以上均为唯一值关系。秩 $t$ 处的保序映射 $i_{G,t}$ 是从 $P_G(t)$ 的函数商到 $G$ 的函数商，用 $f\mapsto f\circ g$ 给出，其值域正是 $\{T_f^G(t):f:B\to B\}$。因此对应推前的函数商自动良序。

## 2　公共闭点与下一点

对每个 $t<\Xi$，
$$
 \boxed{\quad
 \sup\{T_f^G(t):f:B\to B\}
       =\min((\mathcal B_G\setminus(t+1))\cup\{\Xi\}).
 \quad}                                                             \tag{1}
$$
$\mathcal B_G$ 是全部 $D^\sharp_G$ 的交，其中 $D$ 遍历 $B$ 的闭无界集，因此按[移秩引理](ClubTransfer49.md)是闭集。若 $t<v\in\mathcal B_G$，只取两个秩的代表 $g,h$。模 $G$ 有 $g(x)<h(x)$，且 $h(x)$ 位于 $f$ 的闭合点集。因此 $T_f^G(t)<v$。另一方面，左侧上确界 $w$ 是无最大元的值集之上确界。对任一闭无界 $D$，把任何一个 $f$ 后接 $D$ 的严格下一点函数，就得到一个更大的值，仍在该值集中且属于 $D^\sharp_G$。若 $w<\Xi$，闭性给 $w\in D^\sharp_G$。对全部 $D$ 成立即证 (1)。

在指定层上若 $B>\delta$，取任一 $H=P_G(t)$，则 $\operatorname{cf}(\Lambda_B(H))\ge\delta$。证明同[商长共尾度下界](QuotientEdge49.md)式 (10)，若有长度至多 $\eta$ 的共尾秩表，一次低秩命中并逐点取后继值的上确界就能严格超过这些秩。因此 $\mathcal B_G$ 中每个有直接前驱的点的共尾度至少为 $\delta$。这是借用了指定层的附加推论。

## 3　超过恒等秩后，推前保持全部函数商

现在设 $G$ 含全部闭无界集。则
$$
 \boxed{\quad \max\mathcal B_G=a(G),\qquad
 t\ge a(G)\ \Longrightarrow\
 \Lambda_B(P_G(t))=\Xi,\quad i_{G,t}=\mathrm{id}_\Xi,\quad
 a(P_G(t))=t .\quad}                                               \tag{2}
$$

取 $q_G(g)=t$。若 $t>a(G)$，则模 $G$ 有 $x<g(x)$，故 $g(x)$ 不是 $g$ 的闭合点。这证明 $P_G(t)$ 不含全部闭无界集。$P_G(a(G))=G$，所以得到最大元。

若 $t\ge a(G)$，令 $A$ 是 $g$ 的非零极限闭合点集与 $\{x:x\le g(x)\}$ 之交，$A\in G$。在 $A$ 上 $g$ 严格递增，因为 $x<y$ 时 $g(x)<y\le g(y)$。用偏逆并在其余位置补零，得 $u:B\to B$，$u\circ g=_{G}\mathrm{id}_B$。所以 $i_{G,t}$ 每个商秩都有原像，具体地 $h$ 的秩由 $h\circ u$ 的秩送得。良序同构给 (2)。相反 $t<a(G)$ 时由闭合点比较，
$$
                 \Lambda_B(P_G(t))\le a(G)<\Xi .                    \tag{3}
$$
在 (3) 处不能声称 $\Lambda_B(P_G(t))>t$。秩 $t$ 是 $i_{G,t}$ 在 $a(P_G(t))$ 处的值，未必等于该输入。

还有两个推论。若有另一含全部闭无界集的测度 $H$ 与 $G$ 双向函数投影，则两个方向的商序嵌入给 $\Lambda_B(H)=\Xi$，由 (2)、(3) 可知 $H=G$。另外，对任意 $t\ge a(G)$ 和 $r<\Xi$，
$$
                     P_{P_G(t)}(r)=P_G(r).                           \tag{4}
$$
这由复合推前和 $i_{G,t}=\mathrm{id}$ 得到。换言之，从恒等秩起，所有这些不同推前在同一个秩处都给同一测度。

## 4　正规极限中的严格退缩

另设 $\Xi$ 为正则基数，$D$ 为 $\Xi$ 上正规非主 $\Xi$ 完备超滤子。置 $H=R_G(D)$，即 $A\in H\iff A^\sharp_G\in D$。由移秩引理 $H$ 含全部闭无界集。若 $g$ 在 $H$ 下退缩，则 $\{t:T^G_g(t)<t\}\in D$，有唯一 $r<\Xi$ 使 $T^G_g(t)=r$ 在 $D$ 大集上成立。并有
$$
                            g_*H=P_G(r).                             \tag{5}
$$
给定 $A\subseteq B$，$T_g^G(t)=r$ 时，$A\in P_G(r)$ 等价于 $g^{-1}[A]\in P_G(t)$。取 $D$ 判断即得。对应 $q_H(g)\mapsto r$ 是从 $a(H)$ 到 $\Xi$ 的严格保序映射，使用[移秩式 (3)](ClubTransfer49.md)或两张函数同时比较即可。因此 $a(H)\le\Xi$。若 $a(H)<\Xi$，则 (3)、(5) 使每个这样的 $r<a(G)$，故 $a(H)\le a(G)$。得到
$$
             a(R_G(D))\le a(G)\qquad\text{或}\qquad
             a(R_G(D))=\Xi.                                        \tag{6}
$$
这里的 $a(H)$ 及 (3) 要求 $H$ 的函数商良序，在指定层由高完备性保证。没有一并选取 $q_H(g)\mapsto g$。

## 5　应用到 $J_z$

在完整目标的两栏都令 $F=E_z$，取 $x\in J_z,\ x\ge z$。由[实际求值同构](QuotientEdge49.md)有允许函数 $g$ 使 $g(z)=x$，秩 $t\ge a(F)$。由单秩推前 $P_F(t)=E_x$，再由 (2) 有
$$
            a(E_x)=t,\quad J_x=J_z .
$$
后式因为 $g$ 在其闭合点集与 $g\ge\mathrm{id}$ 的交上严格递增，此集允许且含 $z$，由偏逆可读回 $z$，两向复合给相等。结合[尾段的唯一投影秩](TerminalProjection49.md)，对任意 $x\ge z$，有
$$
 x\in J_z
  \quad\Longleftrightarrow\quad E_x=P_F(a(E_x))
  \quad\Longleftrightarrow\quad t(x)=a(F)\ \text{且相应投影在大集上单射},
                                                                    \tag{7}
$$
其中 $t(x)$ 满足 $P_{E_x}(t(x))=F$。中项推左项须用 $a(E_x)\in\mathcal O$。取允许代表得到 $x'\in J_z$ 且 $E_{x'}=E_x$。还需验证 $x=x'$，不能仅由相同测度推出。由中项及 (2) 的逆函数，$E_x$ 可经一个在大集上单射的函数投向 $F$，其对应秩按 (4) 及唯一性为 $t(x)$。该秩允许，取允许代表 $f$，则 $f(x)=z$，且 $f$ 仍在 $E_x$ 大集上单射。要在实际点 $x$ 反解，单射大集应允许。对任意一张在 $E_x$ 大集上单射的 $f$，其逆可由纯存在公式
$$
            \exists u:B\to B\quad u\circ f=_{E_x}\mathrm{id}
$$
取出，若 $f$ 仅允许而无序数输入，则改用下面的联合形式取得允许见证。这里 $B=C$。对 $E_x,F,C,t(x)$ 同时要求存在 $f,u$ 满足 $q_{E_x}(f)=t(x)$ 和该逆公式，参数均有序数输入表示。取一个允许元组，按点判据即得 $f(x)=z,\ u(z)=x$，完成 (7)。反向由 (2)、(4) 或相同逆函数构造。实际上一旦存在上述单射投影，$t(x)=a(F)$ 随之成立，故该等式在最右项可省。没有断言只靠 $t(x)=a(F)$ 就有单射投影。

## 6　端点的单一源宽度

另假设 $Q=j(C)$。取[移动秩式 (8)](ClubTransfer49.md)的 $B=r_a<M$ 和 $G$，有 $\Lambda_B(G)=C$，$S_\kappa^B\in G$，$q_G(J\restriction B)=z$。因为 $G$ 有序数输入表示，$a(G)<s$。若 $r<a(G)$，由 (3) 和[商长禁区](ProductPullback49.md)有 $\Lambda_B(P_G(r))<M$。若另有 $r\in\mathcal B_G$，则该推前也被 $j$ 固定。它集中于某一个共尾度层，因 $B$ 以下共尾度层数小于 $B$。用[移动共尾度判据](ProductPullback49.md)式 (6) 得该层被 $j$ 固定，再用闭合点集即得测度固定。因此 $P_G(r)$ 含 $j$ 的固定点集。给定任意 $q_G(f)=r$，有 $j\circ f=_{G}f$，所以[逐秩比较式 (3)](ProductPullback49.md)给 $h(r)=r$。由于 $r<a(G)<s<h(M)$，
$$
             \mathcal B_G\cap a(G)\subseteq M,\qquad
             r<a(G)\ \Longrightarrow\ \Lambda_B(P_G(r))<M .        \tag{8}
$$
这没有证明 $a(G)<M$。若 $a(G)>M$，则 (1) 在 $M$ 处的下一点是 $a(G)$，因此 $\delta\le\operatorname{cf}(a(G))<M$。若 $a(G)=M$，(8) 不排除从下方共尾的闭点。

取 $D=N=E_s$，由 (6) 得 $a(R_G(N))\le a(G)$ 或 $a(R_G(N))=C$。两者未作判定。不能从前者直接推出 $\Lambda_B(R_G(N))<M$。
