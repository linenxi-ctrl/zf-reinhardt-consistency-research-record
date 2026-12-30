# 第63轮　用联合函数商检验相对闭点

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [相对闭点](RelativeClubs62.md) · [变长表](VariableLadders62.md) · [非末点界](GlobalGap54.md) · [投影闭点](ProjectionOrder49.md)

## 1　纯集合的判据

令 $C$ 为不可数正则基数，$D$ 为其上的 $C$ 完备超滤子，完整商良序。给定 $t=q_D(d)$ 满足 $F=d_*D$ 含 $C$ 上全部闭无界集。假设 $F$ **没有**[第62轮](VariableLadders62.md)的变长表。这一节不调用 $j$。写
$$
   T^D_h(r,t)=q_D\big(u\mapsto h(g(u),d(u))\big)
          \qquad(q_D(g)=r,\ h:C^2\to C).
$$
称 $0<c<t$ 为相对于 $t$ 的闭点，若
$$
       \forall r<c\ \forall h:C^2\to C\quad
                T^D_h(r,t)<t\ \Longrightarrow\ T^D_h(r,t)<c .
$$
记相对闭点集为 $\mathcal C_D(t)$。条件可以只测试在第二输入 $w>0$ 时恒满足 $h(v,w)<w$ 的函数，将其余输出改为零即可。此相对闭点集包含于普通 $\mathcal B_D\cap t$。事实上 $t$ 是普通投影闭点。对任一 $r<c$ 及任一一元后接函数 $f$，由 $t$ 的普通闭性得 $T_f^D(r)<t$，再由相对闭性得 $T_f^D(r)<c$。因此 $c$ 为非零极限。若 $c$ 非普通闭点，对某个闭无界集 $X$ 有 $X\notin P_D(c)$。取 $c$ 的一张代表 $a$，在 $a(u)\notin X$ 上令 $b(u)=\sup(X\cap a(u))$，余处填零。因 $c$ 至少为 $C$（否则常值后接即违反闭性），$D$ 几乎处处 $a(u)>\min X$。于是 $q_D(b)<c$，但把 $b$ 后接取 $X$ 的严格下一点，得到的秩不低于 $c$，矛盾。

对 $r<t$ 有
$$
 \boxed{\quad
 w_D(r,t):=\sup\{T_h^D(r,t):h:C^2\to C,\ T_h^D(r,t)<t\}
       =\min\big((\mathcal C_D(t)\setminus(r+1))\cup\{t\}\big).
 \quad}\tag{1}
$$
要点是左侧只用**一个**较低秩 $r$。先证对任意 $h:C^2\to C$ 及 $v<t$，
$$
 T_{\widehat h}^D(v,t)<t,\qquad
 \widehat h(a,x)=\sup\{h(b,x)+1:b\le a,\ h(b,x)<x\} .
 \tag{2}
$$
若右端达 $C$，约定填零，实际上对 $a,x<C$ 已有界。取 $q_D(g)=v$，在 $g(u)<d(u)$ 的大集计算。$d(u)$ 为非零极限。若在大集上 $\widehat h(g(u),d(u))=d(u)$，则在这些 $u$ 处就有一张长度 $g(u)+1<d(u)$ 的共尾表，越界项置零。对 $x=d(u)$ 在这个合格域的原像取最小 $u$，即得 $\mathsf L(F)$，矛盾。得 (2)。

左侧的值集没有最大元，因 $t$ 是极限，可在较低秩后接取后继。它含 $r$。若其上确界 $w<t$，对任一 $r'<w$ 取 $r'<v=T_f^D(r,t)<t$。任给 $T_h^D(r',t)<t$，它小于 $T_{\widehat h}^D(v,t)$，后者由 (2) 和合成是定义 $w$ 的值集成员。故 $w\in\mathcal C_D(t)$。任何严格大于 $r$ 的相对闭点都给同一值集的上界，完成 (1)。

## 2　下段的共尾度等式

将 $g,d$ 用规范配对编码为 $p$，$V=p_*D$，$d'$ 为第二投影，$\tau=q_V(d')$。则
$$
               \boxed{\quad\operatorname{cf}(w_D(r,t))
                         =\operatorname{cf}(\tau),\qquad
                         \tau\le w_D(r,t).\quad}\tag{3}
$$
因为沿 $p$ 的函数商保序嵌入把 $\tau$ 送至 $t$，且 $\tau$ 严格下方的像恰为 (1) 左侧的值集。该值集无最大，故 (3) 成立。对 $r=0$，
$$
 \operatorname{cf}\big(\min(\mathcal C_D(t)\cup\{t\})\big)
                  =\operatorname{cf}(a(F)).
$$
此时只用第二分量的函数，实现同一初段。没有声称保序嵌入在所有高共尾度点连续，等式针对的是**像的上确界**。

## 3　相对闭点与实际点精确对应

回到完整 $T_{\rm set}^j$，在高共尾端点 $a(F)<j(M)$ 取 $z\le y<C$，$D=E_y$，$t=t(y)$。此时 $t$ 为把 $D$ 投到 $F$ 的唯一秩，$L_y(t)=z$，$a(F)\le t<j(M)$。记 $D[\varnothing]$ 为第62轮只加末点参数的相对闭点集。则
$$
          \boxed{\quad L_y:\mathcal C_D(t)\ \simeq\
                                J_y\cap D[\varnothing].\quad}\tag{4}
$$

每个相对闭点都是普通投影闭点，故由[第49轮](LadderRanks49.md)有序数输入。若 $c\in\mathcal C_D(t)$，取 $x=L_y(c)$。若 $x$ 不相对闭，某个允许 $h$ 和某个 $v<x$ 满足 $x\le h(v,z)<z$。**改用满足这个条件的最小 $v$**，它由允许的 $h$ 及 $x,z$ 唯一确定，所以 $v\in J_y$。于是 $v=L_y(r)$，$r<c$。分别用 $c,r,t$ 的允许代表合成，由点判据得到 $c\le T_h^D(r,t)<t$，矛盾。

反之，$x\in J_y\cap D[\varnothing]$ 时，先由普通闭点对应取 $c<t$，$L_y(c)=x$。若相对闭性在商中失败，则存在 $r<c$ 和 $h:C^2\to C$ 使 $c\le T_h^D(r,t)<t$。对 $D,c,t,C$ 这些有序数输入的参数，用[单个存在见证](ClubWitness49.md)一起取得允许的 $h$ 及实现这三个秩的允许函数。这里要求存在的是一个联合元组，避免以仅允许的任意函数作为后续见证引理的输入。于 $y$ 处读取，得 $v<x$ 且 $x\le h(v,z)<z$，矛盾。由此证 (4)。

## 4　实际的严格不等式

设 $x<z$，$y$ 为 $(x,z)$ 的规范编码，$D=E_y$，$r,t$ 为两投影秩。则 $r<t=t(y)$，$P_D(r)=E_x$，所有秩均由这两个秩合成。若 $x\in D[\varnothing]$，有
$$
       r=\max\mathcal C_D(t),\qquad
       a(F)\le r<t<j(M),\qquad \Lambda_C(E_x)\le t .\tag{5}
$$
由 (4) 得 $r\in\mathcal C_D(t)$。用 (1) 和配对读回所有 $<t$ 的秩，得 $w_D(r,t)=t$。第一相对闭点至少为 $a(F)$，因为 $t$ 沿投影包含 $F$ 的全部严格退缩秩且相对闭点必须在这些秩之后。最后一式由普通投影闭点 $t$ 给出。对任意 $x<z$，即便 $x$ 不在相对闭点中，$\Lambda_C(E_x)\le t$ 也成立。

在同一个 $D=E_y$ 中若有 $x_0<x_1$ 均在 $J_y\cap D[\varnothing]$，令 $r_i=L_y^{-1}(x_i)$，将 $x_0,z$ 编为 $u$。则
$$
          \boxed{\quad a(F)\le t(u)\le w_D(r_0,t)
                                     \le r_1<t(y)<j(M).\quad}\tag{6}
$$
取两份允许投影并配对，推前正是 $E_u$，故 (3) 中 $\tau=t(u)$。由 (1) 得后面的不等式。特别在 $y$ 编码 $(x_0,x_1,z)$ 时可用 (6)。对任意给定的有限递增相对闭点列，依次合并坐标，可得 $t$ 的严格递增链。该链从下方增长，尚未构成下降。未证对不同函数商中的 $x_0<x_1$ 可直接比较 $t((x_0,z))$ 与 $t((x_1,z))$。

本篇未使用 AC、DC、可数选择或商截面，取像仅用纯集合公式。相对闭点的存在仍只在高支得到，(5)、(6) 暂未把 $j(M)$ 压低。
