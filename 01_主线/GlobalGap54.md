# 第54轮　全部非末段分量的严格界与整表的逐点重合判据

2026-12-29　[首次保长秩](FirstFullRank54.md) · [共同求值集的同构类证明](CommonHull53.md) · [两次像的上游复核](../04_审计/第48与49轮独立复核/04_下游逐篇复核.md)

## 1　精确的商长跳跃

沿用 $T_{\rm set}^j$ 的指定层。$C=r_\beta$，$\vec E=(E_x:x<C)$，$z$ 是最大公共点。先看端点 $Q=j(C)$。有
$$
\boxed{\quad
      x<z\Longrightarrow \Lambda_C(E_x)<j(M),\qquad
      z\le x<C\Longrightarrow\Lambda_C(E_x)=j(C).
      \quad}\tag{1}
$$
新处是左侧覆盖了**所有** $x$，不要求 $x\in D_0$，也不要求先有 $x\in J_z$。在内部，原有全部 $\Lambda_x\le Q<j(M)$。

**证明。** 固定 $x<z$，用 [有限联合分量](TerminalProjection49.md) 的允许有序对编码把 $(x,z)$ 编为一个 $y<C$。若 $y<z$，允许的第二投影在 $z$ 以下取到 $z$，违反 $z$ 对允许函数闭合。因此 $y\ge z$。$x,z\in J_y$，$L_y(t(y))=z$。设 $r$ 为 $x$ 在 $L_y$ 下的原像，则 $r<t(y)$ 且 $P_{E_y}(r)=E_x$。按[前篇第5节](FirstFullRank54.md)，$\Lambda_C(E_x)<j(M)$。右侧为原有精确二分。

还可完全确定各尾段分量内的投影商长。对任意 $y\ge z$，
$$
 \Lambda_C(P_{E_y}(r))=
 \begin{cases}
 \text{某个小于 }j(M)\text{ 的序数},&r<t(y),\\
 Q,&t(y)\le r<Q .
 \end{cases}\tag{2}
$$
在端点下第一行由前篇，内部由投影嵌入和 $Q<j(M)$。对第二行若有例外，取以 $E_y,Q,C,t(y)$ 唯一定义的最小违反者。它是允许秩，故实际点 $L_y(r)\ge z$，其分量的商长正是 $Q$，与违反定义冲突。由唯一的满长闭无界投影可知 $\max\mathcal B_{E_y}=t(y)$。未由第二行推出所在同构类相同。

## 2　在端点识别两张表相同的全部位置

用 $k=j(J)$ 及 $\vec E^{(2)}=k(\vec E)$。在端点有
$$
 \boxed{\quad
 E_x^{(2)}=E_x\quad\Longleftrightarrow\quad
 a(E_x)<j(s)\qquad(x<C).
 \quad}\tag{3}
$$
对 $x<z$ 总成立。特别地
$$
    k(\vec E)\restriction z=\vec E\restriction z,\qquad
    E_{k(x)}=k(E_x)=(k\restriction C)_*E_x\quad(x<z).\tag{4}
$$
最后的下标用 $k(x)<z$，因 $z$ 是 $k\restriction C$ 的闭合点。

**证明。** 所有 $E_x$ 的商长至多为 $Q$。把[共同求值集第2节](CommonHull53.md)的同构类论证同时用于商长 $\le Q$ 的全族，$k_2$ 仍固定 $Q$，每一项的商长仍严格低于 $j^2(M)$。因而类数 $<\kappa_2$。用 $M$ 上高完备测度良序的 **两次** 普通像及 $C,Q$ 取得这些类的二次序数输入枚举。这里 $Q=j(C)=r_{j(\beta)}$，$j(\beta)<\kappa_2$，$Q$ 本身有二次序数输入。每一类亦有二次序数输入。同类中恒等秩唯一确定测度。由
$$
        \mathcal O^{(2)}\cap j(C)=\mathcal O\cap j(s)
$$
得 $E_x$ 有二次序数输入恰当 $a(E_x)<j(s)$。当它有该输入时，对二次允许测试按原点判据检验，再用二次允许分离得 $E_x=E^{(2)}_x$。反向由 $E^{(2)}_x$ 有二次序数输入。对 $x<z$，式 (1) 及 $j(M)<j(s)$ 保证该条件。低商长补证转移一次给 $k(E_x)=(k\restriction C)_*E_x$，再用
$k(\vec E)(k(x))=k(E_x)$ 完成 (4)。没有将 (4) 的最后一式无条件扩至尾段。

## 3　每个前缀还有统一的正则上界

端点中对任意 $d\in D_0\cap z$，$k(d)=d$，由 (4) 有
$$
 k(\vec E\restriction(d+1))=\vec E\restriction(d+1).
$$
于是 $\sigma_d=\sup\{\Lambda_C(E_x)+1:x\le d\}\le j(M)$ 被 $k$ 固定。故 $\sigma_d<j(M)$，因为 $k(j(M))=j^2(M)>j(M)$。取一个 $b<\kappa_1$ 使 $r_b>\sigma_d$，即可用**同一个**正则基数界住此整个前缀。任给 $x<z$，有这种前缀包含 $x$，因为端点的 $z$ 是极限下标。全部前缀一起不可得这样的严格界，原有的公共点商长在 $j(M)$ 共尾。

全篇只用纯集合参数初等性和指定层上的分离替代、点判据与已证商结论。未用 AC、DC、可数选择、商截面或一般超幂初等性。式 (1) 是端点的必要条件，尚未构成与 P 的冲突。
