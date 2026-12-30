# 一次命中如何向后传播，以及任意长的连续漏猜区间

[真实历史的精确宽度](ActualWidths.md) · [定理 O、P](RightMap.md) · [低标记空交](NoMarkedBound.md) · [高源解码](HighTableEscape.md)

本篇仍在项目的 $\mathsf{ZF}(j)$ 下作纸面推导。先在选择两图前加一项高度要求。主结论是同一条实际历史对每个 OD 规则都有任意晚、任意长的连续漏猜区间。允许读到完整超滤子前缀，也允许猜任意未来右秩。结论不排除无穷多个间隔越来越大的命中。

## 1　先固定全部局部表，再选同一对图

记 $H=H(h)$、$I=[h,H)$、$R=R(h)$。固定[高源短表逃逸](HighTableEscape.md)中的高度要求。再考虑所有 OD 的部分函数
$$
g:I\times h\rightharpoonup I.
$$
它们构成一个集合。用集合满足关系为每个 $g$ 取一个首定义代码 $c_g$，编码定义所在高度、公式和有限序数参数。加入填充使 $c_g>H$，保留分量不超过代码的绝对编码。替代给出所有代码的共同严格上界 $T$。在选图前令 $T$ 也超过前篇所需的界。

按[两图起点](AdaptiveCover.md)选有无界延伸的共同限制，再取 $d$ 的源高于 $T+\omega$，取 $e$ 使 $L=e(h)>d(T)+\omega$。保留 $h<k=d(h)$ 及原高起点 $b_0>H(k)$。还可稳定高于 $d(T),b_0$ 的初始序数以内的种子表，使下文全部高种子超滤子都有所有序数值良序商，见[上锥逃逸 §2](ConeEscape.md)。这些要求相容，例如可先取 $b_0=\pi(k,d(z))$，$H<z<T$，再令稳定区间包含 $b_0$。以下从此固定图和原递归。证明不改变原种子的更新公式。

一般预测器按第 $n$ 步读取 $(E_0,\ldots,E_n)$、步数及任意 $v\in V_h$，值为序数。可加入有限个固定低参数，或读取相应的父秩、此前右秩和其他由前缀统一可定义的信息。若候选值 $w_m$ 的下标只须满足 $m\ge n$，由[右秩函数 §4](RightMap.md)有 $w_n\in C(w_m)$。因此对每个输出值再枚举其 $C$，可将一次未来命中变为一次当前命中。由[定理 K](FixedRanks.md)可把对所有同末秩前缀及低参数的候选并，写成以 $(n,u_n,i)$、$i<h$ 为输入的 OD 规则。用低序号打包 $n,i$。由此得到一张 §1 的表 $g$，满足
$$
\text{原规则在 }n\text{ 命中某个 }w_m\ (m\ge n)
\quad\Longrightarrow\quad
\exists i<h\quad g(u_n,i)=w_n. \tag{1}
$$
该化简只用单向蕴涵。放宽的表可以额外命中。所有原规则的化简都在先前已经收齐的表集合内。

## 2　任意一次命中只需一个固定的附加秩

记 $x\sqsubseteq A$ 表示 $x\in C^+(A)$，即对某个有限低标记集 $B$，固定 $A$ 中各点及 $B$ 各点的每张基础图都固定 $x$。只用有限非空 $A\subset I$。写 $x\sqsubseteq y$ 表示右侧为单点。合并有限标记给出代入律，定理 P 给出
$$
x\sqsubseteq A\quad\Longrightarrow\quad
\Phi(x)\sqsubseteq\Phi[A]. \tag{2}
$$

固定表 $g$，记 $c=c_g$，令
$$
W=\{X\subseteq h:d(c)\in e(X)\},\qquad b=\rho_h(W).
$$
因 $d(c)>H(k)$，$W$ 含全部尾段，故 $b\in I$。稳定种子时 $b\in P$。这个附加秩只取一次。

**提升引理。** 若 $g(x,i)=y$，则
$$
\boxed{\quad \Phi(y)\sqsubseteq\{b,\Phi(x)\}.\quad} \tag{3}
$$
构造 $f_i:h^2\to h$。给定 $(a,t)$，按 $a$ 解码集合结构中的定义，在唯一对象为部分函数且其 $(t,i)$ 项为低于 $h$ 的序数时输出该项，其余处填零。此函数由 $h,i$ 和固定语法在 $V_R$ 中定义。按[高源解码 §2](HighTableEscape.md)的同一满足关系计算，在 $(d(c),d(x))$ 处，
$$
e(f_i)(d(c),d(x))=d(g)(d(x),d(i))=d(y).
$$
第一步用 $e(i)=d(i)$、$d(y)<H(k)<L$ 及 $d(c)<L$。令 $J$ 为沿 $e$ 用这对种子在 $h^2$ 上导出的联合超滤子。其边缘为 $W,D_x$，$(f_i)_*J=D_y$。

若基础图 $p$ 固定 $b,\Phi(x),i$，则秩保护给 $p(W)=W$、$p(D_x)=D_x$。[投影引理 G](../03_辅助/Marginal.md)的元组形式给出 $p(J)=J$。$p$ 也固定 $f_i$，故固定 $D_y$ 和 $\Phi(y)$。这证明 (3)。不需要 $p$ 固定 $d,e,g$ 或高代码 $c$，也没有把同边缘的两张任意联合超滤子视为相等。

## 3　一步后移与任意有限步后移

由[投影引理 G](../03_辅助/Marginal.md)及定理 P，
$$
u_{n+1}\equiv\{u_n,w_n\},\qquad
w_{n+1}\equiv\{w_n,\Phi(w_n)\}.
$$
这里等价指固定左侧等价于固定右侧的每一项。设 (1) 右边成立。由 (3) 得 $\Phi(w_n)\sqsubseteq\{b,w_n\}$，所以
$$
w_{n+1}\sqsubseteq\{b,u_{n+1}\}.
$$
令 $v_j=\Phi^j(b)$，对所有 $j\ge0$ 都有
$$
\boxed{\qquad w_{n+1+j}\sqsubseteq\{u_{n+1+j},v_j\}.\qquad} \tag{4}
$$
归纳步的具体形式为
$$
w_m\sqsubseteq\{u_m,t\}
\ \Longrightarrow\ 
\Phi(w_m)\sqsubseteq\{w_m,\Phi(t)\}
\ \Longrightarrow\
w_{m+1}\sqsubseteq\{u_{m+1},\Phi(t)\}.
$$
第一箭用 (2)，第二箭用上述等价和 $w_m\sqsubseteq u_{m+1}$。这是逐步固定关系，完全没有假定 $g$ 与 $\Phi$ 交换。

## 4　任意长的连续漏猜区间

给定 $t\in I$，定义
$$
B_t=\{m:w_m\sqsubseteq\{u_m,t\}\}.
$$
这个集合不能包含任何整条尾段。否则若从 $N$ 起全在 $B_t$，由 $u_{m+1}\equiv\{u_m,w_m\}$ 和标记代入，逐步得到
$$
\forall m\ge N\quad u_m\sqsubseteq\{u_N,t\}.
$$
右侧所有可能值构成 HOD 中大小至多 $h$ 的集合。对每个有限低标记集先有长度小于 $\delta$ 的枚举，再按 $h$ 编码有限标记和位置即可。这违反[高源逃逸](HighTableEscape.md)。若只用一般高度且 $u_N,t\in P$，也可先取二者的共同上界，直接违反[低标记空交](NoMarkedBound.md)。

更一般地，有限个 $B_t$ 的并也不能含尾段，证明只须保留全部有限附加秩。设原规则的未来命中时刻集为 $A$。对任意 $k\ge1$，(4) 给出
$$
\bigcup_{j=1}^k (A+j)\ \subseteq\ \bigcup_{j=0}^{k-1}B_{\Phi^j(b)} .
$$
右侧不含尾段。故对任意 $N$ 有 $m\ge N+k$ 不在左侧。于是 $m-k,\ldots,m-1$ 全部不在 $A$，即
$$
\boxed{\quad
\forall k\ge1\ \forall N\ \exists a\ge N\
\forall n\in[a,a+k)\quad
\forall v\in V_h\ \forall m\ge n\quad G(\vec E\restriction(n+1),v)\ne w_m .
\quad} \tag{5}
$$
部分函数未定义视为没有命中。有限组规则可预先用低输入标签合并。更一般地，一致 OD 且由 $V_h$ 索引的一批规则也能合并。对可预先固定的每组规则都成立，所选区间可随规则变化。

这是比无穷多次漏猜更强的结论。它不推出命中集密度为零，也未证明任意固定规则最终永不命中。

## 5　同一段上禁止所有更早的预测越过切点

给定原规则 $G$，在时刻 $n$ 用一个低序号指定 $i\le n$，重放 $G$ 在前缀 $i$ 的所有输出，得到另一条允许的规则。由 (5)，任意晚处都有任意长的区间，其中每个 $n$ 都满足
$$
\boxed{\quad
\{G(\vec E\restriction(i+1),v):i\le n,\ v\in V_h,\ G\downarrow\}
\ \cap\ \{w_m:m\ge n\}=\varnothing.\quad} \tag{6}
$$
所以即使一个较早的状态可以越过多个后继来猜，仍有连续很长的一段没有任何从过去到未来的命中。若规则只读秩历史，同样可以从完整前缀恢复早先输入。

对给定的可数规则列，即使没有统一的 OD 定义，也可得一个外部的共同结论。递归选择越来越晚的不交区间，第 $k$ 个长度为 $k+1$，要求对前 $k+1$ 个规则同时满足 (6)。每一步将这有限组规则合并，取最小合格起点即可。于是每个固定规则在充分晚的所有选中区间均失效。这里按给定列在外部作递归，没有把任意可数个高序数参数合成一条 OD 规则。

**适用范围。** 证明只需表 $I\times h\rightharpoonup I$ 的统一解码。对[实际宽度 §6](ActualWidths.md)中一般的索引宽度 $\xi<\Lambda$，若 $|\xi|^{\mathrm{HOD}}\le h$，可以先作 HOD 编号，仍有 (6)。若 $h<|\xi|^{\mathrm{HOD}}<\Lambda$，不能直接沿用 $e(i)=d(i)$，目前只得到上一轮的无穷多次漏猜。
