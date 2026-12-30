# 将精确恢复所需的基数等式换成一个表条件

> 第二十六轮[精确恢复 §3–4](ExactRecovery.md)证明本篇扩大表程序在每个固定目标上最终没有额外的一步等待。

[单表覆盖条件](FiniteDelays.md) · [逐坐标解码](SeedDecoder.md) · [整数差](IntegerDelay.md)

不假设 $\mu=(h^+)^M$。在选图前，对所有 OD 部分表 $G:I\times h\rightharpoonup P$ 的首代码 $c_G$，把 $\pi(H+1,c_G)$ 一并置于 $T$ 以下，预留统一解码所需高度。所有表构成集合，故可行。然后固定图。这样允许**在图固定后**再判断哪个 OD 表合用，未要求在造图后改变高度。

## 1　扩大表的输入范围

给定任一固定 OD 表 $g:I^{<\omega}\times h\rightharpoonup I$。不妨只留输出在 $P$ 的格子。构造固定 OD 表 $G:I\times h\rightharpoonup P$，使其在 $x$ 处的值域恰为
$$
Y(x)=(C^+(x)\cap P)\ \cup\
\{g(\vec y,i)\in P:\vec y\in(C^+(x)\cap I)^{<\omega},\ i<h\}.
$$
这只用 $C^+$ 的统一低序号枚举、有限元组打包和一个分支标记。$Y(x)$ 可以在外部按给定序数和表计算，不读取两张外图。对 $x\le_*y$ 有 $Y(x)\subseteq Y(y)$。

用 $c_*=\pi(H+1,c_G)$ 产生星号行，令 $Y_n=Y(u_n^*)$。由[逐坐标解码 §2](SeedDecoder.md)，只要 $y\in Y_n$，就能用低层函数在 $b^*_{n+1}$ 处读出 $d(y)$。具体地，将原表的逆编号查找换成取 $G(u^*_n,i)=y$ 的最小 $i<h$。固定 $i$ 的基础图固定相应解码函数，故
$$
Y_n\subseteq Y_{n+1},\qquad
y\in Y_n\ \Longrightarrow\ \Phi(y)\le_*u^*_{n+1}.
$$
每个 $u^*_n$ 属于 $Y_n$，而 $u^*_{n+1}$ 不属于 $Y_n$，否则违反定理 O。因此这些表的真实值域严格增长。到这里不需要任何覆盖假设。

## 2　何时能恢复所有行

现假定[单表条件 (5)](FiniteDelays.md)，即每个 $y\in P$ 都能由 $g$ 在有限多个 $z_j=\Phi^j(h)$ 与低输入上输出。$z_0,\ldots,z_n$ 全部在 $C(u_n^*)$ 中，因为 $u_n^*$ 控制此前各父秩，而 $z_j\in C(u_j^*)$。于是
$$
\bigcup_{n<\omega}Y_n=P.
$$
因此给定 $E^*_{n+1},n,t,m$，按[确定性恢复 §4](SeedDecoder.md)的推前算法，只需把编号界替换成
$$
q(t)\in Y_n,\qquad u^t_j\in Y_n\quad(j<m). \tag{1}
$$
原证明逐字所用的事实是可以从同一枚种子读取这些坐标以及 $k,d(H+1)$。所以对每个固定目标前缀，查表最终成功并返回真实超滤子。仍不能从该表读出下一枚星号更新所需的 $d(u^*_{n+1})$。

## 3　整数差和最多晚一步的结论

取
$$
N=\min\{n:u^*_0\text{ 可由 }g\text{ 在 }z_0,\ldots,z_n\text{ 的有限元组和低输入上给出}\}.
$$
由 $G$ 的定义，在 $x=z_N$ 处即可输出 $u^*_0$，因每个更早 $z_j$ 属于 $C(z_N)$。而星号行的首种子控制 $G$ 的代码超滤子。故
$$
\Phi(u^*_0)\le_*\{u^*_0,z_{N+1}\}.
$$
这正是[整数差 §1](IntegerDelay.md)证明共同下界所需的关系。每个 $x\in P$ 已有 $\Phi(x)\le_*u^*_{n+1}$ 对某个 $n$ 成立，所以同一整数差 $\Delta$ 在 $P$ 上处处有限，且 $\Delta\ge-N$。其平移、合并、命中时限和 $c(t,m)=m+\Delta(a(t))$ 的最终等式全部成立。这里 $c(t,m)$ 仍取 $u_m^t\le_*u_n^*$ 的最小阶段，存在性由 (1) 的坐标函数固定性及联合投影得到。没有移用依赖初段枚举的 $\beta_n,\gamma_n,\eta_n$ 公式。

设 $d_G(t,m)$ 是上述算法的最早成功阶段（最早为 $1$），$L(t)$ 是 $q(t)\in Y_n$ 的首个 $n$。则
$$
\boxed{\quad c(t,m)\le d_G(t,m)\le 1+\max(c(t,m),L(t)).\quad}
$$
左边由坐标低层函数的共同固定性。右边取 $n=\max(c(t,m),L(t))$。由 $u_m^t\le_*u_n^*$ 得每个 $j<m$ 都有 $u_j^t\le_*u_n^*$，正好由 $Y_n$ 的第一部分收进。$q(t)$ 由 $L(t)$ 收进，因此 (1) 成立。因 $c(t,m)$ 随 $m$ 趋于无穷，对每个固定 $t$ 都有
$$
\text{充分大 }m\text{ 时}\qquad
d_G(t,m)\in\{m+\Delta(a(t)),\,m+\Delta(a(t))+1\}.
$$

**条件的力度。** 若 $\mu=(h^+)^M$，则[星号历史的初段枚举](SeedDecoder.md)已经给出所需的 $g$。本篇的推广不要求这条基数等式，但尚未在一般情形建立覆盖表。特别是每张 $Y_n$ 单独在 HOD 中大小至多 $h$，它们在外部的并未必在 HOD 中仍有这个上界。
