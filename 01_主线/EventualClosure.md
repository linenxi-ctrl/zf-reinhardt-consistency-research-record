# 任意长度的新索引最终保持整列上界

第三十五轮　2026-12-28　[小投影](SmallProjection.md) · [跨越最初几步](FixedGaps.md) · [本轮总结](Round35Summary.md)

## 1　设定

在[小投影定理](SmallProjection.md)的层上，对 $\beta<\eta$ 写 $Y_\beta=\mathcal P(\beta)$、$a_\beta=J\,''\beta$。记

$$
H_\beta=\{j(f)(a_\beta):f:Y_\beta\to\delta\},
\qquad S_\beta(x)=\min\{y\in H_\beta:y\ge x\}.
$$

由于 $\Theta(V_\eta)=\delta$，这里的 $f$ 都有界，故与[第三十四轮](OrdinalHulls.md)的定义相同。交集投影给出随 $\beta$ 增大而递增的 $H_\beta$。它们包含全部 $j(\alpha)$（$\alpha<\delta$），也包含每个 $t\le\beta$，后者用 $v\mapsto\operatorname{otp}(v\cap t)$ 即可。对任一给定的有限元运算 $F:\delta^k\to\delta$，$H_\beta$ 对 $j(F)$ 封闭，只需逐点复合有限个代表。

固定任意非零序数 $\gamma$、$\xi<j(\gamma)$，取[小投影式 (2)](SmallProjection.md)的 $\mu,\pi,u$。下文 $u$ 对同一 $\xi$ 的所有源表通用。

## 2　函数封闭

**定理 1。** 对任何给定的表 $\vec g=\langle g_i:i<\gamma\rangle$，$g_i:\delta\to\delta$，令 $g=j(\vec g)(\xi)$。则

$$
u\le\beta<\eta\quad\Longrightarrow\quad g\,''H_\beta\subseteq H_\beta.
\tag{1}
$$

**证明。** 给定 $x=j(f)(a_\beta)\in H_\beta$。在源端令 $Q(i)=g_i\circ f$。每一行有界，定义 $b(i)=\sup_{v\in Y_\beta}(Q(i)(v)+1)<\delta$。取 $0<\alpha<\delta$ 使 $j(b)(\xi)<j(\alpha)$。在所导超滤子 $U$ 意义下，$Q(i)$ 几乎处处属于函数集 $({}^{Y_\beta}\alpha)$。

只为给定的 $\alpha$ 取一份单射 $\alpha\to\eta$。以此编码函数值，则 $Y_\beta\to\alpha$ 的各个函数图都编码为 $V_\eta$ 的子集。**每张图可以有秩 $\eta$**，这里使用的是 $V_{\eta+1}$ 的良序子集界。虽无法断言整个函数集可良序，$Q$ 的实际值域有给定的序数枚举。改动例外位置后，由小投影定理有 $B:\mu\to{}^{Y_\beta}\alpha$ 使

$$
j(Q)(\xi)=j(B)(u).
$$

因 $u\le\beta$，函数 $k(v)=\operatorname{otp}(v\cap u)$ 满足 $j(k)(a_\beta)=u$。定义 $F(v)=B(k(v))(v)$，在 $k(v)\ge\mu$ 时补零。目标处 $u<j(\mu)$，于是

$$
j(F)(a_\beta)=j(B)(u)(a_\beta)=g(j(f)(a_\beta))=g(x).
$$

故 (1) 成立。$\beta$ 可以变化，编码和代表可以变化，阈值 $u$ 从未变化。$\square$

## 3　严格递增连续枚举与上界交换

令 $\vec C$ 是 $\delta$ 上任意长度 $\gamma$ 的闭无界集表，$C'=j(\vec C)(\xi)$。它的连续严格递增枚举 $h$ 是源枚举表在同一新索引处的值。定义

$$
h_\downarrow(y)=\max\{z:h(z)\le y\},
$$

空集时填零。若非空，则该集有界，且连续性保证其上确界仍在集合里。$h_\downarrow$ 也是由对应的源表在同一索引给出。定理 1 允许对两张表使用同一个阈值。

**推论 2。** 对每个 $u\le\beta<\eta$ 以及 $x<\delta$，有

$$
S_\beta(h(x))=h(S_\beta(x)).
\tag{2}
$$

右边是一个合格候选。若有更小的候选 $y\in H_\beta$，则 $x\le h_\downarrow(y)<S_\beta(x)$，且 $h_\downarrow(y)\in H_\beta$，矛盾。$\square$

以后称符合 (2) 的连续严格递增 $h$ **从 $u$ 起与上界交换**。这仅是等式的简写。对真正的值域成员 $h=j(d)$，从零起就有 (2)。一般新索引没有这个保证。

## 4　一张表与整组表的量词

给定若干对 $(\gamma,\xi)$，只要它们有共同的阈值上界 $t<\eta$，同一 $t$ 就对这些索引处的所有函数适用。同一个索引下甚至可以在事后更换整张表。若把有限多列合成一个索引，则得到的新阈值仍小于 $\eta$。

对任意 $Y$ 满足 $\delta\npreceq^*Y$，一张 $\gamma\times Y$ 长的闭无界集表可以逐行对 $Y$ 求交。所得表仍由 $\gamma$ 编号，每行的交闭无界，证明见[对角交构造](ClubSampling.md)。搬运后该交包含于相应行的每个成员。因此关于**存在相交点**的结论也能传给这些成员。此论证没有直接证明各列的枚举都与上界交换。

仅 (2) 还不能忽略早期变化。下一篇[在两个固定端点之间把交换公式补到全部高度](FixedGaps.md)。
