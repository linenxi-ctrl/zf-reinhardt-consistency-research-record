# 从覆盖宽度得到同一规则在所有起点上的最后时限

[全序读数](OrderedReadings.md) · [单条历史的覆盖宽度](ActualWidths.md) · [有限下移](ParentIntervals.md) · [读数闭包](RegularCuts.md)

本篇设 $\sigma=(\rho^+)^M$，$M=\mathrm{HOD}$。除最后两节外不要求 $\mu=|P|^M$ 等于 $\sigma$。所有实际起点使用同一对满足[加强高度](OrderedReadings.md)的图及同一 $\Phi$。固定 $M$ 中单射 $q:\sigma\to P$，写 $R(t)=r(q(t))$。用 $z_n=\Phi^n(h)$ 表示共同下界轨道。

## 1　读数在一个完整尾段上弱递减

有 $d<\sigma$ 使
$$
\forall d\le t<\sigma\ \forall s\le t\qquad R(s)\ge R(t). \tag{1}
$$
在 $M$ 中为每个 $t<\sigma$ 取规范满射 $e_t:\rho\to t+1$。用 $(q(t),q(l))$ 输出 $q(e_t(l))$ 是固定 OD 表。全序读数的表界给出
$$
R(e_t(l))\ge\min(D,R(t),R(l)).
$$
这里 $D$ 固定。因 $q[\rho]$ 在 $M$ 中大小小于 $\sigma$，全部 $R(l)$（$l<\rho$）有共同读数下界。把这个下界与 $D$ 取较小值 $D'$。选 $d$ 使 $R(d)<D'$。对 $t\ge d$，先枚举出 $d$ 得 $R(d)\ge\min(D',R(t))$，迫使 $R(t)\le R(d)$。再枚举任一 $s\le t$ 即得 (1)。

因此对**任意外部子集** $A\subseteq\sigma$，
$$
A\text{ 在 }\sigma\text{ 无界}
\quad\Longleftrightarrow\quad
\{R(t):t\in A\}\text{ 共初}. \tag{2}
$$
正向用 (1) 及全域读数共初，反向用每个有界初段在 $M$ 中大小小于 $\sigma$。特别地，在[正则基数定位](RegularCuts.md)中 $X_\xi=i_\xi$ 在尾段成立。这里没有把外部的 $A$ 当作 HOD 元素。

还有一个全域推论。若在 $M$ 中有双射 $p:\sigma\to P$，用它作 $q$，则
$$
f(t)=p^{-1}(\Phi(p(t)))
$$
在充分大的 $t$ 上严格超过每一个**预先固定**的 OD 函数 $g:\sigma\to\sigma$。更精确地，对每个固定 $g$，充分大 $t$ 满足 $f(t)>g(s)$ 对全部 $s\le t$ 成立。确实，$R(f(t))=R(t)-1$，而 $R(g(s))\ge\min(D_g,R(s))\ge R(t)$，后一个不等式由 (1) 及 $t$ 充分大得到。若 $g(s)\ge f(t)$，先由 (1) 得 $f(t)>t$，再对 $g(s)$ 应用 (1) 矛盾。$f$ 自身没有被证明属于 OD。

## 2　从读数共初推出统一的步数界

以下一段不需要后继假设。若 $a\in I$ 满足
$$
\{r(a)-m:m<\omega\}\text{ 共初}, \tag{3}
$$
则对每条允许读本行超滤子前缀和低输入的 OD 规则 $G$，存在一个 $N_G$，使同一对图上**全部**满足 $r(a')\le r(a)$ 的实际首秩 $a'$，在 $n\ge N_G$ 时都不会被 $G$ 猜中当前或未来右秩，也不会被猜中下一或更晚父秩。

先把未来答案和前缀按[短列 §3](ShortRows.md)统一化简到以末父秩为输入的表，记常界为 $D_G$。一次命中必有
$$
r(a')-n-1\ \ge\ \min(D_G,r(a')-n).
$$
左侧严格小于第二个候选，因此命中要求 $D_G\le r(a')-n-1$。取 $N_G$ 使 $r(a)-N_G<D_G$ 即可。表与 $N_G$ 都不依赖 $a'$。若 $a=h$ 满足 (3)，由[首次移动位置 §1](FirstMovement.md)的共同下界关系 $r(a')\le r(h)$，便涵盖所有实际首秩。

## 3　何时能从 HOD 宽度读出共初性

对 $x\in I$ 记 $\vec x=(\Phi^n(x))_{n<\omega}$，$W(\vec x)$ 是覆盖该列值域所需的最小 HOD 基数，覆盖集限在 $I$ 内。对实际 $a$，有 $W(\vec a)=\Lambda(a)$。对于 $x=h$，$W(\vec h)=W(\vec z)$。在本篇后继假设下，
$$
\boxed{\quad
\operatorname{cf}^M W(\vec x)=\sigma
\quad\Longrightarrow\quad
\{r(x)-n:n<\omega\}\text{ 共初}
\quad\Longrightarrow\quad W(\vec x)\ge\sigma .
\quad} \tag{4}
$$

设 $W=W(\vec x)$，在 $M$ 中取实现宽度的集合和双射 $b:W\to Y$。各项 $b^{-1}(\Phi^n(x))$ 在 $W$ 中无界，否则某个更小的 HOD 初段像覆盖整列。若 $\operatorname{cf}^M W=\sigma$，取 $M$ 中严格递增共尾映射 $c:\sigma\to W$。以 $t_n$ 表示使 $b^{-1}(\Phi^n(x))<c(t_n)$ 的最小序号。它们在 $\sigma$ 中无界，故 $R(t_n)$ 共初。由 $y\in Y$ 计算 $q(\min\{t:b^{-1}(y)<c(t)\})$ 是固定 OD 运算。由全序读数表界
$$
R(t_n)\ge\min(D,r(x)-n).
$$
若右边各项有共同读数下界，左边就不共初，矛盾。反向的第二个箭头直接用任何 $M$ 中大小小于 $\sigma$ 的覆盖集读数都不共初。这里没有要求 $W$ 在 $M$ 中正则。

因此只要 $\operatorname{cf}^M W(\vec z)=\sigma$，§2 的结论就对所有真实起点成立。若仅有 $\operatorname{cf}^M\Lambda(a)=\sigma$，结论适用于 $a$ 及读数不高于它的全部起点。即使后一种情形，也包含[首次越界标签](SuccessIndices.md)所构造的全部充分晚行。对每个固定的较高读数起点，仍须单独证明条件。

## 4　当 $\mu=\sigma$ 时的等价式

现在另设 $\mu=\sigma$。因 $\Phi[I]\subseteq P$，每条轨道的宽度至多为 $\sigma$。$\sigma$ 在 $M$ 内正则。结合 (4) 和 $M$ 中任一固定双射 $p:\sigma\to P$，有
$$
\boxed{\quad
W(\vec x)=\sigma
\quad\Longleftrightarrow\quad
\{r(x)-n:n<\omega\}\text{ 共初}
\quad\Longleftrightarrow\quad
\sup_{n\ge1}p^{-1}(\Phi^n(x))=\sigma .
\quad} \tag{5}
$$
最后一项用 (2) 或直接在 (4) 的证明取 $Y=P$，首项 $x$ 不在 $P$ 时先删去它，不改变无限宽度。

特别地，若有任一 $x$ 满足 (5)，取满足 $r(a)<r(x)$ 的实际起点，就在该起点及其下方得到 §2 的结论。若 (5) 对任何 $x$ 都不成立，则**任一 HOD 大小至多 $\rho$ 的 HOD 起点集，其所有起点的全部有限迭代有一个共同的 HOD 覆盖集，大小仍至多 $\rho$**。证明如下。设 $Y$ 是这个起点集，所有 $r(y)$ 有共同下界 $r(x)$。由 (5) 的否定，$r(x)-n$ 有共同读数下界，因此 $r(\Phi^n(y))$ 对全部 $y\in Y$ 和 $n$ 也有共同下界。由 (2) 可得所有正步数值的逆编号共同有界，用 $p$ 的相应初段像并上 $Y$ 即可。这个覆盖集可依赖 $Y$，不保证有一个 OD 选择函数。

## 5　最小失败高度落在顶端时

仍取 $\mu=\sigma=(\rho^+)^M$。由[真实宽度](ActualWidths.md)和[最小失败基数](MinimalEscape.md)有
$$
\alpha(h)\le W(\vec z)\le\mu.
$$
若 $\alpha(h)=\mu$，则 (5) 对 $h$ 成立，从而对每条固定规则，存在对全部实际首秩统一的最后时限。特别地，仅假设
$$
\boxed{\quad |P|^M=(h^+)^M \quad}
$$
便自动有 $h<\sigma\le\mu=(h^+)^M$，以及 $h<W(\vec z)\le\mu$，所以此时所有起点同时满足 §2 的结论。这个特例没有另用 $\alpha(h)=\mu$ 或 $\sigma=\mu$ 作为前提。

反过来，在 $\mu=\sigma=(\rho^+)^M$ 下若某条规则对某个实际起点命中无穷次，必有 $W(\vec z)\le\Lambda(a)\le\rho$。若每个实际起点都允许规则无穷命中，则 (5) 对所有 $x\in I$ 都失败，§4 的整批覆盖结论成立，且 $\alpha(h)\le\rho$。当 $\mu>\sigma$ 时，不能仅凭 $\alpha(h)=\mu$ 就假定 $\sigma=\mu$，因为外部共尾度 $\nu$ 可能不可数。

**范围。** 尚未证明 $|P|^M=(h^+)^M$，也未证明 $\operatorname{cf}^M W(\vec z)=\sigma$。即使有统一的最后时限，它仍可随规则变化。该结论不排除各规则在时限之前的单次命中，单凭它未导出不一致。
