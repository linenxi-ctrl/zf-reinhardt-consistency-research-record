# 从低层限制恢复全部上界与下降次数

第三十四轮　2026-12-28　[上界集合](OrdinalHulls.md) · [有限次数的序型界](FiniteDepthBound.md) · [本轮摘要](Round34Summary.md)

## 1　一个固定的低层对象就已足够

仍取 $\delta=\eta^+$ 正则、$\Theta(V_\eta)=\delta$ 的指定层，令 $r=J\restriction V_\eta$。对 $\beta<\eta$，写 $L_\beta=H_\beta\cap\eta$。有

$$
L_\beta=\{r(f)(r\,''\beta): f:\mathcal P(\beta)\to\zeta,\ \zeta<\eta\}.
\tag{1}
$$

右边各个 $f$ 都是 $V_\eta$ 的元素。若左边的值 $y$ 原由高处一个函数给出，用 $y$ 把原函数逐点截断到不超过 $y$，所得函数取值于 $y+1<\eta$。因为 $J(y)\geq y$，求值不变。反向由定义和 $J(\eta)=\eta$ 得到。

给定 $\eta\leq\alpha<\delta$，临时取一份双射 $s:\eta\to\alpha$。所有 $J(s)(t)$，$t\in L_\beta$，都在 $H_\beta$ 内，因为可把代表与 $s$ 复合。反向在一个给出 $y<J(\alpha)$ 的代表上逐点作用 $s^{-1}$，超出 $\alpha$ 时填零。由 (1) 即得

$$
H_\beta\cap J(\alpha)=J(s)\,''L_\beta.
\tag{2}
$$

这里不必把 $J(s)$ 当成额外参数。令 $R_s$ 为 $s$ 在 $\eta$ 上拉回的严格良序。它是 $V_\eta$ 的子集，因此

$$
J(R_s)=r^+(R_s)=\bigcup_{\xi<\eta}r(R_s\cap V_\xi).
$$

右边由 $r$ 和给定编码确定。这个良序到其序型的唯一同构就是 $J(s)$。公式 (2) 的左侧与临时选取的双射无关。遍历所有这样的编码取并即可恢复 $H_\beta$。因为 $J\,''\delta$ 共尾，任何待检验的 $y<\delta$ 都落入所需的某个初段。全程没有同时选择 $\delta$ 份双射。

**结论。** 整列 $\langle H_\beta:\beta<\eta\rangle$、整列 $S_\beta$ 及各 $H_\beta$ 的递增枚举均由 $r$ 和序数参数唯一确定。若给定采样序列，全部下降次数也随之确定。不同高度的 $H_\beta$ 是否相同，在 $\eta$ 以下已经可以判定。

## 2　每个固定高度都漏掉低处的序数

$H_\beta$ 包含所有 $t\leq\beta$，使用 $u\mapsto\operatorname{otp}(u\cap t)$ 即可。若 $L_\beta=\eta$，则 (2) 给出 $H_\beta=\delta$。这会使从 $\beta$ 开始的每条共尾采样序列都恒有零次下降，与[任意采样的次数定理](FiniteDepthBound.md)矛盾。

故 $m_\beta=\min(\eta\setminus L_\beta)$ 存在，且 $\beta<m_\beta<\eta$。$L_\beta$ 对后继封闭，所以 $m_\beta$ 是极限。令 $F_\beta$ 为 $H_\beta$ 的递增枚举。它在 $m_\beta$ 以前恒等，且 $F_\beta(m_\beta)>m_\beta$，所以 $m_\beta$ 正是它的首次跳跃。$\beta\mapsto m_\beta$ 不减且在 $\eta$ 中共尾。这里每个 $F_\beta$ 是一张不同参数下的表，不能推断同一张表的首次跳跃有多个位置。

## 3　整个次数函数的精确参数高度

允许任意有限个序数参数、来自 $j$ 值域的有限个集合参数及一个 $y\in V_\rho$。对任意给定的共尾采样 $\vec\beta$，定义 $N_{\vec\beta}$ 所需的最小 $\rho$ 恰为 $\eta+1$。这里把需要的采样资料也计算在参数之内。

**下界。** $N_{\vec\beta}=0$ 的集合就是 $H_{\beta_0}$，因为上界最终等于输入。此集合无界，故[有限次数的参数下界](FiniteDepthBound.md)排除了 $\rho\leq\eta$。

**上界。** $r$ 是 $V_\eta$ 的子集，采样序列的图也是。把两者分别加上标签 $0,1$ 后取并，仍是 $V_\eta$ 的子集，得到一个 $V_{\eta+1}$ 参数。由第 1 节恢复所有 $H_\beta$，再按指定序列计算 $N_{\vec\beta}$。用标签取并避免了直接给两个高秩对象配对而额外增加秩。

若 $\beta_0=0$，仅 $N_{\vec\beta}$ 的零值集合就给出 $J\,''\delta$。按递增顺序枚举便恢复 $J\restriction\delta$。没有由此推出能恢复 $J$ 的完整集合图。

## 4　对根族路线的限制

把 $J$ 换成任意固定 $\eta$ 的 $K\in\mathcal E_\delta$，(1)–(2) 及良序恢复依然成立，它们只使用固定层、初等性和编码。因此上轮[同时分歧定理](RootFibres.md)中在 $V_\eta$ 上相同、整张图不同的一对根，在全部这些上界表上也完全相同。使用同一采样时，次数与每一次发生变化的位置都相同。

这给出一个直接的限制。只使用这些表及其序数读数，不能在这样的根对中唯一挑出一个成员。若要研究整图差异，需要一个确实不由 $V_\eta$ 限制决定的检验，或者利用整族关系而不要求从这张表反演单个根。
