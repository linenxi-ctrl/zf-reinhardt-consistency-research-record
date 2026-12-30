# 固定指标的乘积与低参数覆盖

[最小失败基数](MinimalEscape.md) · [任意高度的外移](GlobalCoverFailure.md)

记 $M=\mathrm{HOD}$。固定一个按[带标记构造](GlobalCoverFailure.md)取得的封闭高度 $h$。以下 $\lambda=\alpha(h)$，$\gamma=\operatorname{cf}^M\lambda$。由前篇已知 $\lambda>h$，且 $\lambda$ 上有一条严格递增序列 $x:\omega\to\lambda$，最终避开每个 $M$ 中大小严格小于 $\lambda$ 的子集。

## 1　消去一个低参数，保持严格的基数界

称 $A\subseteq\lambda$ 有低参数枚举，若有 $v\in V_h$、$\xi<\lambda$ 和可用 $v$ 及有限个序数参数定义的部分函数 $g:\xi\rightharpoonup\lambda$，其值域包含 $A$。则
$$
\boxed{\quad
A\text{ 有低参数枚举}
\quad\Longleftrightarrow\quad
\exists Y\in M\quad A\subseteq Y\subseteq\lambda,\quad |Y|^M<\lambda.
\quad} \tag{1}
$$

证明。右向左取 $M$ 中的枚举。左向右将给定定义限制到一个反射高度，把低参数换为遍历 $V_\eta$ 的变量，$\eta<h$ 足够容纳原参数。对每个 $i<\xi$ 收集所有合法参数在 $i$ 处可能给出的小于 $\lambda$ 的值。各行一致 OD，序型小于 $h$，因为有从 $V_\eta$ 的部分满射。由行枚举在 HOD 中给出并集的大小界 $\max(h,|\xi|^M)<\lambda$。此处未用 $\lambda$ 正则。

还有一个便于使用的等价式。若 $A$ 本身属于 $\mathrm{OD}(V_h)$ 且 $\operatorname{otp} A<\lambda$，取它的递增枚举就满足左边。若只有 $|A|^V<\lambda$，而没有序型界及可定义枚举，则不能直接应用。

由 (1)，$x$ 最终避开每个有低参数枚举的集合。这个断言同时量化全部 $V_h$ 参数，每个参数允许有自己的最终步数。

## 2　奇异分支有一列低参数可定义的正则基数

若 $\lambda$ 在 HOD 中正则，已有 $\operatorname{cf}^V\lambda=\omega$。以下设它在 HOD 中奇异。由最小性有 $\gamma\le h$ 及 $\operatorname{cf}^V\gamma=\omega$，而 $\operatorname{cf}^V h>\omega$，故
$$
\gamma<h.
$$
在 HOD 中取严格递增、共尾于 $\lambda$ 的后继基数列 $\langle\theta_i:i<\gamma\rangle$，令首项大于 $h$。可逐步取超过给定共尾函数当前值及此前各项上确界的首个后继基数。HOD 内 $\lambda$ 是极限基数，且每个长度低于 $\gamma$ 的初段有界，故递归可行。

取外部任意严格递增共尾列 $q:\omega\to\gamma$，则 $q\in V_h$。置 $\rho_n=\theta_{q(n)}$。这张序数表属于 $\mathrm{OD}(q)$，无需同时选择一列外部共尾列。每个 $\rho_n$ 在 HOD 内正则，而且对于任意 $v\in V_h$，不存在用 $v$ 和序数参数定义的从 $\xi<\rho_n$ 到 $\rho_n$ 的共尾函数。只须将 (1) 的证明用于 $\rho_n$ 并用其 HOD 正则性。因而这些基数在允许低参数定义的范围内仍正则，尚不能据此断言在 $V$ 内正则。

## 3　无需改变给定坐标列的逐坐标检验

对任意严格递增、共尾于 $\lambda$ 的非零序数列 $\langle\rho_n:n<\omega\rangle$，可在直积 $\prod_{n<\omega}\rho_n$ 内找到 $y$ 满足下式。对每张属于 $\mathrm{OD}(V_h)$ 的候选表 $S=\langle S_n:n<\omega\rangle$，若
$$
S_n\subseteq\rho_n,\qquad \sup_{n<\omega}\operatorname{otp} S_n<\lambda,
$$
则
$$
\boxed{\qquad\{n:y(n)\in S_n\}\text{ 有限}.\qquad} \tag{2}
$$

证明。对每个 $n$ 在 $m\le n$ 且 $x_m<\rho_n$ 的下标中取最大者 $k(n)$。无解时令 $y(n)=0$，有解时令 $y(n)=x_{k(n)}$。对每个固定 $m$，充分晚时 $m$ 符合条件，故 $k(n)$ 最终有定义并趋于无穷。这样无需把坐标列换成依赖 $x$ 的子列。

给定候选表，取统一序型界 $\xi<\lambda$，用 $(n,i)\in\omega\times\xi$ 枚举第 $n$ 行第 $i$ 项。若界为零则结论直接成立。否则这个乘积可在 HOD 中用小于 $\lambda$ 的序数编码。枚举只用定义 $S$ 的同一个低参数，故由 (1) 得 $\bigcup_n S_n$ 有 HOD 小覆盖。$x$ 最终避开其并，结合 $k(n)\to\infty$ 得 (2)。并未要求 $y(n)$ 彼此不同。

**逆向。** 若某列坐标属于 $\mathrm{OD}(V_h)$ 且每个 $\rho_n<\lambda$，有满足 (2) 的 $y$，则对任意 $Y\in M$、$Y\subseteq\lambda$、$|Y|^M<\lambda$，用 $S_n=Y\cap\rho_n$。因 $\lambda$ 是 HOD 基数，$\operatorname{otp}Y<\lambda$。由 (2) 得 $y$ 最终逃出 $Y$，所以 $\lambda\in\mathcal S$。这一方向不需要 $\lambda$ 是最小失败基数。对 $\lambda>h$ 且 $\operatorname{cf}^M\lambda<h$、$\operatorname{cf}^V\lambda=\omega$ 的 HOD 奇异基数，§2 的坐标构造和上述两向证明给出等价检验。

**宽度限制。** 不能删去统一序型界。仅逐行要求序型小于 $\lambda$ 时，$S_n=\rho_n$ 已能命中每一点。证明也没有想当然地把外部任意给出的一列逐行 OD 的表当作整体属于 $\mathrm{OD}(V_h)$ 的表。

## 4　无界高度上可以固定同一列下标

令 $\mathcal R$ 由在 HOD 内正则且在 $V$ 内共尾度为 $\omega$ 的无限基数组成。以下得到一个全局二分。

* 若 $\mathcal R$ 无界，则有任意高的 HOD 正则基数带有外部可数共尾列。对任意这样的 $\theta$，若 $h<\theta$ 封闭，每张用单一低参数给出的、统一宽度严格低于 $\theta$ 的可数候选表都被这条共尾列最终避开，证明同 §1、§3。
* 若 $\mathcal R$ 有界，则存在**一个固定的** $\gamma\in\mathcal R$ 和**一个固定的**严格递增共尾函数 $q:\omega\to\gamma$，使任意高处都有构造高度 $h$ 满足 $\lambda=\alpha(h)$ 在 HOD 内奇异，$\operatorname{cf}^M\lambda=\gamma<h$。取 §2 在 HOD 中的规范列 $\theta_i$，使用同一个 $q$ 形成 $\rho_n$，则 (2) 成立，并且每个 $\operatorname{cf}^V\rho_n>\omega$。

第二支证明。先把 $h$ 提到 $\mathcal R$ 的界以上，故 $\lambda$ 不能在 HOD 中正则，且 $\gamma(h)\in\mathcal R$。构造高度类无界而可能的 $\gamma(h)$ 只构成集合。若每一纤维有界，替代收集各自最小严格上界即得共同界。故存在无界纤维。固定这一项后才取一次 $q$。每个 $\rho_n>h$ 在 HOD 中正则，不在 $\mathcal R$，作为无限极限序数其外部共尾度严格大于 $\omega$。

这里固定的是指标列 $q$。实际基数 $\theta_i$ 和逃逸函数 $y$ 随高度而变。没有对真类高度选取一列见证。

## 5　第二支中的局部有界性

在第二支，对任意外部可数族 $\langle y_m:m<\omega\rangle$，每个 $y_m\in\prod_n\rho_n$，有逐坐标严格上界
$$
g(n)=\sup_{m<\omega}(y_m(n)+1)<\rho_n.
$$
然而对 §3 的单个 $y$，若一张低参数候选表命中无穷多项，则它在这些命中处的行序型必最终超过每个 $\xi<\lambda$。否则把该表中长度超过某一固定界的行清空，违反 (2)。所以逐坐标取上界不能产生所需的统一窄表。特别是把一个支配函数的每个真初段直接当作候选行，仍需额外的统一宽度控制。

## 6　允许查阅此前全部答案的规则

在 §2 的坐标上还能得到一个逐步结论。仍用同一个 $q$，记 $P_n=\prod_{i<n}\rho_i$，$P_0$ 只含空串。给定任意**一张** $\mathrm{OD}(V_h)$ 部分函数
$$
G(n,\xi,r,v)<\rho_n,\qquad
\xi<\lambda,\quad r\in P_n,\quad v\in V_h.
$$
允许它读取完整的有限历史和每步变化的低输入。对索引 $\xi$ 分开的规则必须以上式统一给出。

存在单个 $y^*\in\prod_n\rho_n$，仍满足 (2)，并且
$$
\boxed{\quad \forall n\ge1\quad
\forall\xi<\rho_{n-1}\quad\forall r\in P_n\quad
\forall v\in V_h\qquad
G(n,\xi,r,v)\downarrow\ \Longrightarrow\
G(n,\xi,r,v)<y^*(n).\quad} \tag{3}
$$
所以对每个 $\xi<\lambda$，包括真实历史 $r=y^*\restriction n$ 的预测在内，充分晚每一步都被严格超过。这里 $y^*$ 可以随整张 $G$ 改变。

证明。固定 $n\ge1$。$P_n$ 中只有有限个坐标，全部成员均在 HOD 内，且在 HOD 中基数为 $\rho_{n-1}$。定义 $G$ 的参数和本步 $v$ 一起遍历 $V_h$，按高度 $\eta<h$ 分层。对每个 $\xi<\rho_{n-1}$、$r\in P_n$、$\eta<h$，如 §1 固定一次反射后的公式和序数参数，收集该层合法的序数输出，截到 $\rho_n$。若原定义用到 $q$，也当作变量一起分层。每行序型小于 $h$，而整张放宽的表在固定 $n$ 后由序数定义，有限坐标高度本身可以充当参数。故在 HOD 内，所有这些行的并有基数至多 $\rho_{n-1}<\rho_n$。由 $\rho_n$ 在 HOD 中正则，真实的全部输出在 $\rho_n$ 内有严格上界。

令 $g_n$ 为全部真实输出的后继的上确界，空时取零。前段给出 $g_n<\rho_n$，无需选择一列反射见证来定义 $g_n$。取 §3 的 $y$，置
$$
y^*(0)=y(0),\qquad
y^*(n)=\pi(y(n),g_n)\quad(n\ge1),
$$
$\pi$ 为按最大坐标再按字典序的序数配对。它在 HOD 的每个无限基数上封闭且绝对，值不小于各坐标。因此有 (3)。

还要核查 (2)。若 $S_n$ 是从同一低参数定义、行序型有共同界 $\xi<\lambda$ 的候选表，则所有 $S_n$ 中各项的左投影之并有低参数枚举。输入只需 $\omega\times\xi$，由 (1) 可给出 HOD 小覆盖。若 $y^*$ 命中无穷多行，则原 $y$ 命中这个覆盖无穷多次，矛盾。证明甚至允许在 (3) 中将每个答案换成一张长度至多 $\rho_{n-1}$ 的表，只需再把一个 $\rho_{n-1}$ 以下的位置加入历史侧。

**与原轨道的关系。** (2) 的出发点是最小失败基数的存在列，(3) 还改变了坐标。未证明 $y^*$ 是某对图的实际轨道。也未得到一条 $y^*$ 同时对付所有事后指定、任意高的定义代码。若能从原轨道抽出保留同样读表性质的坐标，才可将这一段用于原预测问题。

