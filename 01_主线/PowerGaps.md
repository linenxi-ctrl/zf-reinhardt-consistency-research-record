# 全局失败会迫使内模型在许多较小基数上有很大的幂集

第三十八轮　2026-12-28　[最小行数](InternalWidths.md) · [超滤子交换](CommutingMeasures.md) · [本轮总结](Round38Summary.md)

> **第四十二轮更新。** [全局投影](GlobalProjection.md)已排除原表在外部失败。下文保留当时的必要条件分析，不据此无条件断言幂集下界。

## 1　结论

设[矩形判据](ClubRectangles.md)中的 $C'\notin\mathcal F_j$。取[交换定理](CommutingMeasures.md)的任一个 $M=\operatorname{HOD}[U,W,R,\ldots]$，在 $M$ 中令 $i$ 为 $U_0=U\cap M$ 的超幂映射，$N$ 为由 $W_0=W\cap M$ 正规化得到的 $\delta$ 上的测度。置 $c=\operatorname{crit}(i)$。因 $U_0$ 至少 $\kappa$ 完备，有 $c\ge\kappa$。以下基数、共尾度和幂集大小均先在 $M$ 中计算。$\alpha^{+\rho}$ 表示从基数 $\alpha$ 起沿后继基数枚举连续走 $\rho$ 步，零步为原数。

**定理。** 有 $c<\delta$。在 $M$ 中，以下各处都满足

$$
2^\alpha\ \ge\ \alpha^{+(c+1)}.
\tag{1}
$$

* $\alpha=\delta$。
* $\delta$ 以下一个闭无界集内的所有可数共尾度点。这些点可要求全为奇异强极限基数。
* 对 $N$ 几乎处处的 $\alpha<\delta$。这些点还可要求为强不可达基数。

第二条也可将可数共尾度换成任意固定的无限正则 $\tau<\delta$ 且 $i(\tau)=\tau$。本定理给出直接的充分检验。例如，只要在一个允许的 $M$ 中，有平稳多个共尾度为 $\omega$ 的强极限基数 $\alpha<\delta$ 满足 $2^\alpha\le\alpha^{+\kappa}$，就排除了该反例。没有假定这样的基数必定平稳。

更直接地，对给定的表，(1) 左侧可以先换成 $\alpha$ 处实际不同限制的数量，下界取 $\alpha^{+c}$。检验这个较小的量时，不需要知道整个幂集的大小。

## 2　最早被移动的后继基数

记 $w=w_M$ 为[初段最小行数](InternalWidths.md)。在 $M$ 内，$w(\delta)\ge\delta$，且 $w\,''\delta$ 在 $\delta$ 内无界。只要 $\nu=w(\alpha)$ 无限，就由[均匀投影式 (4)](InternalWidths.md)得到

$$
\sup i\,''\nu\le [p_\alpha]_{U_0}<i(\nu).
\tag{2}
$$

这里用 $M$ 中的普通超幂。取 $\alpha<\delta$ 使 $w(\alpha)$ 无限，即得 $c<\delta$。此后 $c$ 是 $M$ 内的无限初始序数。作为临界点，它还是不可数正则基数。若它不是初始序数或有更短的共尾列，取像后该短列的所有值不变，无法越过 $c$。

**引理。** 若 $\alpha>c$ 是 $M$ 中的固定基数，$i(\alpha)=\alpha$，则 $\alpha$ 到 $\alpha^{+c}$ 之间的每个基数（不含右端）都固定。

设 $M_1$ 是 $M$ 中这个超幂的传递塌缩。$M_1$ 是 $M$ 的内模型。若 $\beta$ 是固定基数，则

$$
\beta^+\le i(\beta^+)=(\beta^+)^{M_1}\le\beta^+ .
$$

后一项因为 $M$ 的初始序数在内模型里仍为初始序数。在偏移量为极限 $\rho<c$ 时，把前面的枚举取像，$\rho$ 和其中各位置均固定，故上确界仍固定。归纳即得结论。这个论证只涉及 $M$ 的内部超幂 $i$，不能直接把外部 $j$ 当成 $M$ 到自身的映射。$\square$

因此每个 $M$ 中的基数 $\alpha>c$ 满足 $i(\alpha)=\alpha$ 且 $w(\alpha)\ge\alpha$ 时，由 (2) 有

$$
\alpha^{+c}\le w(\alpha)
\le|\{C_a\cap\alpha:a<\gamma\}|
\le 2^\alpha .
\tag{3}
$$

$c$ 是极限序数，$\operatorname{cf}(\alpha^{+c})\le c<\alpha$。而在 ZFC 中 $\operatorname{cf}(2^\alpha)>\alpha$。后者也可把 $\alpha$ 分成 $\alpha$ 个大小为 $\alpha$ 的块，若幂集被 $\alpha$ 个较小族覆盖，在每块上取一份与对应族中所有限制都不同的子集，再并起来即矛盾。故 (3) 末端严格超过 $\alpha^{+c}$，得到 (1)。

## 3　哪些点同时满足两个前提

在 $\delta$ 本身，[交换定理第 4 节](CommutingMeasures.md)给出 $i(\delta)=\delta$。直接应用 (3)。

在 $\delta$ 以内，$\delta$ 在 $M$ 中可测，因而正则且强极限。对每个 $\beta<\delta$，令 $r(\beta)$ 为使 $w(\zeta)>\beta$ 的最小 $\zeta<\delta$。取同时对 $r$、$i\restriction\delta$ 和 $\beta\mapsto 2^{|\beta|}$ 闭合且严格超过 $c$ 的极限序数组成的闭无界集 $E$。这里使用的超幂在 $M$ 中由集合 $U_0$ 定义。

若 $\alpha\in E$，则 $\alpha$ 是强极限基数，且 $w(\alpha)\ge\alpha$。若 $\operatorname{cf}^M(\alpha)=\tau$ 且 $i(\tau)=\tau$，沿长度为 $\tau$ 的共尾列取像，结合 $i\,''\alpha\subseteq\alpha$，得 $i(\alpha)=\alpha$。所以第二条成立。

**测度一侧的固定性。** 对 $M$ 中任意与 $U_0$ 交换的 $\delta$ 上正规测度 $N$，有

$$
\{\alpha<\delta:i(\alpha)=\alpha\}\in N.
\tag{4}
$$

否则在一个 $N$ 成员 $S$ 上有 $\alpha<i(\alpha)$，去掉零。对每个 $\alpha\in S$，在 $M$ 中选 $f_\alpha:\gamma\to\alpha$ 使 $[f_\alpha]_{U_0}=\alpha$，越界处补零即可。在 $S$ 外取常零函数。对每个 $a<\gamma$，映射 $\alpha\mapsto f_\alpha(a)$ 在 $S$ 上退缩。因此有唯一 $g(a)<\delta$ 使 $f_\alpha(a)=g(a)$ 对 $N$ 几乎所有 $\alpha$ 成立。对这个等式表示的关系用交换性，得

$$
\{\alpha\in S:[f_\alpha]_{U_0}=[g]_{U_0}\}\in N .
$$

这个集合至多有一个元素，矛盾。这给出 (4)。其中同时选 $f_\alpha$ 是在 $M$ 内部进行的。

最后 $N$ 包含 $E$，在其中共尾度小于自身的点不可能为 $N$ 正集。否则先用正规性使共尾度恒为某个 $\rho<\delta$，在 $M$ 中逐点选长度为 $\rho$ 的共尾列，按每个位置用正规性固定该位置的值。对 $\rho$ 项取交会让同一列共尾于不同端点，矛盾。因此几乎处处还是正则的，得到第三条。$\square$

## 4　把结论送回原表，避免添加内模型的算术假设

(3) 可以不用 $M$ 中的幂集大小表达。取一个给定的 $\delta$ 上的闭无界集表 $\vec C$。称 $t_\alpha$ 是不同 $C_a\cap\alpha$ 按最早出现位置排列的序型。$t_\alpha$ 在任何包含表的相应内模型里都相同，因为相等、最早代表和序型都绝对。

令 $L_0$ 为一个固定的 ZFC 内模型，且每个所用的 $M$ 都包含 $L_0$。可取 $L$，也可取由序数资料 $A$ 生成的 $L[A]$，只须把 $A$ 作为额外谓词加入 $M$。若 $\alpha$ 是上面所用的 $M$ 基数，则 $L_0$ 也视它为基数，且同一偏移量的后继枚举满足

$$
(\alpha^{+\kappa})^{L_0}\le(\alpha^{+\kappa})^M\le(\alpha^{+c})^M.
$$

逐个后继与极限归纳即可。因而，若外部失败，则存在 $V$ 中一个闭无界集 $E'$，使其中每个满足 $j(\alpha)=\alpha$ 的点都是 $L_0$ 基数，且

$$
t_\alpha\ge(\alpha^{+\kappa})^{L_0}.
\tag{5}
$$

取上节的 $E$ 作 $E'$ 即可。确实对每个 $\alpha$，把 $M$ 中 $f:\gamma\to\alpha$ 的超幂类送到 $j(f)(\xi)$，给出 $i(\alpha)\le j(\alpha)$。所以 $j(\alpha)=\alpha$ 就足以用 (3)。不要求 $V$ 与 $M$ 同意 $\alpha$ 的共尾度。

**全局充分条件。** 若在 $V$ 中，平稳多个共尾度为 $\omega$ 的 $L_0$ 基数 $\alpha<\delta$ 有 $t_\alpha<(\alpha^{+\kappa})^{L_0}$，则这张表的**每个**像成员都属于 $\mathcal F_j$。因为 $j$ 的极限闭合点中共尾度为 $\omega$ 的点都固定，必与该平稳集及 $E'$ 同时相交，违反 (5)。对任何能先统一逐行缩小到这种表的清单也成立。将 $\omega$ 换成其他被 $j$ 固定的正则共尾度仍成立。

这项检验允许表任意长。条件约束的是实际限制序型在指定点的增长，不能由每个 $t_\alpha<\delta$ 直接推出，因为右侧也可能严格小于 $\delta$。

## 5　对第一种可能失败长度的再检查

令 $\delta=\aleph_\zeta$，$\Lambda=\aleph_{\zeta+\kappa}$ 在 $V$ 中计算。若 $\delta$ 上任意表中有失败成员，则按不同整行的首次出现去重，剩余表长的基数至少为 $\Lambda$，否则违反[像滤子第 2 节](ImageClubFilter.md)。这也给出从 $\Lambda$ 到 $\mathcal P(\delta)$ 的单射，且整行代表表可以在任意含有原表的上述 $M$ 中取得。由于 $V$ 中的初始序数在 $M$ 中仍是初始序数，$M$ 中也有 $2^\delta\ge\Lambda^V$。

(5) 提供了另一项更低的检验。全长必须足够大，同时在一个闭无界集里的每个指定固定点，初段也必须足够宽。这个必要条件没有给出长度为 $\Lambda$ 的反例。

## 6　最短失败表可以要求均匀，首个长度处临界点也确定

若存在失败，取所有失败表中最短的长度 $\gamma$，以及该长度的一张失败表及失败索引 $\xi$。由[短表定理的截短论证](ImageClubFilter.md)，$\gamma$ 是初始序数。对任意 $A\in U_\xi$，若 $|A|<\gamma$，沿一张较短的枚举限制到 $A$，因为 $\xi\in j(A)$，原来的 $C'$ 仍在新表的像中。这违反最短性。因此 $U_\xi$ 在 $V$ 均匀。还可先按首次出现去重并改取相应目标索引，这张单射表长度仍是 $\gamma$，新超滤子也均匀。

对这张单射表，在每个前述内模型 $M$ 内，$\gamma$ 仍是基数，$U_0$ 仍均匀，$w_M(\delta)=\gamma$。于是第 2 节式 (2) 和[序数比较](CommutingMeasures.md)给出

$$
\sup i\,''\gamma<i(\gamma)\le j(\gamma).
$$

若恰好 $\gamma=\Lambda$，将 $s=\langle\aleph_{\zeta+\beta}^V:\beta<\kappa\rangle$ 的图也作为谓词加入 $M$。在 $M$ 内 $s$ 仍严格递增且共尾于 $\gamma$。若 $c>\kappa$，则 $i$ 固定 $\kappa$ 及它的每个元素，$i(s)$ 的值域恰是 $i\,''\operatorname{ran}(s)$，在 $i(\gamma)$ 内共尾，矛盾。故这个模型中

$$
c=\kappa,\qquad \operatorname{cf}^M(\gamma)=\kappa,\qquad
w_M(\delta)=\gamma=\Lambda^V .
$$

共尾度的等号因为 $s\in M$，而 $V$ 中也没有更短的共尾列。此推论没有把 $\Lambda^V$ 与 $(\delta^{+\kappa})^M$ 认作同一基数。前者是在 $V$ 中计算的最早候选长度。

## 7　给定目标索引时，只检查最早足够的那一段

第 4 节的 $t_\alpha$ 同时适用于全部目标索引。若只关心指定的 $\xi$，令 $q_\alpha(a)<t_\alpha$ 是 $C_a\cap\alpha$ 在首次出现枚举中的位置，从零开始计数。定义

$$
s_\alpha=\min\{\rho\le t_\alpha:\{a:q_\alpha(a)<\rho\}\in U\}.
$$

这些量在外部由表和 $U$ 唯一确定。在每个含原关系的上述 $M$ 里，用 $U_0$ 逐个测试这些初段所得的 $s_\alpha$ 与外部完全相同。因为被测试的每个逆像都已在 $M$ 内。因而在 $M$ 中有

$$
w_M(\alpha)\le |s_\alpha|^M\le s_\alpha\le t_\alpha.
$$

故第 4 节的充分条件可把 $t_\alpha$ 换为 $s_\alpha$，此时结论针对给定的 $\xi$。这里没有依次选取使行数最少的集合。

还可以完全在外部看见一种必要的增长。若全局失败，则 $s_\alpha$ 不减且在 $\delta$ 下无界。单调性是因为从短初段到长初段，原来每个首次代表仍是其长限制的首次代表，且对应于 $a$ 的新代表位置只能往后移。无界性由 [最小行数式 (3)](InternalWidths.md)得到。每个 $t_\alpha<\delta$，因为给定 $\alpha$ 可单射到 $\eta$，而 $\delta$ 不能单射进 $\mathcal P(\eta)$。

对所有充分大的 $\alpha$，$s_\alpha$ 是极限序数。否则若 $s_\alpha=\beta+1$，在一个 $U_0$ 成员上有 $q_\alpha=\beta$，故 $w_M(\alpha)=1$，与 $w_M$ 不减且无界相冲突。对这些极限值，截去 $q_\alpha\ge s_\alpha$ 的例外，补零得到 $\bar q_\alpha:\gamma\to s_\alpha$。由最小性，任何严格低于 $s_\alpha$ 的界都不能在 $U$ 意义下界住 $\bar q_\alpha$。用[同一个小投影](SmallProjection.md)，得到

$$
\sup j\,''s_\alpha\le j(\bar q_\alpha)(\xi)<j(s_\alpha),\qquad
\kappa\le\operatorname{cf}^V(s_\alpha)\le|\mu|^V<\eta .
$$

最后一个上界是因为模 $U$ 分解 $\bar q_\alpha$ 的函数必须从 $\mu$ 共尾映到 $s_\alpha$，下界由 $U$ 的 $\kappa$ 完备性得到。这给出了由原始资料直接计算的必要条件，不要求先选哪一个内模型来计算最小行数。
