# 同一整段上同时超过长列中的所有函数

第三十七轮　2026-12-28　[共同像段](SimultaneousTraces.md) · [原来的非支配定理](WellorderedBounds.md) · [本轮总结](Round37Summary.md)

## 1　从闭无界测试回到上界问题

仍取[指定的 $\eta<\delta=\eta^+$](SmallProjection.md)，$J=j\restriction V_\delta$，$\kappa=\operatorname{crit}(j)$。给定一族 $g_i:\delta\to\delta$，$i\in I$，其中 $\delta\not\hookrightarrow\mathcal P(I)$。包括所有序数长度 $\xi<\delta$ 和 $I=V_\eta$ 的情形。假设每个 $g_i$ 分别属于某个 $j(F)$，其中 $F$ 是可良序的 $\delta\to\delta$ 函数族。$F$ 可依赖 $i$，不要求预先给出所有这些族的一份选择。

**定理。** 对每个 $\zeta<\delta$，以及每个满足 $\tau<j(\tau)$ 的无限正则基数 $\tau<\eta$，平稳多个 $\alpha<\delta$ 同时满足

$$
\begin{gathered}
\operatorname{cf}(\alpha)=\tau,\qquad
j\,''\alpha\subseteq\alpha,\qquad
\forall i\in I\quad\big(g_i\,''\alpha\subseteq\alpha,\quad g_i\,''j(\alpha)\subseteq j(\alpha)\big),\\
\exists u\quad \alpha+\zeta<u<j(\alpha),\qquad
\forall i\in I\quad g_i\,''u\subseteq u.
\end{gathered}
\tag{1}
$$

这里平稳指与 $V$ 中每个给定的闭无界集相交。特别地，对这些 $\alpha$ 和相应的 $u$，

$$
\forall \beta\in[\alpha,u)\qquad
\sup_{i\in I}g_i(\beta)\le u<j(\alpha)\le j(\beta).
\tag{2}
$$

区间长度可以超过任意预先指定的 $\zeta<\delta$。甚至 $\sup\{g_i(\beta):i\in I,\ \beta<u\}\le u$。取 $\tau=\kappa$ 即可用，此外[被移动的正则基数在 $\eta$ 下共尾](FixedGaps.md)。$\kappa$ 正则，因为若有长度小于 $\kappa$ 的共尾列，取像后各个值不变，却应在 $j(\kappa)$ 中共尾。

## 2　证明

对每项取闭无界集 $C_i=\{x<\delta:g_i\,''x\subseteq x\}$。闭性直接验证，无界性由 $\delta$ 正则和反复取严格上界得到。这个运算只用纯集合定义，故每个 $C_i$ 分别来自一张可良序闭无界集表的像。令 $D=\bigcap_i C_i$。

由[极限点定理](LimitReflection.md)，对给定的 $\tau,\zeta$，平稳多个 $\alpha$ 有共尾度 $\tau$，满足 $j\,''\alpha\subseteq\alpha$、$\alpha+\zeta<j(\alpha)$，且 $\alpha,j(\alpha)$ 都是 $D$ 的极限点。因此二者都在 $D$ 内，还可取 $u\in D\cap(\alpha+\zeta,j(\alpha))$。这给出 (1)。若只知 $\delta\not\hookrightarrow\mathcal P(I)$，先按[长交第 2 节](LongIntersections.md)把交重排为 $V_\eta$ 编号的交，再应用该定理。若 $I$ 为空，用一项恒零函数替代即可。对每个 $\beta<u$，各 $g_i(\beta)<u$，而当 $\beta\ge\alpha$ 时，$j(\beta)\ge j(\alpha)>u$，得到 (2)。$\square$

**只需较短清单时。** 对 $I\in V_\eta$ 可直接把给定源闭无界集与 $j\restriction\delta$ 的闭合点和所有 $(\zeta+1)$ 的左倍数相交，用[共同像段](SimultaneousTraces.md)取得 $e$。在 $\alpha=e(\tau)$、$w=\sup j\,''\tau$ 处有 $j(e)(w)=\alpha$，且可取 $u=j(e)(w+1)$。同一条 $e$ 可处理所有适用的 $\tau$。在较长清单的证明中，压缩以后的 $j(e)(w+1)$ 未必属于原来的交，故使用极限点另取 $u$ 十分必要。

## 3　对保留目标的嵌入族作一次转移

设 $X\subseteq\mathcal E_\delta$ 且 $J\in j(X)$，$\mathcal E_\delta$ 是 $V_\delta$ 的非平凡自初等嵌入组成的集合。固定一个可良序的函数族 $F\subseteq{}^\delta\delta$。令 $X_F$ 由下列 $K\in X$ 组成。

> 对每个 $\xi<\delta$ 及每一列 $f:\xi\to F$，以及每一族 $f:V_\eta\to F$，每个 $\zeta<\delta$ 和每个满足 $\tau<K(\tau)$ 的无限正则 $\tau<\eta$，把 (1) 中的 $j,g_i$ 换成 $K,f(i)$ 后，满足条件的 $\alpha$ 构成平稳集。

则

$$
J\in j(X_F).
\tag{3}
$$

因为定义 $X_F$ 只量化集合，平稳性也只量化 $\delta$ 的闭无界子集。取像后 $\eta,\delta$ 固定，目标侧检验的是**所有** $\xi<\delta$ 及所有 $\xi\to j(F)$ 的序列和 $V_\eta\to j(F)$ 的族，包含不能逐项写成 $j(f_i)$ 的序列。第 1 节恰好给出对 $J$ 的这条断言。于是 (3) 成立。

特别地，$X_F$ 非空。同一个 $K\in X_F$ 对付每一条允许的序列，见证的区间可以随序列改变。若某个 $K$ 不移动 $\eta$ 以下任何正则基数，上述条件对它为空真。为排除此情形，可再要求 $\operatorname{crit}(K)<\eta$，因 $\kappa<\eta$，取像后仍保留 $J$。此时至少可取 $\tau=\operatorname{crit}(K)$。因此对每个 $X,F$ 可保留目标地排除所有被某条长度小于 $\delta$ 的 $F$ 中函数列的逐点上确界最终支配的候选。这里的临界点由 $K$ 决定，未给每个 $K$ 指定原来的 $\kappa$。

若源表另有一列指标 $Y$ 且没有从 $Y$ 的子集到 $\delta$ 的满射，按[原来的第 4 节](WellorderedBounds.md)把每一行逐点取上确界，得到可良序的函数族。对上确界得到的共同严格不等式也对该行所有分量成立。由此可同时处理少于 $\delta$ 行，每行可包含所有这些附加指标。

## 4　确定最少需要多少项

给定包含全部常值函数的可良序族 $F$。在 $j(F)$ 内考虑最小的子族基数，使该子族的逐点上确界最终不低于 $J\restriction\delta$，这里允许上确界等于 $\delta$。最小值恰好为

$$
\delta.
\tag{4}
$$

任何少于 $\delta$ 项都由 (2) 排除。反过来，取全部 $\delta$ 个常值函数即可。若要求上确界仍取值于 $\delta$，同一上界也能达到，只需给 $F$ 加入全部单点支撑函数。对每个 $\alpha<\delta$ 在目标族内取在 $\alpha$ 处值为 $j(\alpha)$、其余位置为零的函数。它们的上确界正好等于 $J\restriction\delta$。这一步的选取发生在目标侧，不要求这列函数整体属于 $j$ 的值域。

特别地，若 $X$ 中每个 $K$ 都存在少于 $\delta$ 个 $F$ 中的函数，其逐点上确界最终支配 $K\restriction\delta$，则 $J\notin j(X)$。这个推论不需要给出为每个 $K$ 选择子族的一张总表。把上确界换成 $V_\eta$ 编号的逐点上确界也一样。先前[有序上界定理](WellorderedBounds.md)在此处只直接处理单个函数。

本轮的[长交定理](LongIntersections.md)另证少于 $\delta$ 项的闭无界交保留全部记录。它还给出本节结论的另一条证明，直接对长交使用第 2 节末段的共同像段论证即可。[第四十二轮](GlobalProjection.md)又证明 $j(F)$ 中每个函数都有某个 $j(b)$ 作为逐点严格上界，对少于 $\delta$ 项的给定序列还可共用同一个上界。
