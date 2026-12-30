# 第 48 轮　一个在第二个新下标首次下降的局部对照

2026-12-29　[方向 I](../work/48_directions.md) · [回读定理](SeedRecovery48.md) · [理论边界](../04_审计/ConsistencyCalibrationTheory.md)

## 1　前提、选择和适用范围

**条件性结果。** 本篇单独在 ZFC 中工作，假定存在不可数基数 $\kappa$ 上的正规非主 $\kappa$ 完备超滤子 $U$，并在下面选择的 $M$ 处有 $2^M=M^+$。可用 GCH 作方便的较强前提。这里允许 AC，因而也允许 DC、可数选择和集合商截面。下文标明选择用途。仅对照两个序数商的大小、下标和投影关系，不能将本篇前提或结论传回项目的无选择理论。

令 $i:V\to W$ 是由 $U$ 得到的通常良基正规超幂，$W$ 为其传递坍缩。这里使用 ZFC 中的超幂定理。特别是 Łoś 定理的存在步可先用收集取得集合界，再用 AC 选逐坐标见证。若有可数下降列，在一个共同秩界内取代表后，由可数完备性得到同一坐标的下降列。用正规性，恒等函数类坍缩到 $\kappa$，且每个超幂元素都形如 $i(f)(\kappa)$。$W$ 是含全体序数的 ZFC 内模型，$\operatorname{crit}(i)=\kappa$。本篇不使用 $W=V$。

取 $\eta>i(\kappa)$ 为共尾度 $\omega$ 的强极限基数。例如从高于 $i(\kappa)$ 的基数开始迭代幂集基数运算并取可数极限。令 $\delta=\eta^+$，按 **外部 $V$** 从零起枚举 $\delta$ 以上的正则基数 $r_\alpha$，置
$$
\vec r=\langle r_\alpha:\alpha<\kappa\rangle,\qquad
M=\sup_{\alpha<\kappa}r_\alpha,\quad R=r_\kappa,\qquad P=\prod_{\alpha<\kappa}r_\alpha .
$$
ZFC 中所有无限后继基数正则，故 $R=M^+$，$r_{\kappa+1}=R^+$，并有 $\operatorname{cf}(M)=\kappa$。对 $b<i(\kappa)$ 定义
$$
U_b=\{A\subseteq\kappa:b\in i(A)\},\qquad
\chi_b=\operatorname{otp}(P/U_b),\qquad
\beta_{\rm cmp}=\min\{b<i(\kappa):\chi_b<r_b\}.
$$
比较的右边始终用外部 $r_b$。

**结论。** 这组局部对象满足
$$
\boxed{\quad\chi_\kappa=R,\quad R<\chi_{\kappa+1}<R^+,\quad
\operatorname{cf}^V(\chi_{\kappa+1})=R,\quad
\beta_{\rm cmp}=\kappa+1 .\quad}
\tag{1}
$$
且 $U_{\kappa+1}$ 不正规，可推前到 $U$。因此仅从商序型的数值比较、正常的临界点测度与这个推前关系，不能在该对照来源一致的前提下推出矛盾。这里“正常”仅指临界点处的正规性。

## 2　源端固定性和两个求值

对 $x<\eta$，所有小于 $i(x)$ 的序数均由 $\kappa\to x$ 函数表示，$x=0$ 时单独显然。因此 $|i(x)|\le |x|^\kappa<\eta$，最后一个严格界来自强极限及 $\kappa<\eta$。取一条可数共尾列，$i$ 固定其下标并保持取并，得 $i(\eta)=\eta$。若某无限基数 $\lambda$ 固定，则
$$
\lambda^+\le i(\lambda^+)=(\lambda^+)^W\le\lambda^+ .
$$
后一个不等号使用 $W$ 中的双射也是 $V$ 中的双射。故 $\delta$ 固定。依次到每个 $\alpha<\kappa$，前面的序列下标逐点固定，取其上确界再取后继基数也固定。更明确地，$r_\alpha=(\sup(\{\delta\}\cup\{r_\nu:\nu<\alpha\}))^+$，所以 $i(r_\alpha)=r_\alpha$。

求值 $[f]_{U_b}\mapsto i(f)(b)$ 给到 $i(\vec r)(b)$ 的序嵌入。对 $b=\kappa$，任一 $z<i(\vec r)(\kappa)$ 有形式 $i(g)(\kappa)$，域外和各行越界处可统一改成零而保留在 $\kappa$ 处的值，故求值满射。对 $b=\kappa+1$，在源端先将 $g$ 改写成后继位置读取前一项的函数，再在相应 $r_\alpha$ 越界处补零。因 $b$ 是 $\kappa$ 的后继，同样满射。于是
$$
\chi_\kappa=i(\vec r)(\kappa)=(M^+)^W\le R,\qquad
\chi_{\kappa+1}=i(\vec r)(\kappa+1)=((\chi_\kappa)^+)^W .
\tag{2}
$$
$W$ 计算第一式时的前 $\kappa$ 项确是 $r_\nu$（$\nu<\kappa$），其上确界是同一序数 $M$。对 $b<\kappa$，$U_b$ 是主超滤子，$\chi_b=r_b$。

## 3　外部共尾度与严格上界

两个测度 $U_\kappa,U_{\kappa+1}$ 均含全部尾段。对 $b$ 为这两者中任一位置，若 $\operatorname{cf}(\chi_b)\le M$，在本篇的 **AC** 下取一张 $M$ 长的实际代表表 $\langle f_t:t<M\rangle$，其商类共尾。这里可重复代表。令 $m_\alpha=\sup_{\nu<\alpha}r_\nu<r_\alpha$，由正则性
$$
g(\alpha)=\sup_{t<m_\alpha}(f_t(\alpha)+1)<r_\alpha .
$$
对每个给定 $t<M$，$m_\alpha>t$ 在尾段成立，故 $[g]$ 严格超过整表，矛盾。这一步是有选择对照中的普通乘积计算。它从一条商类列取得实际代表，不能用作完整目标的反证步骤。

于是 $\operatorname{cf}(\chi_b)>M$。由 (2)，$\chi_\kappa=R$ 且 $\chi_{\kappa+1}=(R^+)^W>R$。另一方面，函数图给 $P\hookrightarrow\mathcal P(\kappa\times M)$。在这里的 AC 下，可从商到 $P$ 取截面。用 $2^M=M^+$ 即得 $|\chi_{\kappa+1}|\le R$，故 $\chi_{\kappa+1}<R^+$ 且其共尾度恰为 $R$。这证明 (1)。

定义 $a$ 为后继序数取前驱，非后继处填零。$i(a)(\kappa+1)=\kappa$，所以 $a_*U_{\kappa+1}=U$。该函数在 $U_{\kappa+1}$ 大集上退缩，推前又非主，故 $U_{\kappa+1}$ 不正规。这一处不需要再选代表。

## 4　哪些前提确定失败

| 检验 | 本对照中的事实 | 与完整目标的关系 |
|---|---|---|
| 外部正则列与像列 | 在 $b\le\kappa$ 时相同。在 $\kappa+1$ 处，$i(\vec r)(\kappa+1)=(R^+)^W<R^+$ | 完整目标要求 $j(\vec r)(b)=r_b$ 对所有 $b<j(\kappa)$ 成立。对照恰在首次下降处失去这项 |
| 目标中缺失的点 | 两个求值都满射到各自的内部因子，因而按序数秩写出的求值函数为恒等 | 原项目在 $\beta$ 处有 $\chi_\beta<s<r_\beta$，求值像只共尾于 $s$ |
| 短支撑 | 对每个序数 $\xi<i(\gamma)$，可取 $f:\kappa\to\gamma$ 使 $\xi=i(f)(\kappa)$。$A=\operatorname{ran}f$ 大小至多 $\kappa<\eta$，且 $\xi\in i(A)$ | 对照根本没有 $\Gamma=M$，也没有相应 $s$ |
| 选择与后继测度 | 对照有 AC，在这个环境中可测基数不能为后继 | 完整目标的指定层和可测后继结论没有得到实现 |

因此这只校准**外部数值版**的首次下降，且明确给出为什么它不能校准实际缺口。没有得到 $T_{\rm set}^j$ 或其 $\beta>\kappa$ 分支的相对一致性，也没有使用这一对照反推实际 $\beta$ 的数值。
