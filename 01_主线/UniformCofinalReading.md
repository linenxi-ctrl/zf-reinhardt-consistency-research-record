# 第 47 轮的统一共尾读数

2026-12-29　单 AI 专项复核　[逐项审计](../04_审计/UniformCofinalReadingAudit.md) · [第 47 轮](Round47Summary.md) · [第二阶段 §2](CalibrationH1.md) · [交接](../HANDOFF.md)

**结论　没有从完整目标和第 47 轮的已有数据构造出统一共尾读数。建议暂停反证。** 在 $\beta=\kappa$ 下，正规性排除大集上的共尾列截面，乘积对角排除共尾商类的同时代表。要由此否定该分支，还缺少一份独立的存在性证明。$\beta>\kappa$ 的排除问题仍完全开放。本次没有证明任何相容性或不可证性。

下表的端点和共尾度均按 $\beta=\kappa$ 理解。

| 具体读法 | 已能无选择地读出 | 第一个失败点 |
|---|---|---|
| 在新种子处读序数 | 能进入 $(M,R)$，例如读到 $M+1$ | $\beta=\kappa$ 时，长度 $<M$ 的源表在 $R$ 内的所有读数都小于 $s$，而 $F$ 几乎处处 $x>s$ |
| 在端点 $x$ 读整族共尾列 | 可精确读出全部候选 $\mathcal C_x$ | 没有给出一个随 $x$ 统一确定的成员。逐列取最小值丢掉共尾性 |
| 在 $\kappa$ 读商类 | 有唯一序数值，且可沿商类列共尾于 $s$ | 缺的是取值在 $P$ 中的代表表。即使固定种子值，$j(Q)$ 中函数的初段仍可取遍 $P$ |

## 1　先复核序数像障碍

用[完整理论 §1](../04_审计/ConsistencyCalibrationTheory.md)的一排序 $T_{\rm set}^j$。含 $j$ 的分离、替代用于形成集合图，初等性只转移带集合参数的纯公式。保留第 47 轮指定层 $\delta=\eta^+$ 与 $\Gamma=M$。下文的 $\delta$ 即第二阶段的 $\delta_{\rm old}$。

$\kappa=\operatorname{crit}(j)$，$\kappa_1=j(\kappa)<\eta$。从零起列举严格大于 $\delta$ 的正则基数 $r_\alpha$。令
$$
\vec r=\langle r_\alpha:\alpha<\kappa\rangle,\qquad
M=\sup_{\alpha<\kappa}r_\alpha,\qquad R=r_\kappa .
$$
由于 $j(\delta)=\delta$，枚举的纯定义给 $j(\vec r)(b)=r_b$（$b<\kappa_1$）。故各 $r_\alpha$（$\alpha<\kappa$）固定。$R$ 正则且 $\kappa<R$，所以 $M<R$。$\kappa+1<\kappa_1$，所以 $j(M)=\sup_{b<\kappa_1}r_b>R$。对 $t<M$ 取 $t<r_\alpha<M$，对 $t\ge M$ 直接用保序，得到
$$
t<M\ \Longrightarrow\ j(t)<M,\qquad
t\ge M\ \Longrightarrow\ j(t)\ge j(M)>R. \tag{1}
$$

因此任意序数的正次迭代都避开 $[M,R]$。设 $M<x<R$ 为极限序数，序数起点集 $D$ 可依赖 $x$。若 $D\cap(M,x)$ 在 $x$ 内有界，置
$$
d=\sup(\{M\}\cup(D\cap(M,x)))<x .
$$
所有起点均满足 $t\le d$ 或 $t\ge x$。由 (1)，取 $j$ 值保留此性质。取任意一组已有值的上确界也保留此性质，因为有一项达到 $x$ 就足够，否则各项均 $\le d$。沿良基生成步骤归纳，删去越界项后仍有同一界。反过来，若起点在 $(M,x)$ 已共尾，零步就有共尾集，尚未由此取得统一的短枚举。这个证明只涉及序数操作。

## 2　新下标能越过哪一段

沿用[首个缺口 §§1–3](FirstUnsupportedSeed.md)、[底集阈值](ShortSupportLift.md)和[首次下降判据](SingularSeedRank.md)。令
$$
H=\bigcup\{j(A):A\subseteq M,\ |A|<\eta\},\qquad
s=\min(j(M)\setminus H),\qquad C=r_\beta .
$$
$C$ 是严格大于 $s$ 的首个正则基数，$\beta$ 是它在正则列中的下标。已有 $M<s<C$、$H\cap C=s$。由 $\Gamma=M$ 可知对每个 $\lambda<M$ 及 $b<j(\lambda)$，都有某个 $B\subseteq\lambda$ 满足 $|B|<\eta$ 且 $b\in j(B)$。这里的 $s$ 始终是 $M$ 上的缺口。

**先验证确能进入序数像避开的区间。** 令 $p(\alpha)=\sup_{\nu<\alpha}r_\nu$，$p^+(\alpha)=p(\alpha)+1$（$\alpha<\kappa$）。由 $r_\alpha$ 正则且为无限初始序数，两函数都在 $P=\prod_{\alpha<\kappa}r_\alpha$ 内。转移定义给出
$$
j(p)(\kappa)=M,\qquad j(p^+)(\kappa)=M+1 .
$$
$\kappa$ 是新下标，(1) 没有限制这种求值。

**再核对全部短表能到哪里。** 以下假设 $\beta=\kappa$，因而 $C=R$。在这一分支有精确等式
$$
\{y<R:\exists\lambda<M\ \exists f\in{}^\lambda M\quad
                 \exists b<j(\lambda)\quad y=j(f)(b)\}=s . \tag{2}
$$
给定一次求值，用 $\Gamma=M$ 只为这一个 $b$ 取上述 $B$。令 $A=f[B]$，则 $|A|<\eta$，并且
$$
j(f)(b)\in j(f)[j(B)]=j(A).
$$
读数若小于 $R$ 就在 $H\cap R=s$ 内。反过来，每个 $y<s$ 都在某个短支撑的像 $j(A)$ 内。取 $A$ 的递增枚举，取像后满射到 $j(A)$，即给出一次所需的求值。两向都没有同时选择支撑。

对任意序数值表 $f$，若长度 $<M$，把源端 $\ge M$ 的值改为零。取像后原有的 $<R$ 读数不变，因为 $R<j(M)$。故 (2) 的上界仍适用。特别地，对 $s<x<R$ 和任意 $\theta<M$ 长的序数列 $c$，即使读取 $j(c)$ 的**所有新旧位置**，所得 $<x$ 的值也全都 $<s$。允许所有这样的源列一起参加，再用 (1) 和上确界，端点内也至多到 $s<x$。

式 (2) 没有限制长度为 $M$ 的任意表，也不把集合 $j(X)$ 的成员都认作点像。下面分别检验这些区别。

## 3　正规测度分支

本节一直假设 $\beta=\kappa$。由[第 45 轮 §§3–4](SingularSeedRank.md)及[第 46 轮 §§1–3](CriticalQuotient.md)，
$$
\theta=\operatorname{cf}(s)=\operatorname{cf}(\chi_\kappa),\qquad
\omega<\delta\le\theta<M<R,\qquad j(\theta)=\theta .
$$
固定性用 $\theta=\delta$ 或 $\theta=r_\nu$（$\nu<\kappa$）。

### 3.1　把测度表读到端点

记 $U=U_\kappa^j=\{X\subseteq\kappa:\kappa\in j(X)\}$。在第 45 轮的有效行集 $I\in W$ 上，已给的行测度分别作用在 $c_i=r_{a(i)}$ 上，正规、非主、$c_i$ 完备，集中于共尾度 $\theta$。由 $a_*W=U$ 和 $I\subseteq a^{-1}[a[I]]$，得 $A=a[I]\in U$。对 $\alpha\in A$，读序数 $\mu$ 中最小的有效行号 $\min\{i\in I:a(i)=\alpha\}$，取该行已有测度。在其余位置填集中于零的主超滤子。唯一值替代给出 $\vec E$。

转移关于 $A,\vec E,\vec r,\theta$ 的逐行纯公式，用 $\kappa\in j(A)$ 及上述固定性，得 $F=j(\vec E)(\kappa)$ 是 $R$ 上的正规非主 $R$ 完备超滤子，集中于共尾度 $\theta$。去掉 $s+1<R$ 个单点后仍有
$$
S=\{x:s<x<R,\ \operatorname{cf}(x)=\theta\}\in F . \tag{3}
$$
因此只需检验 $S$ 上的大集。这里没有使用 $W$ 正规或 $a$ 单射，也没有认定 $F$ 等于由 $s$ 导出的其他测度。

### 3.2　把整族候选送到新下标

式 (2) 已经排除了直接读取短表的办法。改用一张长为 $M$ 的集合值表
$$
D(t)=\{c:\theta\to t\mid c\text{ 严格递增且共尾于 }t\}\quad(t<M).
$$
纯初等性和 $j(\theta)=\theta$ 使每个 $x\in S$ 都满足
$$
j(D)(x)=\mathcal C_x=\{c:\theta\to x\mid c\text{ 严格递增且共尾于 }x\}\ne\varnothing .
$$
它确实给出所有候选。对固定 $\xi<\theta$，可直接算出
$$
\{c(\xi):c\in\mathcal C_x\}=[\xi,x).
$$
左边的值至少为 $\xi$。给定 $\xi\le v<x$，先在 $\xi$ 以下写恒等初段，在 $\xi$ 处写 $v$，再接任一条到 $x$ 的递增共尾列中严格超过 $v$ 的尾部。该尾部序型为 $\theta$，且 $(\xi+1)+\theta=\theta$。这里只验证给定 $x,\xi,v$ 的一次存在性。

于是逐位置取最小值产生恒等列，上确界是 $\theta<x$。逐位置取所有可能值的上确界则得到 $x$ 本身，违反严格低于端点的要求。**首个失败点**是从 $x\mapsto\mathcal C_x$ 得到一张在同一大集上逐行给出合法共尾列的函数。分离、替代和收集已经足够形成全关系，最小行号的论证在这里没有可供读取的见证编号表。

### 3.3　为什么连任意统一解码都要面对矛盾

假定在某个 $B\in F$、$B\subseteq S$ 上有实际集合函数 $\sigma$，满足
$$
\sigma(x):\theta\to x,\qquad \sup_{\xi<\theta}\sigma(x)(\xi)=x .
$$
这里连递增性也不要求。每个 $\xi$ 上，$x\mapsto\sigma(x)(\xi)$ 退缩。正规性给出 $\gamma_\xi<R$ 使 $B_\xi=\{x\in B:\sigma(x)(\xi)=\gamma_\xi\}\in F$。不同值的纤维不交，所以这个值唯一。以替代形成全列，$R$ 完备性给出 $\bigcap_{\xi<\theta}B_\xi\in F$。交内每个 $x$ 都等于同一个 $\sup_{\xi<\theta}\gamma_\xi$，违反非主性。

这证明分支内不存在所求截面。要得到新的分支矛盾，仍须另从已有数据推出 $\sigma$ 存在。仅有 (3) 和逐行非空没有完成这一步。

## 4　商序对角分支

### 4.1　单个代表、商类列和序数读数

对 $b<\kappa_1$ 令 $U_b=\{X\subseteq\kappa:b\in j(X)\}$，$\chi_b=\operatorname{otp}(P/U_b)$。先考察 $b=\kappa$，写 $q(f)=[f]_U$。分别对相等集和严格小于集取像，便有
$$
q(f)=q(g)\iff j(f)(\kappa)=j(g)(\kappa),\qquad
q(f)<q(g)\iff j(f)(\kappa)<j(g)(\kappa).
$$
于是 $e(Q)=j(f)(\kappa)$（$f\in Q$）是唯一确定的序数，给出到 $R$ 的序嵌入。定义图时只需量化“存在 $f\in Q$ 产生该值”。每个 $Q$ 确有实际成员，商为良序。

现在假设 $\beta=\kappa$。由 $\operatorname{cf}(\chi_\kappa)=\theta$，一次固定一个共尾映射 $\theta\to\chi_\kappa$，经唯一的秩同构逆映射得到共尾商类列 $\langle Q_\xi:\xi<\theta\rangle$。这只用一次存在消去，不声称共尾映射规范唯一。由 (2)，$e(Q)<s$。对每个 $y<s$，取一个 $A\subseteq M$ 满足 $|A|<\eta$ 且 $y\in j(A)$，定义
$$
f_A(\alpha)=\sup\{t+1:t\in A\cap r_\alpha\}.
$$
正则性给 $f_A\in P$，取像得 $j(f_A)(\kappa)\ge y+1$。故 $e(Q_\xi)$ 确实共尾于 $s$。这是一条到**单个** $s$ 的序数列，不能覆盖 (3) 中更大的端点。

**首个失败点**是从 $\forall\xi<\theta\ \exists f\in Q_\xi$ 得到 $\exists\vec f\ \forall\xi<\theta\ (\vec f(\xi)\in Q_\xi)$。给出这批商类上的截面就够了。对角也适用于任何其他商类共尾的 $\theta$ 长实际函数表。无需为全商选代表。

### 4.2　核查三种从种子反读函数的办法

**从集合 $j(Q)$ 限制。** 对每个 $Q\in P/U$，即使强制在 $\kappa$ 处读到正确的种子值，仍有
$$
\{h\restriction\kappa:h\in j(Q),\ h(\kappa)=e(Q)\}=P . \tag{4}
$$
事实上 $j(Q)$ 是 $j(P)$ 中的一个模 $j(U)$ 的类。$j(U)$ 在 $\kappa_1$ 上非主且 $\kappa_1$ 完备，故包含 $(\kappa,\kappa_1)$。固定这一类中的一个 $h_0$。任给 $g\in P$，把 $h_0$ 在 $\kappa$ 以下改成 $g$，在 $\kappa$ 处改为 $e(Q)$，其余不动。前 $\kappa$ 个因子没变，第 $\kappa$ 个因子是 $R$，修改后的函数仍属 $j(P)$，并与 $h_0$ 在大集上相同。反向包含由因子直接给出。这个初段没有确定原商类。

**从点像 $j(f)$ 限制。** 若已给 $f\in Q$，则 $T(f)=j(f)\restriction\kappa\in P$，且 $T(f)(\alpha)=j(f(\alpha))$。它未必属于 $Q$。例如常值 $\kappa$ 的函数变为常值 $\kappa_1$，两者处处不同。若能为各 $Q_\xi$ 同时取到一个这样的 $T(f)$，用 $j\restriction M$ 在其值域上的唯一逆逐点还原，替代就给出原代表表。指定来自点像的限制与直接取代表可以互相还原。一个已知函数的全部有限迭代限制只有可数多项，也不能命中共尾度 $\theta>\omega$ 的商。

**从整族候选或短支撑取坐标。** 对任意 $Q$ 及 $\alpha<\kappa$，$\{f(\alpha):f\in Q\}=r_\alpha$，因为改一个坐标不改变商类。测度表 $\vec E$ 在有效行上看到的这个集合总是整个因子。逐坐标取最小值得零函数，取上确界则越出因子。换用 §4.1 的 $f_A$ 也有同一问题。对 $M<y<s$ 的任一合格支撑 $A$，删去 $r_\alpha$ 以下全部点仍支撑 $y$，因为 $j(r_\alpha)=r_\alpha<y$，此时该坐标为零。向 $A$ 加入任意 $t<r_\alpha$ 则使该坐标超过 $t$。逐个 $y$ 能越过给定值，未得到统一的一列函数。

### 4.3　对角实际使用的量词

由 $\theta<M$，$A_\theta=\{\alpha<\kappa:\theta<r_\alpha\}$ 含尾段，故属于 $U$。对任一已给的 $\vec f:\theta\to P$，令
$$
g(\alpha)=
\begin{cases}
\sup_{\xi<\theta}(f_\xi(\alpha)+1),&\alpha\in A_\theta,\\
0,&\alpha\notin A_\theta .
\end{cases}
$$
在 $A_\theta$ 上，$r_\alpha$ 是大于 $\theta$ 的正则基数，故 $g(\alpha)<r_\alpha$。同一个 $A_\theta$ 见证每个 $q(f_\xi)<q(g)$。所以每张长度为 $\theta$ 的实际函数表都不共尾，无须表递增。若再独立证明某张表共尾才会产生矛盾。对角没有把 $Q_\xi$ 变成 $f_\xi$。

## 5　另一分支与停止决定

[首次下降判据](SingularSeedRank.md)给出 $\chi_\kappa<R\iff\beta=\kappa$，$\chi_\kappa=R\iff\beta>\kappa$。当 $\beta>\kappa$ 时要区分两个商。

* 对 $P/U_\kappa^j$，共尾度是正则的 $R$。长度 $\theta<R$ 时表不可能共尾，长度 $\theta\ge R$ 时所有因子 $r_\alpha<R\le\theta$，§4.3 的大集为空。
* 对首次下降的 $P/U_\beta$，仍有 $\theta=\operatorname{cf}(s)=\operatorname{cf}(\chi_\beta)$。不能从 $\beta>\kappa$ 推出 $\theta\ge M$。若 $\theta<M$，因 $U_\beta$ 含尾段，同样的对角仍以实际函数表为输入。若 $\theta\ge M$，因子大小不够。此处分解给的是 $a_*W=U_\beta$，没有据此取得 §3 的临界点测度结论。

**四项回答。** 完整目标未给出所需的独立构造。$\beta=\kappa$ 没有由此得到新矛盾。$\beta>\kappa$ 是否可排除仍完全开放。没有充分证据重启不一致性研究，建议暂停。保留[第二阶段](CalibrationH1.md)的原条件，不扩展模型，不进入 $H_2$，不另开反证轮次。
