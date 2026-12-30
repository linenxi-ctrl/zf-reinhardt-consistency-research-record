# 第四十四轮证明审计

2026-12-29　[规范推前与恢复](../01_主线/RegularSeedRecovery.md) · [正则分支排除证明](../01_主线/ShortSupportLift.md) · [交接](../HANDOFF.md)

**审计判断。** 按[第 43 轮后复核 §5](Post43ProofReview.md)给出的记号重新推导，两条等式、四项等价和位置检验成立。新证明给出 $\Gamma\le M$。结合既有下界得 $\Gamma=M$。本轮为单人推导和自查，尚无第二位研究者独立核验。

## 1　恢复问题中的量词

| 检查点 | 核查结果 |
|---|---|
| $\operatorname{cf}(s)=R$ | $j\restriction R$ 严格递增共尾。对一条假设的短共尾列逐项取最小越过下标，得到 $R$ 的短共尾列 |
| 哪些超滤子正规 | 第 43 轮在 $\Gamma=R$ 下证明 $W$ 几乎所有 $D_i$ 正规。$U_\kappa^j$ 由临界点证明正规。没有这样假设 $W$ 或 $U_s$ |
| 从各行到单一测试 | 用同一个 $E=\{x:\operatorname{cf}(x)=r_{a(\pi(x))}\}$。在每个有效行只取两个 $D_i$ 成员的交，不跨行取交 |
| 列举位置 | $\delta$ 固定，$j(\vec r)$ 的长度是 $j(\kappa)$。下标 $\kappa$ 处为 $R$，而 $j(R)$ 的下标是 $j(\kappa)$ |
| 推前及逆 | 对每个 $X\subseteq\kappa$ 检验 $a^{-1}[X]$。不能由测度推前相等直接推出逆函数或种子相等 |
| 条件 1–3 | 1 和 2 是同一张 $g$ 的两个读法。3 给唯一逆关系，用零补齐，未从非单点纤维任取代表 |
| 条件 4 | $L_\kappa\subseteq L_s$ 只用正向标签。反向逐个 $f$ 取一张分解表。由 $u\in L_\kappa$ 恢复时须在源端截去 $\mu$ 外的值 |
| 位置检验 | $j(d)(u)<\kappa$ 足以保证像值固定，从而读回常值。若 $d\ge a$ 在大集上成立，尚不能由此断言无左逆 |

用直接读取共尾度下标的 $b:R\to\kappa$ 再算一次 $j(b)(s)=\kappa$。这一步与分解无关。靠小投影取得的标签和靠正规纤维取得的标签在后一种构造适用时模 $W$ 相同。

## 2　新证明的关键断言

写 $D_e(X)=\{A\subseteq X:A\hookrightarrow e\}$。这使所有大小界都是纯集合公式。把 $j(M)$ 作为一个单独的序数参数 $Y$。先以含 $j$ 的替代构造 $p=\{\langle A,j(A)\rangle:A\in D_\eta(M)\}$，再取像的断言为
$$
\begin{aligned}
\Phi(X,Y,e,p)\quad\equiv\quad
 &p:D_e(X)\to D_e(Y)\\
 {}\land{}&(\forall A,A'\in D_e(X))\ (A\subseteq A'\Rightarrow p(A)\subseteq p(A'))\\
 {}\land{}&(\forall B\in D_e(Y))(\exists A\in D_e(X))\ B\subseteq p(A).
\end{aligned}
$$
$\Phi$ 不含类符号。首先在 $V$ 内从逐点短支撑证明 $\Phi(M,j(M),\eta,p)$。初等性给出 $\Phi(j(M),j(j(M)),\eta,j(p))$。

| 对象 | 定义域或归属 | 此处允许的运算 |
|---|---|---|
| $s$ | $s<j(R)<j(j(M))$ | 用单点 $\{s\}$ 测试 $j(p)$ 的共尾性。并无 $s<j(M)$ |
| $B$ | $B\in D_\eta(j(M))$ | 只知 $s\in j(p)(B)$，未认定 $B$ 是像输入 |
| $A$ | $A\in D_\eta(M)$ | $B\subseteq p(A)$。这里容许 $\lvert A\rvert=\eta$ |
| $p(A)$ | $p(A)=j(A)\in D_\eta(j(M))$ | 先用单调性，再用 $j(p)(j(A))=j(p(A))$ |
| $C$ | $C=p(A)\cap R\in D_\eta(R)$ | $s\in j(p(A))\cap j(R)=j(C)$。$C$ 在 $R$ 有界，产生矛盾 |

**反向检查。** 对任一 $A\in D_\eta(M)$，$p(A)\cap R$ 有界，故 $s\notin j(p)(p(A))$。由单调性，所有包含在某个 $p(A)$ 内的 $B$ 都满足 $s\notin j(p)(B)$。逐点短支撑经合并恰好覆盖全部这类输入，迫使 $s\notin\bigcup\operatorname{ran}(j(p))$。另一方面，单独把 $\bigcup\operatorname{ran}(p)=j(M)$ 取像便得该并集为 $j(j(M))$。此核对只需对并集等式及单调性取像，甚至可省去对共尾性本身取像。两种写法共享同一个合并引理。

**常见误步。** 对任意 $B$ 写 $j(p)(B)=j(B)$ 没有依据。只化简像输入。也不能把 $j(A)$ 换成 $j\,''A$，不能把 $j(p)$ 当作 $p$，没有用 $(V,\in,j)$ 的自初等性。$M$ 和 $R$ 均未当作不动点。

## 3　无选择的命中表复查

主文可直接调用[第 35 轮 §2](../01_主线/SmallProjection.md)。该处两次应用 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11)，分别以 $\eta_{n+1}$ 处理 $\eta_n$ 个要求及以 $\eta_0$ 处理可数多个命中表集合，相关假设见[原文摘录](../work/ds_B5_small_projection.md)。以下仅从指定层的反射性质重推本轮所需的版本，供交叉核查。

**引理。** 设 $\eta$ 为不可数极限基数，$\operatorname{cf}(\eta)=\omega$，且对每个 $\theta<\eta$ 和 $\nu>\eta$，有 $\bar\nu<\eta$ 和初等 $e:V_{\bar\nu}\to V_\nu$ 使 $e(\theta)=\theta$。则对任意长度 $\le\eta$、每项非空的集合序列，有一张定义域包含于 $V_\eta$ 的表，其值域命中每一项。

这里的反射性由各 $\eta_n$ 的 almost supercompact 性给出。为给定的 $\theta$ 取 $\theta<\eta_n$ 即可。下面的论证在 ZF 内进行。命中表总可删去族的并集以外的输出。

**长度小于 $\eta$。** 假设存在反例，令 $\theta<\eta$ 为最小失败长度。空族用空表，后继步可将旧表输入改为 $(0,x)$，将末项中的一个元素放在 $(1,0)$，故 $\theta$ 是极限序数。取足够大的无限初始序数 $H>\eta$，使一份反例属于 $V_H$，置 $\nu=H+\eta$。

在 $V_\nu$ 中，$H$ 是最大无限基数，因为 $[H,H+\eta)$ 内所有序数都与 $H$ 等势，相关图仅增加有限秩。$\eta$ 是未能写成 $\operatorname{otp}([H,t))$ 的最小序数，其中 $t\ge H$ 为段内序数。故 $\eta$ 在该段无参数可定义。这个计算与[任意底集拼合 §2](../01_主线/SmallDomainReflection.md)相同。

用反射性取 $e:V_{\bar\nu}\to V_\nu$，$\bar\nu<\eta$，$e(\theta)=\theta$。目标段满足“有长度 $\theta$ 的反例”，其中 $\eta$ 按上段定义。反射该存在断言，再取一份源见证的像 $\vec S=e(\bar{\vec S})$。这个目标见证仍是外部的反例。确实，若有外部命中表，删去不在 $\bigcup_{\alpha<\theta}S_\alpha$ 中的输出后，图的秩至多比 $V_\eta$ 和 $\vec S$ 两者的秩上界高有限步，因 $\nu$ 为极限高度而属于 $V_\nu$。同理，目标段对每个初段是否有命中表计算正确。

固定任一 $i<\theta$。因 $e(i)<e(\theta)=\theta$，由 $\theta$ 的最小性，$\vec S\restriction e(i)$ 有一张值域包含于各项并集的命中表。由初等性，有某个 $t\in V_{\bar\nu}$ 使 $e(t)$ 即为一张这样的表，因为 $\vec S,e(i),\eta$ 都在像内。只使用这一逐项存在性。在外部，对**所有**满足“$e(t)$ 是 $V_\eta$ 上的部分函数且值域在 $\bigcup_{\alpha<\theta}S_\alpha$ 中”的 $t\in V_{\bar\nu}$，同时规定
$$
T(t,x)=e(t)(x)\qquad (x\in\operatorname{dom}(e(t))).
$$
$\bar\nu<\eta$，故每对 $(t,x)$ 属于 $V_\eta$。给定 $\alpha<\theta$，取 $i=\alpha+1<\theta$，则 $e(i)\ge i>\alpha$，前述存在性保证 $T$ 命中 $S_\alpha$。矛盾。没有假定原反例在像内，也没有选择一列 $t_i$。

**长度等于 $\eta$。** 固定一列共尾的 $\eta_n<\eta$。对给定族，令 $T_n$ 为所有在 $V_\eta$ 上部分定义、输出在该族并集中、能命中前 $\eta_n$ 项的表的集合。各 $T_n$ 非空。把已证的 $\omega<\eta$ 情形用于 $\langle T_n:n<\omega\rangle$，得命中表 $h$，将其值域限制在 $\bigcup_n T_n$ 内。对每个 $h(v)$ 和它的每个有效输入 $x$，以 $(v,x)$ 输出 $h(v)(x)$。所得表命中原族。没有取可数选择函数。$\square$

**支撑并集的大小。** 本轮只将上面获得的表用于大小 $<\eta$ 的序数子集。每项都有唯一递增枚举，长度严格小于 $\eta$。把枚举位置与表输入配对，给出从 $V_\eta$ 的子集到并集的满射。$\Theta(V_\eta)=\eta^+$ 遂给出大小 $\le\eta$。没有断言奇异基数 $\eta$ 对 $<\eta$ 大小的并封闭。

## 4　依赖和范围

* 此次 $\Gamma\le M$ 的证明依赖[指定层 §5](../01_主线/WellorderedBounds.md)、正则基数列和命中表。未调用指定后继上的测度、比较秩或全局分解。外部输入包括指定层构造所需的 almost supercompact 基数无界和后继共尾度界，以及正则基数无界。
* 等式的另一半调用[第 43 轮 §3](../01_主线/SupportThreshold.md)。若 $\gamma<M$，某个 $\alpha<\kappa$ 满足 $\gamma<r_\alpha$，故 $(\delta,\gamma]$ 中正则基数不足 $\kappa$ 个，不可能有 $\kappa$ 个可测基数。上游证明链保留该轮的依赖。
* 推前与四项等价没有给出一般恢复定理。$g$ 存在和不存在两种附加假设都受同一反证覆盖。本轮不把空前提下的蕴含当作构造，也未开展奇异分支或相对一致性研究。

## 5　机器核查

[ShortSupportLift.lean](../05_Lean形式化/ShortSupportLift.lean) 的[日志](../05_Lean形式化/ShortSupportLift.log)列出 11 条抽象命题。前 6 条把部分函数图的合并、共同覆盖、第二次覆盖和截断矛盾串联起来。后 5 条检查标签单射消去、推前判定、左逆、唯一逆图及两个求值集合的比较。`noRegularBranch` 把命中表原则、配对输出界、纯公式转移以及正则有界性等列作前提。`q` 与 `img` 是不同参数，只有在 `p A` 处要求单向求值传递。实际集合论中的初等性、反射和基数估计仍由纸面证明承担。

[有限脚本](../work/44_support_check.cjs)核查 1,215 组标签与限制集、13,207 组命中表合并和 4,896 组共尾传递，含 7 项边界测试。二元函数的限制只检查因子分解的有限对应，未把任意非空限制集当作超滤子。删除单调性、共同覆盖、第二次覆盖或像输入求值条件分别可以失败。

使用 Lean 4.33.1 及 `-DwarningAsError=true` 顺序运行 47 个文件，再用 Node 24.22.1 顺序执行 10 个有限脚本，退出码均为零。新增的 11 条打印结果均未列出公理依赖。全库 429 条打印结果中 13 条出现 `Classical.choice`，均来自 6 个旧文件。该统计本身不判定纸面证明有无使用集合论 AC。

[全库顺序复查日志](Round44Validation.log)及[命令](../PROJECT_MAP.md)供复跑。机器检查不构成 $\mathsf{ZF}(j)$ 的完整形式化。
