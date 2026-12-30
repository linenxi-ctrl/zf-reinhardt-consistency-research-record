# 第四十三轮总结　超滤子分解与短支撑失效的两个候选

2026-12-28　[项目状态](../STATUS.md) · [上一轮](Round42Summary.md) · [交接](../HANDOFF.md)

> **第 44 轮更新。** [新证明](ShortSupportLift.md)将下文两个候选缩为 $\Gamma=M$。[恢复问题](RegularSeedRecovery.md)和[核查结果](../04_审计/Round44Audit.md)已另存。以下是第 43 轮结束时的记录。

## 1　比整表投影多得到什么

在[指定层](SmallProjection.md)工作。$\kappa=\operatorname{crit}(j)$，$\delta=\eta^+$，$U=U_\xi$ 是任意非零序数 $\gamma$ 上由 $\xi<j(\gamma)$ 导出的种子超滤子。沿用同一张小投影 $\pi:\gamma\to\mu$，$\mu=\eta_n<\eta$，置 $W=\pi_*U$。

[分解定理](SeedDisintegration.md)给出一列 $\delta^+$ 完备超滤子 $D_i$，集中于相应纤维的要求在 $W$ 几乎处处成立，且
$$
A\in U\quad\Longleftrightarrow\quad\{i:A\in D_i\}\in W.
$$
这列因子模 $W$ 唯一。它们可以对 $\delta$ 项取交，因而在每个因子上，任何 $\delta$ 子集表几乎处处恒定。这也给出[全局像滤子定理](GlobalProjection.md)的另一条推导。

[任意底集拼合](SmallDomainReflection.md)以 $Z=\mathcal P(\gamma)$ 为底集，把每一小批测试的完整等价类拼起来。若有测度大的行集各自有短失败，用一张低秩命中表把这些失败合并成同一小批测试，就会违反拼合结果。先得到 $\delta$ 完备性，再把假设的 $\delta$ 长失败合成一个模 $U$ 无界的序数函数，矛盾。证明只用已给的集合参数和先前列出的外部结果，不使用 AC、DC 或任意无选择超积的初等性。

## 2　短支撑失效的精确候选

称 $\xi$ 有短支撑，若存在 $A\subseteq\gamma$ 满足 $|A|<\eta$ 且 $\xi\in j(A)$。令 $\Gamma$ 为首次出现没有短支撑的目标索引时的底集长度。将 $\delta$ 以上的无限正则基数、可测基数分别从零起递增列为 $r_\alpha,m_\alpha$。只需正则基数列到 $j(\kappa)$，可测基数列到 $\kappa$ 以前，后者的存在由本轮证明。

[短支撑二分](SupportThreshold.md)给出
$$
M=\sup_{\alpha<\kappa}m_\alpha
=\sup_{\alpha<\kappa}r_\alpha,\qquad
\Gamma\in\{M,r_\kappa\}.
$$
$M$ 的共尾度为 $\kappa$，$r_\kappa$ 是 $M$ 以上首个正则基数。若 $\Gamma=M$，非主纤维上的最小非恒定投影基数模 $W$ 共尾于 $M$。若 $\Gamma=r_\kappa$，该基数必须可测，且取种子 $\sup j\,''r_\kappa$ 时几乎所有纤维因子是正规测度，集中于不同共尾度的情况至少有 $\kappa$ 种。没有断言其中一支已经排除。

此处的候选只涉及**恒等函数的短支撑**。凡是可编码进 $\mathcal P(\delta)$ 的序数底集，其所有目标索引已有短支撑。特别地，两支都不会重新产生第三十八轮的闭无界集表反例。

**取首个无短支撑索引后的加强。** [补充证明](FirstUnsupportedSeed.md)把正规性推广到了两种情形。在最小底集 $\Gamma$ 上令 $H$ 为所有短支撑的像的并，$s=\min(j(\Gamma)\setminus H)$。设 $C$ 是严格大于 $s$ 的首个正则基数。则 $C$ 可测，
$$
H\cap C=s,\qquad \operatorname{cf}(s)\ge\delta .
$$
在 $s$ 的分解中，几乎所有因子都集中于自己的最小非恒定投影基数，且在那里给出正规测度。对一般无短支撑索引没有作同样断言。

## 3　同一个索引在两个模型中的不同共尾度

[相对 HOD 定理](SeedHOD.md)给出更强的限制。由 $s$ 的分解在目标端得到 $C$ 上的一个正规测度 $N$。对每个用有限个像参数、$V_\eta$ 参数和小于 $s$ 的序数定义的 $B\subseteq C$，有 $B\in N\iff s\in B$。这句话不包括参数 $s$ 本身。

把这样的固定参数连同 $C,N$ 作为谓词形成相对 HOD，记作 $L_*$。则
$$
\delta\le\operatorname{cf}^{V}(s)<s,\qquad
L_*\models\text{“}s\text{ 是强不可达基数”},\qquad
V_s^{L_*}\prec V_C^{L_*}.
$$
这把恢复一条外部短共尾列变成可以单独检验的目标。尚未在所允许的模型中恢复这样的列。

## 4　复核与下一步

[Lean 文件](../05_Lean形式化/SeedDisintegration.lean) · [日志](../05_Lean形式化/SeedDisintegration.log) 检查 12 条抽象命题。[有限检验](../work/43_seed_check.cjs)在四点底集上检查全部 65,536 种成员判断、1,536 次求和、393,216 次整表分解和 144 次不同因子的对角分离。三轮合计新增 23 条命题，日志均无公理依赖。46 个 Lean 文件严格编译及 9 份有限检验通过。实际集合论定理仍为纸面证明，尚无独立复核。[要点核查](../04_审计/Rounds41-43.md)列出最易造成量词错误的步骤。

后续应检验奇异分支的可变可测基数列，以及正则分支中集中于不同共尾度的正规测度。仍要区分单个序数种子的压缩与整个嵌入族的集合级覆盖。当前没有得到 $\mathsf{ZF}(j)$ 不一致性证明。
