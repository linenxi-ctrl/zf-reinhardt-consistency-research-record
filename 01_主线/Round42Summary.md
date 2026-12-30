# 第四十二轮总结　任意序数长表的全局像滤子问题得到肯定答案

2026-12-28　[项目状态](../STATUS.md) · [上一轮](Round41Summary.md) · [下一轮](Round43Summary.md)

## 1　回答第三十八轮的问题

在[指定层](SmallProjection.md)的 $\mathsf{ZF}(j)$ 语境下，$\delta=\eta^+$，对任意序数长的 $\delta$ 上闭无界集表 $\vec C$ 及任意 $\xi<j(\operatorname{dom}\vec C)$，存在 $\delta$ 上的闭无界集 $E$ 使
$$
j(E)\subseteq j(\vec C)(\xi).
$$
不要求 $\xi$ 是像序数，也没有表长上限。少于 $\delta$ 项这样的目标可以共用一个源见证。恰好 $\delta$ 项时[原反例](LongIntersections.md)继续适用。

更一般地，固定 $\gamma,\xi$ 后有**同一张** $\pi:\gamma\to\mu$，$\mu=\eta_n<\eta$，使每个 $X:\gamma\to\mathcal P(\delta)$ 都有 $T:\mu\to\mathcal P(\delta)$ 满足 $X=_U T\circ\pi$，其中 $U=\{A\subseteq\gamma:\xi\in j(A)\}$。给定表在某个 $U$ 成员上只剩至多 $\mu$ 种整行，无需预先缩小。函数表在同一 $U$ 成员上逐坐标有界，在目标端有一个严格逐点上界 $j(b)$。

## 2　选择障碍在哪里消失

1. [比较秩与拼合](QuotientReflection.md)取 $W=\pi_*U$。用一个低序数编码 $\mu$ 和 $W$ 的比较秩，得到一个反射嵌入 $e$。若 $e$ 在 $e(W)$ 几乎处处移动行号，就有 $W\lhd_\mu e(W)$，违背秩相等。因此 $e(W)=W$，行号在 $W$ 几乎处处固定。
2. 在纯集合语言中反射“存在没有全局代表的相容等价类列”。对源端反例 $\bar x$，只在 $\sup e\,''\bar\delta$ 取 $e(\bar x)$ 的一张代表表。沿 $e$ 的点像拉回即得源段中的整张表。每次检验一个初段时才取该段的代表，就能反驳源端无解。
3. [整表投影](GlobalProjection.md)对每个初段把所有有效代表收成一个等价类，然后应用上述定理。由最小分歧函数模 $U$ 有界，从每段相等得到整行相等。未对 $\delta$ 项 $U$ 成员取交。

由此还得到外部 $U$ 与任一 $\delta$ 完备超滤子在 $\delta$ 上的笛卡尔积为超滤子，以及局部序数表示提升为全局序数表示。一般超滤子乘积问题未由此解决。对于不保证序数输入的表示，[第四十一轮](LocalImageFilter.md)的局部条件仍有单独意义。

## 3　依赖与验证边界

这份推导依赖[上游引理 2 的良基秩](../../large-cardinal-research/berkeley/No-Berkeley.md)、[第三十五轮小投影](SmallProjection.md)及[第三十七轮指定层补证](SuccessorMeasure.md)等纸面结果。反射定理重写了上游引理 3 的两个不同高度版本。只对纯集合公式用初等性，不在外部作选代表序列的步骤。

[Lean](../05_Lean形式化/QuotientReflection.lean) · [日志](../05_Lean形式化/QuotientReflection.log) 检查 6 条抽象命题。[有限检验](../work/42_quotient_check.cjs)核对 7,077,888 个固定行拉回实例及 65,536 次分歧界检验。删掉行号固定条件时出现 5,963,776 次失败。机器检查未覆盖实际秩段反射和比较秩的良基性。

[下一轮](SeedDisintegration.md)把初段换成任意集合中的小子集，给出超滤子分解。当前没有由整表定理得到嵌入族的低支撑覆盖或 Reinhardt 不一致性证明。
