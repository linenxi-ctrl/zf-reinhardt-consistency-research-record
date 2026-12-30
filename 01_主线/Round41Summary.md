# 第四十一轮总结　局部存在性在闭无界多个端点成立

2026-12-28　[项目状态](../STATUS.md) · [上一轮](Round40Summary.md) · [下一轮](Round42Summary.md)

## 1　排除外部局部失败

在[指定层](SmallProjection.md)上，令 $U=U_\xi$，$R\subseteq\gamma\times\delta$。只要 $\{z:R^z\in U\}$ 无界，就有一个闭无界集 $L\subseteq\delta$，使每个 $\alpha\in L$ 都有 $A\in U$ 和在 $\alpha$ 中无界的 $H$ 满足 $A\times H\subseteq R$。因此原表的外部正规测度几乎处处都看见局部矩形。第三十八轮所设外部几乎处处局部失败的一支被排除。

[局部反射证明](ClubLocalReflection.md)先在高共尾度处以小投影行表的列模式着色，取共尾同色纤维。再用 $\eta$ 的 almost supercompact 性，把一个假设平稳的固定共尾度坏点集反射到高共尾度端点。反射只固定一个序数编码，未要求反射嵌入的临界点超过共尾度。最后用[非平稳理想的小并封闭性](LimitReflection.md)合并各层。

## 2　另外两个结论

* [局部像滤子](LocalImageFilter.md)允许初段由任意低秩输入表示。逐端点存在源闭无界见证的条件对 $<\delta$ 项的交封闭，也允许实际非空遗漏模式少于 $\delta$ 种的集合指标族，但不对 $\delta$ 项的对角交封闭。
* [候选下一点判据](LocalChoices.md)只要求给出非空候选族序列。若在无界多个下界处，可能的下一点集合几乎处处序型小于端点，就可拼出全局源闭无界集。这不要求候选族同时编号。

## 3　勘误与核查

[第三十九轮](SelectorWidth.md)的序数规则库可以逐端点取最小有效下标，长度界仅用于集中到固定下标。[第四十轮](FamilyWidth.md)的全族部分满射条件不能从规则数推出，一条规则就可能产生 $\delta$ 个不同第一边。已撤回旧蕴含，也补明内部非空截面与统一收集的要求。

[Lean](../05_Lean形式化/ClubLocalReflection.lean) · [日志](../05_Lean形式化/ClubLocalReflection.log) 检查 5 条抽象命题。[有限检验](../work/41_reflection_check.cjs)核对 135 个规范第一边、15 个单规则反例、223,665 个遗漏模式及 78,838 个下一点界。没有用有限计算模拟平稳反射或非主测度。

本轮没有从逐端点存在直接选出一列见证。[下一轮](GlobalProjection.md)对序数表改用等价类拼合，另行解决全局问题。
