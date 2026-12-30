# 第三十九轮总结　局部矩形的第二边宽度

2026-12-28　[项目状态](../STATUS.md) · [上一轮](Round38Summary.md) · [新定理](SelectorWidth.md)

## 1　本轮问题

第三十八轮把全局像滤子成员化为矩形问题，并留下一个选择障碍。正规测度 $N$ 的几乎所有端点可能各自有一个局部矩形，但没有一列同时给出的第二边。本轮不把逐个存在误写成选择函数，而是把这个障碍压缩成候选规则的宽度问题。

## 2　主要结论

### 2.1 第一边可以完全规范化

对 $H\subseteq\alpha$ 定义
\[
A(H)=\{a<\gamma:H\subseteq C_a\cap\alpha\}.
\]
若 $A\in U$、$A\times H\subseteq R$ 且 $H$ 在 $\alpha$ 中闭无界，则 $A(H)\in U$ 且 $A(H)\times H\subseteq R$。因此局部矩形的存在等价于只量化第二边 $H$ 的
\[
\operatorname{Good}_\alpha(H):\quad H\text{ 在 }\alpha\text{ 中闭无界且 }A(H)\in U.
\]
第一边不再需要另行选择。

### 2.2 小候选规则库必然集中

设 $N$ 为含尾段、与 $U$ 交换的正规 $\delta$ 完备超滤子，$S\in N$，并给出长度 $\theta<\delta$ 的规则库
\[
\langle H_i:i<\theta\rangle,
\qquad H_i(\alpha)\subseteq\alpha.
\]
若每个 $\alpha\in S$ 至少有一个 $i<\theta$ 使 $\operatorname{Good}_\alpha(H_i(\alpha))$，则由 $N$ 的 $\delta$-完备性和超滤子判定性，存在固定 $i_*$ 使这些端点的集合属于 $N$。使用规范化的第一边 $A(H_{i_*}(\alpha))$，再应用第三十八轮的交换与正规化拼合，得到全局矩形。

### 2.3 失败时的精确障碍

后续复核表明，任意序数长的已给规则库都可逐端点取最小有效下标。覆盖一个 $N$ 成员与在某个 $N$ 成员上有一条选择规则等价。只有要求原库内某个固定下标集中时才用第 2.2 节的长度界。[正文第 4 节](SelectorWidth.md)还允许额外的 $V_\eta$ 参数。

## 3　审计修补

本轮还把第三十七轮独立核查留下的黄牌写入正文。`SuccessorMeasure.md` 现在显式给出 $\mu=\eta$ 的应用、低秩 Hartogs 界的反射公式、$V_{\bar\nu}$ 极限性和种子保序映射的良定性，并改正集中性段落中的 $b<\bar\mu$ 笔误。`LongIntersections.md` 将“任一出现处”改为“首次出现处”，避免把逐色存在误读为选择函数。

这些修补仍以 Goldberg 的 rank Berkeley、almost supercompact 反射和原子定理为外部输入，没有把它们形式化成 Lean 的集合论模型。

## 4　机器复核

| 文件 | 内容 | 状态 |
|---|---|---|
| [SelectorWidth.lean](../05_Lean形式化/SelectorWidth.lean) · [日志](../05_Lean形式化/SelectorWidth.log) | 有限候选规则的集中、规范第一边和拼合 | Lean 4.33.1 通过；没有 `Classical.choice` 或 `sorryAx`，集中命题只显示 `propext` |
| [40_selector_check.cjs](../work/40_selector_check.cjs) | 有限主滤子回归 | 通过，覆盖 53,108 个候选覆盖、131,537 个规范化矩形和 16,640 个拼合实例 |

形式化文件对有限候选库给出无选择归纳版本。任意 $\theta<\delta$ 的完备性交换只在纸面定理中使用，有限脚本只检验集合运算，不模拟非主测度、无界性或初等嵌入。

## 5　后续

[第四十轮勘误](FamilyWidth.md)表明一条规则也可产生 $\delta$ 个不同的第一边。[第四十一轮](ClubLocalReflection.md)解决了原表的外部局部存在性，[第四十二轮](GlobalProjection.md)进一步得到全局见证。
