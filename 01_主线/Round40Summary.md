# 第四十轮总结　规范第一边族的部分满射判据

2026-12-28　[项目状态](../STATUS.md) · [上一轮](Round39Summary.md) · [本轮定理](FamilyWidth.md)

## 1　本轮推进

第三十九轮讨论第二边的统一规则。本轮把所有局部合格第二边产生的规范第一边组成定义族 $\mathscr A_S$。

## 2　主要结论

若 $S\in N$ 且 $S$ 由非零极限序数组成，每个 $\alpha\in S$ 都有局部矩形，而 $\mathscr A_S$ 的任何子集都不能满射到 $\delta$，则由 [FamilyWidth.md](FamilyWidth.md) 和 [ClubRectangles.md](ClubRectangles.md) 得到全局矩形。

这一步不选择逐端点的 $H$。无界性只需对每个给定下界分别寻找一个端点和一个局部见证。全局失败因此迫使 $\mathscr A_S$ 的某个子集能够满射到 $\delta$。按 `WellorderedBounds.md` 的 $\Theta$ 记号，这表示 $\Theta(\mathscr A_S)>\delta$。

## 3　与第39轮的关系

**勘误。** 撤回小规则库推出全族没有到 $\delta$ 的部分满射的说法。一条规则就可以随端点产生 $\delta$ 个不同第一边，见[正文第 4 节反例](FamilyWidth.md)。两条充分判据需要分开使用。

## 4　下一接口

下一步应从 `SmallProjection.md` 和 `InternalWidths.md` 提取对 $\mathscr A_S$ 的编码界。需要证明的是这一定义族或其相关的满射域不能有 $\delta$ 长的序数标号，而不是从局部存在性中选择一条见证列。

一个足够条件是找到统一满射 $q:Q\to\mathscr A_S$，并证明 $Q$ 的任何子集都不能满射到 $\delta$。这样可以直接把编码问题交给小投影或内部行数估计。

## 5　参数审计

把外部见证关系作为相对 HOD 的谓词，不会自动把关系中的每个见证放进内模型。现有交换定理只保证超滤子的内模型限制，例如 $U_0=U\cap M$。单有谓词的可及性也不能使外部非空截面在模型中非空。内部选择需要内部非空截面和集合级收集。

若见证截面确实在某个这样的 $M$ 中统一可及，则内部选择和局部矩形拼合会立刻关闭局部成功分支。当前没有证明这项可及性。

## 6　后续与复核

[第四十一轮](ClubLocalReflection.md)解决了原表的外部局部存在性，[第四十二轮](GlobalProjection.md)又给出单个共同第一边，无需控制全部第一边的大小。当时 43 个 Lean 文件和 6 个回归检查通过。新增的 [FamilyWidth.lean](../05_Lean形式化/FamilyWidth.lean)只覆盖有限族交。
