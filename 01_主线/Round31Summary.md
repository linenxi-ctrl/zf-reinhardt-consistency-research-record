# 第三十一轮总结：wellordered collection 的像成员边界

整理日期：2026-12-28

本轮核对 Goldberg 的 wellordered collection lemma 能否直接构造当前所需的 small 族。

## 结论

1. small 族只需要逐坐标有界和 `j|V_δ∈j(X)` 两个条件。后者不能由一个普通命中集推出。
2. 若 `θ<δ` 且 `θ<j(θ)`，存在 `s:θ→X` 使 `j(s)(θ)=j|V_δ`，则 `ran(s)` 自动逐坐标有界，并立即产生 small 族。因此任何这种短序列表示都被 no-small 障碍排除。
3. Goldberg 的定理只给命中集，没有给 `j|V_δ∈j(σ)`。对长度 `δ` 的序列，它也没有给出 Scott 秩小于 `δ` 的界。
4. 迭代根族的有界轨道仍然卡在首项移位，命中压缩不能自动修复这一点。

## 当前边界

命中集需要同时满足像成员和逐坐标有界两个条件。普通的低 Scott 秩没有直接给出逐坐标界。后续已分别核对[有界覆盖](WellorderedBounds.md)和[完整嵌入的编码](FullGraphCodes.md)，并排除任意序数长度的单纯枚举。

详细记录见 [work/32_wellordered_collection_bridge.md](../work/32_wellordered_collection_bridge.md)。

