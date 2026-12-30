# 项目文件导航

<!-- 研究进度开始 -->
> **第69轮进度**　[持续记录](work/50_持续研究记录.md) · [第65轮迭代闭点链](01_主线/Round65NestedClosures.md) · [第66轮投影塔](01_主线/Round66ProjectionTower.md) · [第67轮共尾度层族](01_主线/Round67CofinalityLayers.md) · [第68轮固定性](01_主线/Round68HighCriticalMeasureFixing.md) · [第69轮高阶读回](01_主线/Round69IteratedRootReadback.md)
>
> 端点下的 \(D_n\) 真初段链、低有效行投影塔、高临界测度固定性和共同代表的奇次高阶读回均已保存。当前关键缺口是跨高阶测度的 \(R_U\) 单射性，以及把高阶读回转成原始分量表中的实际位置。命题 P、内部情形和两个端点子情形仍开放。
<!-- 研究进度结束 -->


项目目录：[D:/SHU/ReinhardtStudy](D:/SHU/ReinhardtStudy)

2026-12-29 已完成第 48 轮主要审计。`β=κ` 已排除，`β>κ` 仍开放，完整理论尚未判定。

- [第四十八轮总结](01_主线/Round48Summary.md) · [审计](04_审计/Round48Audit.md) · [唯一提升](01_主线/CanonicalLift48.md) · [公共闭集审计](01_主线/ClubDichotomy48.md) · [Lean README](05_Lean形式化/Seed48/README.md)

- [校准总结](01_主线/ConsistencyCalibrationSummary.md) · [理论与片段](04_审计/ConsistencyCalibrationTheory.md) · [文献与证明审计](04_审计/ConsistencyCalibrationReport.md)
- [秩段证明](01_主线/CalibrationRankFragments.md) · [非主纤维](01_主线/CalibrationLocalStructures.md) · [截面实例](01_主线/CalibrationSections.md) · [内模型扩充障碍](01_主线/CalibrationExpansionBarrier.md)
- [阶段任务书](04_审计/ConsistencyCalibrationTask.md) · [文档检查](work/round47calibration/calibration_check.cjs) · [检查记录](04_审计/ConsistencyCalibrationValidation.log)

此前进展　第 44、45 轮纸面证明均已独立复核。第 47 轮确认无选择路线耗尽，核心二分仍未判定。

- [第四十七轮总结](01_主线/Round47Summary.md) · [审计](04_审计/Round47Audit.md) · [验证日志](04_审计/Round47Validation.log)

- [第四十六轮总结](01_主线/Round46Summary.md) · [临界点商序](01_主线/CriticalQuotient.md) · [审计](04_审计/Round46Audit.md)
- [第四十五轮总结](01_主线/Round45Summary.md) · [商序型](01_主线/SingularSeedRank.md) · [外部基数](01_主线/SeedCardinality.md) · [同一缺口上的无界变化](01_主线/SingularSeedVariation.md) · [审计](04_审计/Round45Audit.md)
- [第四十四轮总结](01_主线/Round44Summary.md) · [正则分支排除证明](01_主线/ShortSupportLift.md) · [推前与四项等价](01_主线/RegularSeedRecovery.md) · [审计](04_审计/Round44Audit.md)
- [第四十三轮结论与检查范围](01_主线/Round43Summary.md) · [种子超滤子分解](01_主线/SeedDisintegration.md) · [短支撑二分](01_主线/SupportThreshold.md) · [核查](04_审计/Rounds41-43.md)
- [全局投影](01_主线/GlobalProjection.md) · [比较秩与反射](01_主线/QuotientReflection.md) · [任意底集拼合](01_主线/SmallDomainReflection.md)
- [第四十轮勘误](01_主线/Round40Summary.md) · [族宽度](01_主线/FamilyWidth.md) · [第二边宽度](01_主线/SelectorWidth.md) · [局部矩形](01_主线/LocalRectangles.md)
- [第三十八轮总结](01_主线/Round38Summary.md) · [矩形判据](01_主线/ClubRectangles.md) · [超滤子交换](01_主线/CommutingMeasures.md)
- [第三十七轮总结](01_主线/Round37Summary.md) · [精确长度与反例](01_主线/LongIntersections.md) · [共同区间](01_主线/StationaryEscape.md)

- [HANDOFF.md](HANDOFF.md) —— 接手文档：研究目标、当前可信状态、下一步建议
- [STATUS.md](STATUS.md) —— 一页现状：进行到哪、有没有进展、离目标多远、可行性
- [README.md](README.md) —— 各轮进展总记录（时间倒序）＋第一轮证据范围与复现命令
- [高度固定审计](04_审计/FixedHeightAudit.md) —— 第十三轮历史审计，已被第十四轮勘误撤回
- [Reinhardt 桥接审计](04_审计/ReinhardtBridge.md) —— Reinhardt 嵌入到项目所需局部自嵌入的桥接审计

## 二、目录结构

```
ReinhardtStudy/
├─ README.md / HANDOFF.md / STATUS.md / PROJECT_MAP.md
├─ 01_主线/                  两图递归、全局策略与根族检验（含多轮归档）
├─ 02_覆盖与正规理想分支/    第八至十二轮的覆盖、理想、原子与分离判据（15 篇）
├─ 03_辅助/                  早期辅助引理与第七轮过渡文档（8 篇）
├─ 04_审计/                  历史审计、关键证明复核与逐轮验证日志
├─ 05_Lean形式化/            抽象逻辑检查文件 + 同名复查日志 + 上游 lean.log
├─ 06_文献/                  McCallum-v2.pdf
├─ work/                     各轮详细推导、审计与文献记录
└─ 方案一与方案三评估/        历史路线评估
```

## 三、按类别

### 01_主线　两图递归与覆盖问题（按轮次排序）

1. [TestChain.md](01_主线/TestChain.md)　第 2 轮：单个 Reinhardt 嵌入、有限测试与超滤子序列
2. [AdaptiveCover.md](01_主线/AdaptiveCover.md)　第 3 轮：两图递归、封闭高度与可移动性引理
3. [Fibre.md](01_主线/Fibre.md)　第 4 轮：固定投影后的后继秩计数（定理 D）
4. [SeedGap.md](01_主线/SeedGap.md)　第 4 轮：外图取值与可恢复性判据（判据 E）
5. [FixedRanks.md](01_主线/FixedRanks.md)　第 5 轮：有限参数强制固定的序数与临界点（定理 I、J、K）
6. [LimitOrder.md](01_主线/LimitOrder.md)　第 5 轮：函数商极限与必须移动的右秩（定理 L、M、N）
7. [RightMap.md](01_主线/RightMap.md)　第 6 轮：右投影秩函数与整列限制（定理 O、P）
8. [OrbitCover.md](01_主线/OrbitCover.md)　第 6 轮：统一覆盖与轨道预测（定理 Q–T）
9. [Round27Summary.md](01_主线/Round27Summary.md)　第二十七轮：轨道外壳与辅助项消去
10. [OrbitHull.md](01_主线/OrbitHull.md)、[LagCancellation.md](01_主线/LagCancellation.md)　第二十七轮核心文件
11. [Round28Summary.md](01_主线/Round28Summary.md)　第二十八轮：全局策略边界与根族试金石
12. [Reinhardt-strategy-audit.md](01_主线/Reinhardt-strategy-audit.md)　第二十八轮：覆盖前提核查
13. [Reinhardt-global-heights.md](01_主线/Reinhardt-global-heights.md)　第二十八轮：从右种子恢复源高度
14. [Reinhardt-critical-spectra.md](01_主线/Reinhardt-critical-spectra.md)　第二十八轮：固定同一临界点的极限障碍
15. [Reinhardt-real-tests.md](01_主线/Reinhardt-real-tests.md)　第二十八轮：真实右超滤子的固定性
16. [Reinhardt-rank-boundary.md](01_主线/Reinhardt-rank-boundary.md)　第二十八轮：真实右超滤子固定性的边界闭合
17. [Round29Summary.md](01_主线/Round29Summary.md)　第二十九轮：根族逃逸坐标的统一化
18. [Round30Summary.md](01_主线/Round30Summary.md)　第三十轮：迭代根族的移位边界
19. [Round31Summary.md](01_主线/Round31Summary.md)　第三十一轮：wellordered collection 的像成员边界
20. [Round32Summary.md](01_主线/Round32Summary.md)　第三十二轮最小无界高度固定
21. [Round33Summary.md](01_主线/Round33Summary.md)　第三十三轮的结论与更正
22. [WellorderedBounds.md](01_主线/WellorderedBounds.md)　有序上界、相对可定义性与覆盖界
23. [FullGraphCodes.md](01_主线/FullGraphCodes.md)　完整嵌入的编码界
24. [RootFibres.md](01_主线/RootFibres.md)　根族前缀的同时分歧与固定坐标判据
25. [FirstUnboundedClass.md](01_主线/FirstUnboundedClass.md)　共同商良序中的首次无界
26. [RootOrdinalCut.md](01_主线/RootOrdinalCut.md)　真初等初段与目标端跳跃
27. [Round34Summary.md](01_主线/Round34Summary.md)　第三十四轮结论和验证范围
28. [JumpTransport.md](01_主线/JumpTransport.md)　共同低处跳跃
29. [SeedRefinement.md](01_主线/SeedRefinement.md)　更换求值参数后的严格区间
30. [OrdinalHulls.md](01_主线/OrdinalHulls.md)　同一嵌入上的有限下降
31. [FiniteDepthBound.md](01_主线/FiniteDepthBound.md)　任意采样与有限次数的序型界
32. [LowHullRecovery.md](01_主线/LowHullRecovery.md)　全部读数的低层恢复
33. [ClubSampling.md](01_主线/ClubSampling.md)　固定测试集后的统一子列
34. [ImageClubFilter.md](01_主线/ImageClubFilter.md)　闭无界集的像、合并见证与函数上界
35. [CommonPatterns.md](01_主线/CommonPatterns.md)　整张表的共同记录与索引覆盖障碍
36. [Round35Summary.md](01_主线/Round35Summary.md)　第三十五轮结论和检查范围
37. [SmallProjection.md](01_主线/SmallProjection.md)　高索引在小值域函数上的统一投影
38. [EventualClosure.md](01_主线/EventualClosure.md)　从固定高度起的函数封闭和上界交换
39. [FixedGaps.md](01_主线/FixedGaps.md)　固定两个端点并恢复全部高度的交换
40. [ExactPatterns.md](01_主线/ExactPatterns.md)　任意表长共用原采样与指定下降阶段
41. [LocalClubCodes.md](01_主线/LocalClubCodes.md)　局部表示、取交与低序数列
42. [UnboundedPatterns.md](01_主线/UnboundedPatterns.md)　不连续枚举、正次数与额外参数层数
43. [BlockSpectrum.md](01_主线/BlockSpectrum.md)　精确区间分布、连续长度与多张表的共同输入
44. [AllRecords.md](01_主线/AllRecords.md)　所有实际记录的压缩、有界像段和完整转移
45. [Round36Summary.md](01_主线/Round36Summary.md)　第三十六轮结论和检查范围
46. [CofinalTables.md](01_主线/CofinalTables.md)　共尾多个初段上的表和全局表示
47. [TraceReflection.md](01_主线/TraceReflection.md)　可数交在各固定正则层上的必要条件
48. [Round37Summary.md](01_主线/Round37Summary.md)　第三十七轮结论和检查范围
49. [SuccessorMeasure.md](01_主线/SuccessorMeasure.md)　固定指定基数的秩段与超滤子输入核查
50. [ReflectedBounds.md](01_主线/ReflectedBounds.md)　固定奇异基数的高共尾度与可良序子集界
51. [SimultaneousTraces.md](01_主线/SimultaneousTraces.md)　低秩集合编号的共同像段
52. [LimitReflection.md](01_主线/LimitReflection.md)　平稳分割界、比较关系与极限点反射
53. [LongIntersections.md](01_主线/LongIntersections.md)　长交、精确界限、对角交与逐项像
54. [StationaryEscape.md](01_主线/StationaryEscape.md)　共同区间与支配所需的最小项数
55. [Round38Summary.md](01_主线/Round38Summary.md)　第三十八轮结论和复核范围
56. [ClubRectangles.md](01_主线/ClubRectangles.md)　全局像滤子的矩形判据与函数版本
57. [CommutingMeasures.md](01_主线/CommutingMeasures.md)　交换、内模型与乘积分离的条件推论
58. [InternalWidths.md](01_主线/InternalWidths.md)　最小行数、均匀投影和候选表合并
59. [PowerGaps.md](01_主线/PowerGaps.md)　幂集下界、原表初段检验与最短失败长度
60. [LocalRectangles.md](01_主线/LocalRectangles.md)　正规测度下的矩形拼合及外部两种情形
61. [SelectorWidth.md](01_主线/SelectorWidth.md)　第二边候选规则的集中与宽度障碍
62. [FamilyWidth.md](01_主线/FamilyWidth.md)　规范第一边族的部分满射判据与反例
63. [Round39Summary.md](01_主线/Round39Summary.md)　第二边规则与最小有效下标
64. [Round40Summary.md](01_主线/Round40Summary.md)　第一边族的条件与勘误
65. [Round41Summary.md](01_主线/Round41Summary.md)　闭无界多个端点的局部存在性
66. [ClubLocalReflection.md](01_主线/ClubLocalReflection.md)　高共尾度同色纤维与平稳反射
67. [LocalImageFilter.md](01_主线/LocalImageFilter.md)　低秩输入、交封闭与对角反例
68. [LocalChoices.md](01_主线/LocalChoices.md)　候选族下一点判据
69. [Round42Summary.md](01_主线/Round42Summary.md)　全局像滤子问题的肯定答案
70. [QuotientReflection.md](01_主线/QuotientReflection.md)　比较秩、固定行与等价类拼合
71. [GlobalProjection.md](01_主线/GlobalProjection.md)　任意序数长表的整行表示
72. [Round43Summary.md](01_主线/Round43Summary.md)　纤维分解与两个候选
73. [SmallDomainReflection.md](01_主线/SmallDomainReflection.md)　任意底集的相容测试
74. [SeedDisintegration.md](01_主线/SeedDisintegration.md)　种子超滤子的分解与唯一性
75. [SupportThreshold.md](01_主线/SupportThreshold.md)　短支撑的首个缺口
76. [FirstUnsupportedSeed.md](01_主线/FirstUnsupportedSeed.md)　最小索引、整段空隙和两种情形的正规测度
77. [SeedHOD.md](01_主线/SeedHOD.md)　相对 HOD 中的强不可达性与初等初段
78. [Round44Summary.md](01_主线/Round44Summary.md)　正则分支排除与停止决定
79. [RegularSeedRecovery.md](01_主线/RegularSeedRecovery.md)　规范推前、恢复的四个等价条件和位置检验
80. [ShortSupportLift.md](01_主线/ShortSupportLift.md)　合并短支撑再取像，推出 $\Gamma\le M$
81. [Round45Summary.md](01_主线/Round45Summary.md)　奇异分支的首个缺口与选择障碍
82. [SingularSeedRank.md](01_主线/SingularSeedRank.md)　函数商的首次严格下降、共尾度及代表检验
83. [SeedCardinality.md](01_主线/SeedCardinality.md)　外部基数、可测后继及整列参数
84. [SingularSeedVariation.md](01_主线/SingularSeedVariation.md)　固定超滤子后的求值变化和共同见证反例
85. [Round46Summary.md](01_主线/Round46Summary.md)　第 46 轮临界点商序与停止决定
86. [CriticalQuotient.md](01_主线/CriticalQuotient.md)　临界点正规测度表、选择障碍和代表检验

### 02_覆盖与正规理想分支（按轮次排序）

1. [LeastWidth.md](02_覆盖与正规理想分支/LeastWidth.md)　第 8 轮：最小覆盖宽度
2. [TraceLimits.md](02_覆盖与正规理想分支/TraceLimits.md)　第 8 轮：命中下标的共尾分析
3. [TraceIdeal.md](02_覆盖与正规理想分支/TraceIdeal.md)　第 8 轮：加强二分与 HOD 正规理想
4. [IdealSplit.md](02_覆盖与正规理想分支/IdealSplit.md)　第 9 轮：序列分割与极限点分割
5. [MovingCells.md](02_覆盖与正规理想分支/MovingCells.md)　第 9 轮：移动分量与第一次无界外移
6. [TraceAtoms.md](02_覆盖与正规理想分支/TraceAtoms.md)　第 9 轮：测度原子分解
7. [AtomOracle.md](02_覆盖与正规理想分支/AtomOracle.md)　第 10 轮：原子上的预测器（定理 AS、AU）
8. [AtomBranches.md](02_覆盖与正规理想分支/AtomBranches.md)　第 10 轮：同一极限的右秩分叉（定理 AW、AY）
9. [BoundedProfiles.md](02_覆盖与正规理想分支/BoundedProfiles.md)　第 10 轮：有界截段与延伸检验（定理 AZ）
10. [CofinalityMerge.md](02_覆盖与正规理想分支/CofinalityMerge.md)　第 11 轮：不预设共尾度的合并（定理 BA、BB）
11. [MatchedSuccessors.md](02_覆盖与正规理想分支/MatchedSuccessors.md)　第 11 轮：固定下一超滤子再匹配截段（定理 BC）
12. [ParentTrace.md](02_覆盖与正规理想分支/ParentTrace.md)　第 11 轮：父项参数下的统一检验（定理 BF、BG）
13. [FixedTests.md](02_覆盖与正规理想分支/FixedTests.md)　第 12 轮：把两个待比较超滤子本身作为参数（引理 BH、定理 BI）
14. [UniversalTrace.md](02_覆盖与正规理想分支/UniversalTrace.md)　第 12 轮：同一集合代数上的一致性（引理 BJ、定理 BK）
15. [SeparatorLimits.md](02_覆盖与正规理想分支/SeparatorLimits.md)　第 12 轮：分离集合的参数秩判据（定理 BN、BO、推论 BP）

### 03_辅助

- [SeedBlocks.md](03_辅助/SeedBlocks.md)　第 2 轮：从可数测试扩展到整段种子
- [Branching.md](03_辅助/Branching.md)　第 3 轮：真实超滤子序列的分支及不闭性（定理 B）
- [Projection.md](03_辅助/Projection.md)　第 3 轮：反向恢复与恢复代价（定理 C）
- [LocalWindow.md](03_辅助/LocalWindow.md)　第 4 轮：可恢复后继的局部上界（定理 F）
- [Marginal.md](03_辅助/Marginal.md)　第 4 轮：两个边缘投影固定整个超滤子（引理 G、定理 H）
- [RegularGaps.md](03_辅助/RegularGaps.md)　第 7 轮：右秩区间的正则基数坐标
- [TailCuts.md](03_辅助/TailCuts.md)　第 7 轮：沿整列的上端点
- [ClubCover.md](03_辅助/ClubCover.md)　第 7 轮：闭无界集预测器

### 04_审计

- [Round46Audit.md](04_审计/Round46Audit.md)　第 46 轮临界点商序和选择审计及[日志](04_审计/Round46Validation.log)
- [Round45Audit.md](04_审计/Round45Audit.md)　第 45 轮的参数与量词核查及[日志](04_审计/Round45Validation.log)
- [Round45IndependentReview.md](04_审计/Round45IndependentReview.md)　第 45 轮三篇证明的独立复核与第 46 轮补充推导
- [Round44IndependentReview.md](04_审计/Round44IndependentReview.md)　第 44 轮独立复核、短支撑传播与极限边界
- [Round44Audit.md](04_审计/Round44Audit.md)　第 44 轮的纯公式、无选择合并与[验证日志](04_审计/Round44Validation.log)
- [Post43ProofReview.md](04_审计/Post43ProofReview.md)　第 43 轮后关键证明复核与[旧验证日志](04_审计/Post43Validation.log)
- [Rounds41-43.md](04_审计/Rounds41-43.md)　第 41–43 轮的反射、分解及阈值
- [FixedHeightAudit.md](04_审计/FixedHeightAudit.md)　第 13 轮历史审计：高度固定性缺口（第 14 轮已撤回）
- [ReinhardtBridge.md](04_审计/ReinhardtBridge.md)　第 13 轮：Reinhardt 嵌入与项目局部自嵌入的关系

## 四、按轮次速查

| 轮次 | 主要文档 | 主题 |
|---|---|---|
| 1 | [README.md](README.md) 第一轮节、[Audit.lean](05_Lean形式化/Audit.lean) | 审计上游 Berkeley 证明；McCallum v2 连续性反例 |
| 2 | [TestChain.md](01_主线/TestChain.md)、[SeedBlocks.md](03_辅助/SeedBlocks.md) | 有限测试与首个失败位置 |
| 3 | [AdaptiveCover.md](01_主线/AdaptiveCover.md)、[Branching.md](03_辅助/Branching.md)、[Projection.md](03_辅助/Projection.md) | 两图递归与可移动性 |
| 4 | [Fibre.md](01_主线/Fibre.md)、[SeedGap.md](01_主线/SeedGap.md)、[LocalWindow.md](03_辅助/LocalWindow.md)、[Marginal.md](03_辅助/Marginal.md) | 后继秩计数与可恢复性 |
| 5 | [FixedRanks.md](01_主线/FixedRanks.md)、[LimitOrder.md](01_主线/LimitOrder.md) | 固定秩与函数商 |
| 6 | [RightMap.md](01_主线/RightMap.md)、[OrbitCover.md](01_主线/OrbitCover.md) | 右投影秩函数与轨道覆盖 |
| 7 | [RegularGaps.md](03_辅助/RegularGaps.md)、[TailCuts.md](03_辅助/TailCuts.md)、[ClubCover.md](03_辅助/ClubCover.md) | 闭无界集预测器 |
| 8 | [LeastWidth.md](02_覆盖与正规理想分支/LeastWidth.md)、[TraceLimits.md](02_覆盖与正规理想分支/TraceLimits.md)、[TraceIdeal.md](02_覆盖与正规理想分支/TraceIdeal.md) | 最小宽度与二分 |
| 9 | [IdealSplit.md](02_覆盖与正规理想分支/IdealSplit.md)、[MovingCells.md](02_覆盖与正规理想分支/MovingCells.md)、[TraceAtoms.md](02_覆盖与正规理想分支/TraceAtoms.md) | 理想分割与原子分解 |
| 10 | [AtomOracle.md](02_覆盖与正规理想分支/AtomOracle.md)、[AtomBranches.md](02_覆盖与正规理想分支/AtomBranches.md)、[BoundedProfiles.md](02_覆盖与正规理想分支/BoundedProfiles.md) | 测度原子分支 |
| 11 | [CofinalityMerge.md](02_覆盖与正规理想分支/CofinalityMerge.md)、[MatchedSuccessors.md](02_覆盖与正规理想分支/MatchedSuccessors.md)、[ParentTrace.md](02_覆盖与正规理想分支/ParentTrace.md) | 共尾度合并与父项检验 |
| 12 | [FixedTests.md](02_覆盖与正规理想分支/FixedTests.md)、[UniversalTrace.md](02_覆盖与正规理想分支/UniversalTrace.md)、[SeparatorLimits.md](02_覆盖与正规理想分支/SeparatorLimits.md) | 检验代数与分离判据 |
| 13 | [FixedHeightAudit.md](04_审计/FixedHeightAudit.md)、[ReinhardtBridge.md](04_审计/ReinhardtBridge.md) | 历史审计：高度固定性缺口（已撤回） |
| 14 | [work/01_Qi_audit.md](work/01_Qi_audit.md)、[work/12_BK_BC_BP_audit.md](work/12_BK_BC_BP_audit.md) | 固定性勘误与 BK/BC→BP 分离缺口审计 |
| 27 | [Round27Summary.md](01_主线/Round27Summary.md)、[OrbitHull.md](01_主线/OrbitHull.md)、[LagCancellation.md](01_主线/LagCancellation.md) | 轨道外壳、辅助项消去与无穷命中外壳链 |
| 28 | [Round28Summary.md](01_主线/Round28Summary.md) 与五份 `Reinhardt-*` 核查稿 | 全局策略边界、真实右超滤子分歧、根族 small-family 试金石 |
| 29 | [Round29Summary.md](01_主线/Round29Summary.md)、[work/30_successor_coded_escape.md](work/30_successor_coded_escape.md) | 根族逃逸坐标与有限闭包审计 |
| 30 | [Round30Summary.md](01_主线/Round30Summary.md)、[work/31_iterated_root_shift.md](work/31_iterated_root_shift.md) | 迭代根族的层间移位与打包边界 |
| 31 | [Round31Summary.md](01_主线/Round31Summary.md)、[work/32_wellordered_collection_bridge.md](work/32_wellordered_collection_bridge.md) | wellordered collection 与像成员桥接 |
| 32 | [Round32Summary.md](01_主线/Round32Summary.md)、[work/33_height_definability_check.md](work/33_height_definability_check.md) | 最小无界高度的纯定义固定性 |
| 33 | [Round33Summary.md](01_主线/Round33Summary.md)、[work/34_root_prefix_tree.md](work/34_root_prefix_tree.md) 与五份主线推导 | 有序覆盖界、根族分歧与共同商良序 |
| 34 | [Round34Summary.md](01_主线/Round34Summary.md)、[前缀树](work/35_refinement_tree.md)、[有限检验](work/35_finite_check.cjs) 与八份主线推导 | 有限下降、共同测试与索引覆盖 |
| 35 | [Round35Summary.md](01_主线/Round35Summary.md)、[有限检验](work/36_pattern_check.cjs) 与八份主线推导 | 任意表长的全记录定理、局部表示与区间分布 |
| 36 | [Round36Summary.md](01_主线/Round36Summary.md)、[有限检验](work/37_trace_check.cjs) 与两份主线推导 | 共尾拼表、可数交的低层检验与均匀投影 |
| 37 | [Round37Summary.md](01_主线/Round37Summary.md)、[有限检验](work/38_joint_check.cjs) 与六份主线推导 | 共同记录的精确长度、边界反例、非支配与指定后继补证 |
| 38 | [Round38Summary.md](01_主线/Round38Summary.md)、[有限检验](work/39_rectangle_check.cjs) 与五份主线推导 | 全局像滤子、超滤子交换、行数下界和局部矩形 |
| 39 | [Round39Summary.md](01_主线/Round39Summary.md)、[有限检验](work/40_selector_check.cjs) 与 [SelectorWidth.md](01_主线/SelectorWidth.md) | 规范第一边、规则集中和最小下标 |
| 40 | [Round40Summary.md](01_主线/Round40Summary.md) 与 [FamilyWidth.md](01_主线/FamilyWidth.md) | 规范第一边族的部分满射条件 |
| 41 | [Round41Summary.md](01_主线/Round41Summary.md) 与 [有限检验](work/41_reflection_check.cjs) | 平稳反射、局部像条件与选择判据 |
| 42 | [Round42Summary.md](01_主线/Round42Summary.md) 与 [有限检验](work/42_quotient_check.cjs) | 等价类拼合和全局像滤子 |
| 43 | [Round43Summary.md](01_主线/Round43Summary.md) 与 [有限检验](work/43_seed_check.cjs) | 纤维超滤子分解、短支撑二分 |
| 44 | [Round44Summary.md](01_主线/Round44Summary.md) 与 [有限检验](work/44_support_check.cjs) | 规范推前与正则分支排除 |
| 45 | [Round45Summary.md](01_主线/Round45Summary.md) 与 [有限检验](work/45_singular_check.cjs) | 奇异缺口、可测后继与实际候选 |
| 46 | [Round46Summary.md](01_主线/Round46Summary.md) 与 [有限检验](work/46_critical_check.cjs) | 临界点商序、正规测度必要条件与选择障碍 |
| 47 | [Round47Summary.md](01_主线/Round47Summary.md) 与 [有限检验](work/47_boundary_check.cjs) | 无选择机制核查、条件性矛盾审计与停止决定 |

## 五、Lean 形式化文件（全部在 [05_Lean形式化](05_Lean形式化)）

| Lean 文件 | 复查日志 | 对应轮次 |
|---|---|---|
| [Audit.lean](05_Lean形式化/Audit.lean) | [audit.log](05_Lean形式化/audit.log) | 1 |
| [TestChain.lean](05_Lean形式化/TestChain.lean) | [test-chain.log](05_Lean形式化/test-chain.log) | 2 |
| [AdaptiveCover.lean](05_Lean形式化/AdaptiveCover.lean) | [adaptive-cover.log](05_Lean形式化/adaptive-cover.log) | 3 |
| [Fibre.lean](05_Lean形式化/Fibre.lean) | [fibre.log](05_Lean形式化/fibre.log) | 4 |
| [FixedRanks.lean](05_Lean形式化/FixedRanks.lean) | [fixed-ranks.log](05_Lean形式化/fixed-ranks.log) | 5 |
| [RightMap.lean](05_Lean形式化/RightMap.lean) | [right-map.log](05_Lean形式化/right-map.log) | 6 |
| [RegularGaps.lean](05_Lean形式化/RegularGaps.lean) | [regular-gaps.log](05_Lean形式化/regular-gaps.log) | 7 |
| [LeastWidth.lean](05_Lean形式化/LeastWidth.lean) | [least-width.log](05_Lean形式化/least-width.log) | 8 |
| [TraceSplit.lean](05_Lean形式化/TraceSplit.lean) | [trace-split.log](05_Lean形式化/trace-split.log) | 9 |
| [AtomOracle.lean](05_Lean形式化/AtomOracle.lean) | [atom-oracle.log](05_Lean形式化/atom-oracle.log) | 10 |
| [CofinalityMerge.lean](05_Lean形式化/CofinalityMerge.lean) | [cofinality-merge.log](05_Lean形式化/cofinality-merge.log) | 11 |
| [UniversalTrace.lean](05_Lean形式化/UniversalTrace.lean) | [universal-trace.log](05_Lean形式化/universal-trace.log) | 12 |
| [RootEscape.lean](05_Lean形式化/RootEscape.lean) | [root-escape.log](05_Lean形式化/root-escape.log) | 29（抽象逃逸坐标引理） |
| [WellorderedBounds.lean](05_Lean形式化/WellorderedBounds.lean) | [wellordered-bounds.log](05_Lean形式化/wellordered-bounds.log) | 33（11 条抽象引理） |
| [FiniteDepth.lean](05_Lean形式化/FiniteDepth.lean) | [finite-depth.log](05_Lean形式化/finite-depth.log) | 34（11 条记录与次序命题） |
| [ClubPatterns.lean](05_Lean形式化/ClubPatterns.lean) | [club-patterns.log](05_Lean形式化/club-patterns.log) | 34（9 条合并与覆盖命题） |
| [CeilingGaps.lean](05_Lean形式化/CeilingGaps.lean) | [ceiling-gaps.log](05_Lean形式化/ceiling-gaps.log) | 35（9 条上界与区间命题） |
| [StageWords.lean](05_Lean形式化/StageWords.lean) | [stage-words.log](05_Lean形式化/stage-words.log) | 35（8 条指定阶段命题） |
| [DiscontinuousRead.lean](05_Lean形式化/DiscontinuousRead.lean) | [discontinuous-read.log](05_Lean形式化/discontinuous-read.log) | 35（8 条不连续枚举命题） |
| [RecordTransfer.lean](05_Lean形式化/RecordTransfer.lean) | [record-transfer.log](05_Lean形式化/record-transfer.log) | 35（8 条完整记录转移命题） |
| [CofinalTables.lean](05_Lean形式化/CofinalTables.lean) | [cofinal-tables.log](05_Lean形式化/cofinal-tables.log) | 36（7 条相容与拼表命题） |
| [TraceReflection.lean](05_Lean形式化/TraceReflection.lean) | [trace-reflection.log](05_Lean形式化/trace-reflection.log) | 36（9 条拉回与投影命题） |
| [CommonTraces.lean](05_Lean形式化/CommonTraces.lean) | [common-traces.log](05_Lean形式化/common-traces.log) | 37（9 条限制与合并命题） |
| [LimitReflection.lean](05_Lean形式化/LimitReflection.lean) | [limit-reflection.log](05_Lean形式化/limit-reflection.log) | 37（8 条比较与极限点命题） |
| [LongIntersections.lean](05_Lean形式化/LongIntersections.lean) | [long-intersections.log](05_Lean形式化/long-intersections.log) | 37（10 条长交与边界命题） |
| [StationaryEscape.lean](05_Lean形式化/StationaryEscape.lean) | [stationary-escape.log](05_Lean形式化/stationary-escape.log) | 37（6 条共同区间与非支配命题） |
| [ClubRectangles.lean](05_Lean形式化/ClubRectangles.lean) | [club-rectangles.log](05_Lean形式化/club-rectangles.log) | 38（9 条矩形与交换命题） |
| [WidthBounds.lean](05_Lean形式化/WidthBounds.lean) | [width-bounds.log](05_Lean形式化/width-bounds.log) | 38（8 条行数与覆盖命题） |
| [LocalRectangles.lean](05_Lean形式化/LocalRectangles.lean) | [local-rectangles.log](05_Lean形式化/local-rectangles.log) | 38（8 条拼合与反射命题） |
| [SelectorWidth.lean](05_Lean形式化/SelectorWidth.lean) | [SelectorWidth.log](05_Lean形式化/SelectorWidth.log) | 39（有限候选集中与规范拼合） |
| [FamilyWidth.lean](05_Lean形式化/FamilyWidth.lean) | [FamilyWidth.log](05_Lean形式化/FamilyWidth.log) | 40（有限族交与无选择矩形） |
| [ClubLocalReflection.lean](05_Lean形式化/ClubLocalReflection.lean) | [ClubLocalReflection.log](05_Lean形式化/ClubLocalReflection.log) | 41（反射矛盾与下一点判据） |
| [QuotientReflection.lean](05_Lean形式化/QuotientReflection.lean) | [QuotientReflection.log](05_Lean形式化/QuotientReflection.log) | 42（固定行拉回与整表相等） |
| [SeedDisintegration.lean](05_Lean形式化/SeedDisintegration.lean) | [SeedDisintegration.log](05_Lean形式化/SeedDisintegration.log) | 43（测试、纤维求和与短支撑） |
| [ShortSupportLift.lean](05_Lean形式化/ShortSupportLift.lean) | [ShortSupportLift.log](05_Lean形式化/ShortSupportLift.log) | 44（命中表合并、覆盖传递、截断与恢复） |
| [SingularSeed.lean](05_Lean形式化/SingularSeed.lean) | [SingularSeed.log](05_Lean形式化/SingularSeed.log) | 45（秩比较、单射、上界、共同函数与量词） |
| [CriticalQuotient.lean](05_Lean形式化/CriticalQuotient.lean) | [CriticalQuotient.log](05_Lean形式化/CriticalQuotient.log) | 46（正规测度选择条件、代表对角与像集） |

另有上游仓库检查日志 [lean.log](05_Lean形式化/lean.log)（第一轮，39 个模块）。

## 六、审计结论与当前缺口

第 47 轮没有新增 Lean 定理，因为第 46 轮的 `CriticalQuotient.lean` 已覆盖本轮抽象接口。新增 [Round47Summary.md](01_主线/Round47Summary.md)、[Round47Audit.md](04_审计/Round47Audit.md)、[Round47Validation.log](04_审计/Round47Validation.log) 和 [有限检验](work/47_boundary_check.cjs)。


[第四十四轮审计](04_审计/Round44Audit.md)把 $\Gamma\le M$ 的新证明与[前三轮核查](04_审计/Rounds41-43.md)的既有下界分开。[独立复核](04_审计/Round44IndependentReview.md)已确认正则分支排除。[第 45 轮](04_审计/Round45Audit.md)对奇异缺口给出了序型与基数限制。[第 46 轮](04_审计/Round46Audit.md)和[第 47 轮](04_审计/Round47Audit.md)确认临界点商序仍未判定，且无选择路线缺少集合级表示。项目尚未排除奇异分支，也未获得嵌入族的集合级覆盖或 Reinhardt 不一致性证明。

[第四十一轮](01_主线/Round41Summary.md)在闭无界多个端点给出局部存在。第三十九轮的[规则判据](01_主线/SelectorWidth.md)和第四十轮的[部分满射条件](01_主线/FamilyWidth.md)分开使用。前者不保证全部规范第一边很少。[第三十八轮的反例分析](01_主线/Round38Summary.md)保留为条件推导，两种外部失败已由全局结论排除。

第三十七轮的[长交定理](01_主线/LongIntersections.md)排除了可数交遗漏，给出精确长度和对角交反例。[同时非支配](01_主线/StationaryEscape.md)可用于主线的嵌入族。较强的单项问题在第四十二轮解决。参见[第三十七轮总结](01_主线/Round37Summary.md)与[指定后继补证](01_主线/SuccessorMeasure.md)。

第三十六轮的[共尾拼表定理](01_主线/CofinalTables.md)提供合并条件。可数交若有遗漏，必须通过[低层检验](01_主线/TraceReflection.md)，验证范围与后续问题见[第三十六轮总结](01_主线/Round36Summary.md)。

第三十五轮的[全记录定理](01_主线/AllRecords.md)证明原采样和全部实际出现的记录可用于各个成员和所有有限交。另有[局部表示](01_主线/LocalClubCodes.md)及[第三十五轮总结](01_主线/Round35Summary.md)。

第三十四轮的[共同记录与索引覆盖](01_主线/CommonPatterns.md)保留了可数交问题最初的提法。更强的尾段包含结论和闭包见[像滤子定理](01_主线/ImageClubFilter.md)，全部结论见[第三十四轮总结](01_主线/Round34Summary.md)。

第三十三轮的主线缺口见[目标端公共函数的跳跃](01_主线/RootOrdinalCut.md)，完整路线见[第三十三轮总结](01_主线/Round33Summary.md)。

旧测度分支的未解决问题在 [work/12_BK_BC_BP_audit.md](work/12_BK_BC_BP_audit.md) 与 [work/ds_D_common_witness.md](work/ds_D_common_witness.md)。
第二十八轮的全局核查见 [01_主线/Round28Summary.md](01_主线/Round28Summary.md)。它把剩余问题压缩为低支撑集合族、下一层编码和 HOD amenability，尚未形成反证。
第二十九轮的根族审计见 [01_主线/Round29Summary.md](01_主线/Round29Summary.md)。它复核了后继层的单坐标无界，并把固定坐标闭包的首个集合级障碍定位到 `crit(j)` 长度。
第三十轮的迭代根族审计见 [01_主线/Round30Summary.md](01_主线/Round30Summary.md)。它确认应用迭代只产生层间移位和 almost extendible 结构，没有提供 small 族。
第三十一轮的弱选择审计见 [01_主线/Round31Summary.md](01_主线/Round31Summary.md)。它确认命中集不能直接提供像成员条件，并把短序列表示的失败位置写成了明确的 small-family 障碍。
第三十二轮的高度核查见 [01_主线/Round32Summary.md](01_主线/Round32Summary.md)。它确认第三轮的最小无界高度由 `δ` 纯定义，满足 `j(h)=h`，但不改变集合级打包缺口。

不能直接使用以下说法：

- “不同右秩自动存在可定义的求和表示”
- “因此正规理想分支已经推出矛盾”

当前状态、修复路线与可行性评估见 [STATUS.md](STATUS.md) 与 [HANDOFF.md](HANDOFF.md)。

## 七、复查命令

在 PowerShell 中可复查全部 Lean 文件和有限情形。

```powershell
Set-Location D:\SHU\ReinhardtStudy\05_Lean形式化
$lean = 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe'
Get-ChildItem -File -Filter '*.lean' | ForEach-Object {
    & $lean -DwarningAsError=true $_.Name
    if ($LASTEXITCODE -ne 0) { throw $_.Name }
}
node ..\work\35_finite_check.cjs
if ($LASTEXITCODE -ne 0) { throw '35_finite_check.cjs' }
node ..\work\36_pattern_check.cjs
if ($LASTEXITCODE -ne 0) { throw '36_pattern_check.cjs' }
node ..\work\37_trace_check.cjs
if ($LASTEXITCODE -ne 0) { throw '37_trace_check.cjs' }
node ..\work\38_joint_check.cjs
if ($LASTEXITCODE -ne 0) { throw '38_joint_check.cjs' }
node ..\work\39_rectangle_check.cjs
if ($LASTEXITCODE -ne 0) { throw '39_rectangle_check.cjs' }
node ..\work\40_selector_check.cjs
if ($LASTEXITCODE -ne 0) { throw '40_selector_check.cjs' }
node ..\work\41_reflection_check.cjs
if ($LASTEXITCODE -ne 0) { throw '41_reflection_check.cjs' }
node ..\work\42_quotient_check.cjs
if ($LASTEXITCODE -ne 0) { throw '42_quotient_check.cjs' }
node ..\work\43_seed_check.cjs
if ($LASTEXITCODE -ne 0) { throw '43_seed_check.cjs' }
node ..\work\44_support_check.cjs
if ($LASTEXITCODE -ne 0) { throw '44_support_check.cjs' }
node ..\work\45_singular_check.cjs
if ($LASTEXITCODE -ne 0) { throw '45_singular_check.cjs' }
node ..\work\46_critical_check.cjs
if ($LASTEXITCODE -ne 0) { throw '46_critical_check.cjs' }
```






## 第49轮新增导航

- [Round49Summary](01_主线/Round49Summary.md)：β>κ 分支的主线总结与最终判断。
- [Round49Audit](04_审计/Round49Audit.md)：逐篇证明审计、选择依赖和未决缺口。
- [InternalSourcePush49](01_主线/InternalSourcePush49.md)：低商长像推前路线的失败审计。
- [Seed49 README](05_Lean形式化/Seed49/README.md)：有限端点接口的 Lean 形式化说明。


- 重要校订：CompositeClosure49 第5节的 D0 有界性反证已撤回。点级固定不能推出枚举下标固定，详见 Round49Audit 第7–8节。







