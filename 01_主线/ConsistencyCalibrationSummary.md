# Reinhardt 研究的相对一致性校准

2026-12-29　｜　第 47 轮后　｜　[任务书](../04_审计/ConsistencyCalibrationTask.md) · [理论](../04_审计/ConsistencyCalibrationTheory.md) · [审计](../04_审计/ConsistencyCalibrationReport.md)

**结论。** 局部结构可以同时实现。若把 Schlutzenberg 构造的特定内模型的集合和成员关系保持不变，则无法补上一张满足项目全部公理的全域嵌入图。两种选择障碍在同一个独立的 AD 对照中都有实际失败实例。完整 Reinhardt 理论的一致性与不一致性仍未解决。

## 一　哪些模型已经得到

以 $S_2$ 表示 ZF 加“存在某个 $V_{\alpha+2}$ 的非平凡纯初等集合自嵌入”，以 $S_{\rm ev}$ 表示按 Schlutzenberg 编码的 ZF 加偶高度 $I_{0,\lambda}$。目标 $T_{\rm set}^j$ 在集合语言中加入一元总函数，要求纯公式初等、非平凡性、临界点以及含 $j$ 的全部分离和替代。没有加入选择。

| 结果 | 可核查的范围 |
|---|---|
| [秩段证明](CalibrationRankFragments.md) | $\operatorname{Con}(S_{\rm ev})\iff\operatorname{Con}(S_2)$（见审计 §1）。从 $S_2$ 分别得到所有 $T_n^{\rm loc}$ 的同一环境模型及所有 $T_n$ 的同一全域片段模型 |
| [局部结构](CalibrationLocalStructures.md) | 同一投影的非主高完备纤维、短支撑失败、正规推前与不可恢复同时成立。换一个种子可恢复。低层相对 HOD 的参数判据也成立 |
| [扩充障碍](CalibrationExpansionBarrier.md) | $\operatorname{Con}(S_2)\iff\operatorname{Con}(S_2+\mathsf{SVC})$。一旦保留 SVC，连 $G_\infty+\operatorname{Rep}_{\rm iter}$ 都无法满足 |
| [截面校准](CalibrationSections.md) | 以 $\mathsf{ZF}+\mathsf{AD}$ 为单独来源，得到共同共尾度测度族、共尾列无截面、良序商有界部分可选而共尾部分不可选 |

以 $\operatorname{Con}$ 为前提时只承诺一阶语法一致性。实际传递来源下，文献构造给传递内模型，进一步截取给内部传递集合模型。没有从一致性假设推出外部传递集合模型。

## 二　最先失效的公理

令 $\sigma=\sup_{n<\omega}k^n(\kappa)$。$V_\sigma$ 能满足纯 ZF、纯初等性、全部含嵌入分离、每个集合上的嵌入限制图成集，以及指定的替代。具体有限片段 $H_0=T_7$ 含全部七项项目后果。第一步 $H_0\subseteq H_1$ 只加一条替代，把每个 $n$ 送到从任意参数出发的前 $n+1$ 项轨道图。取临界点作参数时，整列在 $\sigma$ 中共尾，故此解释失败。没有证明 $H_1$ 本身无模型。

这条替代的图公式可只用有界量词。在 $G_\infty$ 上，它等价于存在任意高的不动序数。即使 $V_\sigma$ 对每个低秩数据都能形成所需集合，也不自动有这些不动点。完整目标由另列的 $H_n$ 穷尽，目前不能对它应用紧致性来完成证明。

## 三　为什么这里不能直接延拓

若有固定集合 $X$，使所有集合都是某个 $\zeta\times X$ 的部分满射像，称此性质为 SVC。在这样的宇宙中，每个无限基数的可测后继都严格低于 $\mathcal P(X)$ 的 Hartogs 数。证明先取每个良序类型的最小有效序数码，保留全部可能的 $X$ 参数，再用完备性找到一个共同非空参数集，只取一次点。

反过来，在 $G_\infty$ 加有限轨道替代下，取值迭代给出 rank Berkeley 基数。引用 Goldberg 定理 3.13 得到无界多个可测后继。两者冲突。文献中的 $L(V_{\lambda+1})$ 和 $L(V_{\lambda+1},h)$ 都有这样的固定基底。因此保留这两个内模型的集合部分、只改变类域的路径已经排除。其他模型构造仍然开放。

## 四　两个截面是否真的可能缺失

从 $\mathsf{ZF}+\mathsf{AD}$ 出发，在其内模型 $L(\mathbb R)$ 中，$\omega_1,\omega_2$ 都有集中于共尾度 $\omega$ 的正规完备测度，任一相应大集上都不能统一选取共尾列。取 $\omega_1$ 上的闭无界测度 $\mu$，则 $Q={}^{\omega_1}\omega_1/\mu$ 的序型为 $\omega_2$。它的任一子族有代表截面，当且仅当该子族有界。这里用 Chan 记载的 Martin、Kunen 等定理及 $\omega_2$ 上的完备测度。

这证明两个障碍能共存。该例的乘积因子小于商共尾度，第 47 轮代表对角则要求大集上的因子大于相应长度。因此未构造原项目 $\Gamma=M$ 的全套模型，也没有判定 $\chi_\kappa<R$ 或 $\beta=\kappa$。

## 五　交接与停止

本阶段到此停止，未开启第 48 轮不一致性研究。若继续相对一致性研究，优先寻找能离开 SVC 的目标集合宇宙，核查其有限轨道替代、所有限制图及一般输出秩界。另一入口是逐级实现真正的 $H_n$，首个开放任务是给 $H_1$ 一个不同的解释。只有出现独立于选择的矛盾机制时才重新评估反证路线。

本批为单 AI 纸面研究与自审，尚无另一会话独立复核或完整 Lean 形式化。[验证日志](../04_审计/ConsistencyCalibrationValidation.log)记录文档及引文检查范围。
