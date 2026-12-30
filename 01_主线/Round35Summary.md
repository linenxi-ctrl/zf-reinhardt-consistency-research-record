# 第三十五轮总结　任意长度的测试表可以共用原采样

2026-12-28　[当前状态](../STATUS.md) · [上一轮](Round34Summary.md) · [接手文档](../HANDOFF.md)

**简报。** 在项目规定的闭无界测试范围内，清单再长也能沿用原来的观察时点。只要一份变化记录曾经出现过，就能在每项测试中完整重现，连变化时点也一致。各项可以使用不同对象。任意有限多项能共用同一个对象，可数无穷多项能否共用仍待查。总问题尚未解决。

> **第三十六轮更新。** 可数交的进一步检验见[共尾拼表](CofinalTables.md)、[固定正则层上的限制](TraceReflection.md)和[本轮概要](Round36Summary.md)。

## 1　精确的结论

在 $\mathsf{ZF}(j)$ 中取[第三十三轮第 5 节](WellorderedBounds.md)构造的层。$\eta=\sup_n\eta_n$ 是可数共尾度的固定极限基数，$\eta_n$ 为固定的 almost supercompact 基数，$\Theta(V_{\eta_n})<\eta_{n+1}$。$\delta=\eta^+$ 正则，$j(\delta)=\delta$，$\Theta(V_\eta)=\delta$。本轮只在这些假设下推导。

对 $\beta<\eta$，$H_\beta$ 由所有 $j(f)(j\,''\beta)$ 组成，其中 $f:\mathcal P(\beta)\to\delta$。$S_\beta(x)$ 是 $H_\beta$ 中大于等于 $x$ 的最小元素。对任意严格递增共尾的 $\vec\beta:\omega\to\eta$，记 $P(x)$ 为 $S_{\beta_i}(x)$ 相比前一步严格下降的所有阶段 $i>0$，$N(x)=|P(x)|$。

取任意可良序的 $\delta$ 上闭无界集族 $\mathcal C$。对任意 $C'\in j(\mathcal C)$ 和任意下界 $l<\delta$，都能**先选定** $l<L<\delta$，使对每条 $\vec\beta$ 和每个 $n<\omega$，都存在

$$
x\in C'\cap(l,L),\qquad \operatorname{cf}(x)=\omega,\qquad N(x)=n.
$$

这包括新索引处的成员和任意有限个成员的交。$L$ 可以依赖 $C',l$。还有更强的结论。在同一窗口内，对每个 $x<\delta$ 都能找到一个共尾度为 $\omega$ 的 $y\in C'\cap(l,L)$，满足

$$
\forall\beta<\gamma<\eta\qquad
S_\gamma(y)<S_\beta(y)\ \Longleftrightarrow\ S_\gamma(x)<S_\beta(x).
$$

**先选 $y$，再任选采样。** 这就解决了上轮关于同一份具体记录的疑问。固定采样后，存在一个与测试无关的无限阶段集 $R$，其任意有限子集都能在每项闭无界测试中实现，不用删去初段。

## 2　证明如何绕过原来的长度界

1. [小投影](SmallProjection.md)把任意高的新索引在一类函数上的求值降到同一个 $u<\eta$。每个函数可另取代表。首先排除 $\delta$ 到 $V_{\eta+1}$ 的单射，再使用两次小命中集处理 $\eta$ 的奇异性。
2. [上界交换](EventualClosure.md)由此证明，$C'$ 的连续递增枚举 $h$ 和向下逆运算都保持充分高的 $H_\beta$，故 $S_\beta(h(x))=h(S_\beta(x))$ 在这些高度成立。
3. [固定端点](FixedGaps.md)用被移动的正则基数构造区间 $[\rho,j(\rho)]$。在较低高度，整个区间的读数都等于右端点。两个端点都被 $h$ 固定，故区间内的交换公式对早期高度也成立。
4. [指定精确记录](ExactPatterns.md)先构造恰好下降一次的系数，再用序数乘法和加法组合出指定的有限记录。将构造送进上一步的区间和 $C'$，严格下降的阶段全部保留。零次另取一个共尾度为 $\omega$ 的共同固定点。
5. [全记录定理](AllRecords.md)把一个对象在所有高度的有限多个读数一起压到 $\eta$ 以下。每个测试都在任意下界以上包含一段长为 $\eta+1$ 的连续枚举的像，足以把全部低处记录原样放回。用小命中集合并各段，不要求可数选择。

不需要证明上一轮[索引覆盖式 (3)](CommonPatterns.md)普遍成立。也没有把原来的[像滤子定理](ImageClubFilter.md)延伸到所有表长。后者还要求包含某个闭无界集的像的尾段。

## 3　进一步结果和剩余问题

| 问题 | 本轮得到的范围 |
|---|---|
| 同时满足多个测试 | [局部表示与取交](LocalClubCodes.md)以 $L_b(C)$ 表示各初段能分别用同一高度以下的参数产生。长度 $<\eta$ 且有共同高度界的已给序列，其交仍有这种表示。 |
| 只假设无界 | [不连续枚举](UnboundedPatterns.md)保留每个正次数，零次有反例。允许有限个序数参数、像参数和一个额外参数时，定义一个无界集漏掉指定正次数所需的最小额外参数层为 $V_{\eta+1}$。 |
| 同一次数可连续出现多长 | [区间分布](BlockSpectrum.md)给出 $[\eta x+a,\eta(x+1))$（$a<\eta$）内的次数恰为所有 $n\ge N(x)$。每个正次数可连续出现任意小于 $\eta$ 的长度，但不能达到 $\eta$。按满足局部条件的无界集自身顺序计数也成立。 |

**下一项检验。** 给定一列 $C_i\in j(\mathcal C)$，其交能否在某个尾段的可数共尾度点上漏掉一份实际出现的记录，甚至漏掉一个正次数？若能，则各项最小局部表示高度必须在 $\eta$ 中共尾。按[局部表示第 5–6 节](LocalClubCodes.md)把各高索引换成一条低序数列后，任何合格的列都不能落在同一个 $H_b$ 中，原索引列也不能被上轮对角表的任何一行覆盖。

仅凭漏掉一份记录，不能推断漏掉某个次数。漏掉一个正次数也未给出次数有界的证明。后一种更强的失败才有[上轮第 2 节](CommonPatterns.md)的逐点支配结论。

## 4　输入、检查和边界

* 外部输入详见[小投影第 1–3 节](SmallProjection.md)。对指定的 $\eta$ 使用 Goldberg [定理 3.13 的证明](https://arxiv.org/pdf/2106.05916#page=16)及[推论 2.22](https://arxiv.org/pdf/2106.05916#page=11)。投影方法借鉴[引理 8.1(1)](https://arxiv.org/pdf/2201.11557#page=12)，这里对所选层单独证明，不预设 rank reflecting。低层正则基数由[定理 2.20](https://arxiv.org/pdf/2106.05916#page=11)和反射得到。
* 没有加入 AC、DC 或一般的后继正则性。只在已有良序上选最小值。对各个初段分别选代表，合并非空集合族时用命中集，避免假定存在选择函数。
* [CeilingGaps.lean](../05_Lean形式化/CeilingGaps.lean) 验证上界、向下逆、单次变化和区间交换等 9 条命题。[检查日志](../05_Lean形式化/ceiling-gaps.log)
* [StageWords.lean](../05_Lean形式化/StageWords.lean) 验证在系数次序和读数界已给时，下降恰发生于指定阶段等 8 条命题。[检查日志](../05_Lean形式化/stage-words.log)
* [DiscontinuousRead.lean](../05_Lean形式化/DiscontinuousRead.lean) 验证不连续枚举的两种求值及比较保持等 8 条命题。[检查日志](../05_Lean形式化/discontinuous-read.log)
* [RecordTransfer.lean](../05_Lean形式化/RecordTransfer.lean) 验证在给定覆盖和有界枚举的前提下，压缩、回送和同时保持任意采样等 8 条命题。[检查日志](../05_Lean形式化/record-transfer.log)
* 新增 33 条命题的 `#print axioms` 均显示无公理依赖。全部 32 个 Lean 文件通过 Lean 4.33.1 的 `-DwarningAsError=true` 检查。[本轮有限检验](../work/36_pattern_check.cjs)核对了 625 条嵌套集合列、1,656 个指定阶段的有限构造和 139,968 次枚举转移。另有 843,172 项保留全部读数的压缩检验，若只保留首尾则找到 61,246 个变化记录不同的例子。[上轮回归](../work/35_finite_check.cjs)也通过。
* 机器检查只覆盖抽象推理和有限例子。超滤子、初等嵌入、序数运算和整体集合论证明仍需独立复核。未证明一致性或不一致性，未做首创性判断。
