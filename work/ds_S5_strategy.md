# S5 战略盘点：两篇 2026-12 预印本之后的 HOD 押注、三条主线与精确障碍定理候选

日期：2026-12-28　执行：s5-strategy（子代理）　工作目录：`D:\SHU\ReinhardtStudy`

**写盘声明**：只新增本文件 `work/ds_S5_strategy.md`；未修改任何现有文件；未读 `D:\CodexData\`；未使用 `work/gpt_log/`；未运行 Lean。  
**skill 检查**：本会话可用 skill 目录无集合论/大基数/无选择基数匹配项（只有 Windows 沙箱、DSH、HOI4 等无关 skill），故未加载 skill。

**标注约定（全文强制）**

- 【项目】＝ 项目已有结论或工作文件里的陈述（含 01_主线、STATUS、HANDOFF、方案评估、历史 work 报告）。
- 【论文】＝ 两篇预印本原文（行号对 `work/papers_202612/*.txt`）。
- 【外部】＝ 本次 web 检索得到的公开资料（只作背景，不作任何前提）。
- 【本报告推断】＝ 我的战略判断，不是任何一方已证结论。

**一页结论（【本报告推断】）**

1. 两篇论文**不推翻 ZF(j) 的任何现有定理**，也不改变项目三条现行技术主线的数学内容。它们打击的是项目自 `work/05_literature.md` 以来一直接受的**期待链**：等 HOD 猜想被证明，再用 HOD 二分/排除定理收尾。现在，在 ZFC + 真类大基数语境下，**HOD 猜想被反驳**（Goldberg Thm 3.11），**Ultimate-L 猜想被反驳**（Poveda Cor 3.9）。
2. 受损的只有 **HOD amenability 墙**的"可跨过"期待；**（CW_α）/small family 试金石**与 **[η,η⁺) 编码层**不受影响。理由：两者都是 ZF(j) 内、不使用"HOD 与 V 贴近"的命题，论文的 ZFC 假设在 ZF(j) 中不可满足。
3. 应降级的是 §1 的 H1–H9、A1–A6、A8–A10（共 18 条）：它们把"HOD 猜想成立"、"j|HOD 可和/可定义"、"HOD 平稳性/测度可搬到 V"当作实质前件。
4. 可留下的最强"精确障碍定理"候选三条：**A. HOD-不可和障碍**（已有证明骨架，须审计 HOD-可数性一步）；**B. small 族不存在 + 逃逸坐标无界**（B1 现成，B2 待证）；**C. V_{h+1} 代码不可能覆盖 H**（把奇层缺口定理化，尚未有证明雏形）。
5. 下一步建议：**主线续攻 [η,η⁺) 编码层**（唯一"不受影响 + 有近期进展"的主线）；**并行低投入整理 A（必做）、试 B2**；**新派生问题只做 1 轮有预算的筛查**（"HOD 猜想失败 + Reinhardt ⇒ ?"）；**HOD 押注路线全部封存**。

---

## 0　核对过的论文原文要点

### 0.1 Goldberg / Berkeley Inner Model Theory Group，《A canonical model of set theory》

文件 `work/papers_202612/CanonicalModel.txt`（论文首页日期 December 27, 2026；web 版页面显示 December 26, 2026）。

【论文】摘要（L7–10）：

> "Building on breakthroughs of Blue–Larson–Sargsyan [1] and Poveda [14], we construct a model of the Axiom of Determinacy that is both canonical and universal in the sense of Woodin's Ultimate L program [25]. As an application, we refute the HOD conjecture from the assumption of ZFC plus a proper class of extendible cardinals."

【论文】工作假设（L52）："We work throughout in ZFC assuming a proper class of supercompact cardinals."

【论文】Canonicity（L53–55）："The inner model N satisfies the Axiom of Determinacy. The cardinal ω1 is supercompact in N. The theory of N is invariant under set forcing."

【论文】Universality（L56–58）："All large cardinals above the first extendible cardinal are absolute to N. Moreover, if λ is a singular limit of extendible cardinals then (λ+)N = λ+."

【论文】主结论（L64–65；3.2 节 L707–709 重复）：

> "Theorem 3.11. If there is a proper class of extendible cardinals, the HOD conjecture is false."

【论文】证明机制（L719–729 摘要）：N 由 Theorem 3.10（L705–706）含真类多个 extendible；用 Woodin 的类长度塌缩迭代在 N 上力迫得到 W ⊨ ZFC + 真类 extendible；该力迫弱齐次 ⇒ HOD^W ⊆ N；由 Proposition 3.12（L711–712：N 中每个正则不可数基数经 ω-club 滤子可测）与 Proposition 3.13（L714–715：若 λ 是可扩张基数的奇异极限则 (λ+)^N = λ+），N 满足"真类多个奇异 λ 的 λ+ 可测"；于是 N 中无 λ+→P(λ) 的单射，故 (λ+)^{HOD^W} < (λ+)^N；由 Woodin 的 HOD 二分定理（引文 [25, Theorem 3.39]）得 HOD 假设在 W 中失败；再在首个 extendible 之上的 supercompact 处切 W，得一个存在 extendible 而其 HOD 假设失败的 ZFC 集合模型。这反驳了 HOD 猜想。

【论文】两个必须记住的边界：

1. 构造 N（supercompact 真类）与证明 Thm 3.11（extendible 真类）都在 **ZFC** 内。项目语境是 **ZF(j)**（无 AC、无相应 ZF 版真类 extendible / supercompact，且项目明言这一点）。因此**不能**把 Thm 3.11 当 ZF(j) 的内部定理引用。
2. 该文**没有**证明 ZF(j) 一致，也**没有**证明 ZF(j) 不一致。

### 0.2 Poveda，《The failure of the Ultimate-L conjecture》

文件 `work/papers_202612/Poveda_2612.36019.txt`（arXiv:2612.36019v1 [math.LO]，21 Dec 2026，L34）。

【论文】摘要（L5–9）：

> "We prove Tower Sealing from a supercompact cardinal and a proper class of Woodin cardinals. This implies that under Woodin's V = Ultimate-L there are no supercompact cardinals. In particular, Woodin's Ultimate-L conjecture fails."

【论文】Main Theorem（L12–14）：

> "Suppose that there is a class of Woodin cardinals and a supercompact cardinal. Then Woodin's Tower Sealing principle holds. Consequently, the Ultimate-L conjecture is false."

【论文】技术核心 Theorem 2.1（L27–30）：设 δ 是 supercompact，φ 是 Π2 公式，P∈{P<δ, Q<δ}；则 M ⊨ "□ω1 φ(a)" ⇒ V[J] ⊨ φ(a)（P=P<δ 时可用 □δ）——即 Tower Sealing 的来源。

【论文】推论：Corollary 3.8（L659–665）V = Ultimate-L ⇒ 无 supercompact cardinal；Corollary 3.9（L674–680）Ultimate-L 猜想失败。

【论文】同样在 ZFC（+ Woodin 真类 + supercompact）中，不直接涉及 ZF(j)；与 ZF(j) 的对接须另行论证（见 §4 的派生问题）。

### 0.3 与项目文献口径的对照

【项目】`work/05_literature.md:59`（L5 条目）：

> "BKW：Reinhardt 的「层级」含 super Reinhardt / total Reinhardt / Berkeley；Reinhardt 与 HOD 猜想冲突；若 choiceless cardinals 一致则 Ultimate-L 猜想失败"

【本报告推断】"若 choiceless cardinals 一致则 Ultimate-L 猜想失败"是 BKW 的 choiceless 侧条件结论；Poveda 的 Cor 3.9 在 ZFC + Woodin + supercompact 下给出另一条条件下的证明。Goldberg 的 Thm 3.11 把 HOD 猜想在 ZFC + proper class extendible 下证否。两条合起来：**HOD 猜想与 Ultimate-L 猜想都在 ZFC 大基数语境下被反驳**。因此项目此前把 HOD 猜想标为"开放猜想、长期方向"的文献条目（`work/05_literature.md:326–332, :368`）需要改写为"已知（在 ZFC+大基数下）为假"。

【项目】`work/05_literature.md:250`：

> "BKW / Goldberg 幻灯片：在 HOD 猜想 + 真类多个 extendible 的假设下，没有 j:V→V；Weak HOD Conjecture 也可排除 Reinhardt + 位于 κω(j) 之上的 ω-huge（【未核实定理编号】）。"

【本报告推断】这条被 Goldberg Thm 3.11 进一步关死：在 ZFC + 真类 extendible 下 HOD 猜想本身是假的，于是"HOD 猜想 + 真类 extendible ⇒ 无 j"在 ZFC 里的前件永不成立，不能作为排除 Reinhardt 的条件工具。在 ZF(j) 里更不能用（无 AC、无真类 extendible 的 ZF 版本）。

---

## 1　「押注 HOD 猜想 / HOD amenability」的分支与期待清单

判定口径（本报告用）：

- **应降级**：该条目把"HOD 猜想（弱版本/HOD 反射）将会成立"、"HOD 与 V 足够接近"、"j|HOD 可和/可定义"、"HOD 平稳性/测度可搬到 V"当作路线的实质前件或期待。两篇论文之后，该前件所在的 ZFC 世界已被反驳（或至少被反向证明），ZF(j) 世界亦无理由期待；该路线不应再投入。
- **中性**：该条目只用 HOD ⊨ ZFC（Myhill–Scott）、HOD 内规范良序、HOD 内 ω-Jónsson 函数等合法事实；其真假与 HOD 猜想无关。
- **不受影响**：该条目完全不用 HOD（例如 small-family 试金石、[η,η⁺) 封闭族、长交定理等）。

> 注：下表的"应降级"多数**不是**两篇论文第一次造成的（如 H1/H2 早已被列为"长期方向，非当前"）；本报告给的是"新论文后应把这一旧判断固化/封存"。

### 1.1 押注「HOD 猜想成立（或弱 HOD 猜想 / HOD 反射可证）」的条目

| # | 文件:行 | 原文摘录（节选） | 为什么算押注 | 判定 |
|---|---|---|---|---|
| H1 | `work/05_literature.md:250–251` | "在 HOD 猜想 + 真类多个 extendible 的假设下，没有 j:V→V … HOD/OD 路线若要产生矛盾，必须证明一个尚未知的 HOD 猜想/反射定理 … 因此该路线只宜作为长期方向，不宜作为当前任务第一步。" | 把"将来能证明 HOD 猜想/反射"当作路线收尾前提 | **应降级**（Goldberg Thm 3.11 已把这个"将来"倒转：HOD 猜想为假） |
| H2 | `work/05_literature.md:326–332`（R6） | "…利用 BKW 的 HOD 二分、Weak HOD Conjecture 排除 Reinhardt 的结果，反证。… 需要证明 HOD 猜想或弱 HOD 猜想（或足够版本的「HOD 反射」）才能用 BKW 的结论；这是公开的大问题，不属本项目当前可完成的引理。" | R6 就是把 HOD 猜想当待证开放问题 | **应降级**（从"长期方向"改为"已反驳的期待"） |
| H3 | `work/05_literature.md:368` | "| 8 | **R6** HOD/HOD 猜想 | 强（但为开放猜想） | 很大 | 极高 | 长期方向，非当前 |" | 优先级表把"HOD 猜想"标为开放猜想、长期方向 | **应降级**（与 H2 同一 R6，可合并改写） |
| H4 | `work/ds_J_dependency_v2.md:514` | "… HOD 二分；HOD 猜想 + 真类 extendible ⇒ 无 j:V→V … HOD 猜想未证，不能无条件引用排除 j" | 把 HOD 猜想当可能成立的待证前提 | **应降级**（保留为文献边界，但"未证"须更新为"在 ZFC+extendible 下已被反驳"） |
| H5 | `work/ds_J_dependency_v2.md:544` | "| 用 V=HOD 或 HOD 猜想排除 j | HOD 猜想未证；若真成立（加真类 extendible）反而排除 Reinhardt | 只能作为「额外假设下的条件结论」 |" | 期待"HOD 猜想成立从而排除 j"；Goldberg 3.11 令该前件（ZFC+extendible 下）不成立 | **应降级** |
| H6 | `方案一与方案三评估/02_HOD_Amenability_Barrier.md:104` | "不能指望「直接证明 j|HOD 是 HOD 可定义类」——那已经等价于一个已知不可能或强于 HOD 猜想的断言。" | 把路线目标定在"至少 HOD 猜想强度"的断言上 | **应降级**（且已由 05_FinalVerdict 判不可行） |
| H7 | `方案一与方案三评估/05_FinalVerdict_Direction3.md:30` | "…要证 ω-可和性必须先突破 Suzuki / BKW / Schlutzenberg 的不可定义性与 HOD 猜想边界，没有实现任何降维。" | 同 H6，依赖"HOD 边界"未破 | **应降级** |
| H8 | `方案一与方案三评估/04_ObstructionProofs_N1_to_N4.md:95` | "…必须引入超越局部预测链、能直接打破 … 不可定义性边界的新全局公理或 HOD 反射定理；在纯 ZF(j) 下，这与直接证明 ZF(j) 不一致完全等价" | 要 HOD 反射定理（HOD 猜想的弱侧输出） | **应降级** |
| H9 | `work/ds_NS1_iterated_ultrapowers.md:55` | "Amenable 化 / HOD-Kunen | ① N_ω 或 J 使 j|HOD amenable；② HOD 内 Kunen | ① F6 给出不可定义性，堵死；② 属 NS4，且需要 HOD 猜想类输入" | 把 HOD 猜想类输入当作跑 HOD 内 Kunen 的条件 | **应降级**（NS1 已判死） |

### 1.2 押注「HOD amenability / HOD 与 V 可及」的条目

| # | 文件:行 | 原文摘录（节选） | 为什么算押注 | 判定 |
|---|---|---|---|---|
| A1 | `HANDOFF.md:264–268` | "若某个高于临界点的 j-固定正则层存在由固定序数定义的、在 V 中平稳的分割序列，则可用临界点与闭集交叉直接构造矛盾。当前只有 HOD 内的平稳性或测度资料，不能自动升级为 V-平稳性。…HOD 尾模型、j|HOD 可和性和固定序数平稳分割都应视为同一类表示问题的不同外观。" | 期待 HOD 的平稳性/测度资料可升为 V 可用 | **应降级** |
| A2 | `01_主线/Reinhardt-rank-boundary.md:389–409` | "…只要能在某个 j-固定正则层得到这种**固定序数定义的 V-平稳分割**，就不需要再做根族压缩，直接得到矛盾。" | 与 A1 同：把"HOD 侧分割可在 V 内平稳"当路线 | **应降级**（条件命题仍真，但"可实现"期待降级） |
| A3 | `01_主线/Round28Summary.md:76` | "**HOD amenability 缺口**。HOD 中的规范分割、测度或尾模型资料不能自动成为 V 中可用的 j-不变对象。" | 把三墙之一当作"待跨的墙"（主攻期待） | **应降级**（墙 → 永久诊断/红线） |
| A4 | `work/29_global_strategy_rank_boundary.md:242` | "这正是把 j|HOD 当作 HOD 内部可用嵌入时出现的 amenability 问题。若能证明该限制在某个尾模型中可定义且可替换，Kunen 型分割会闭合；…故 HOD 尾链只能作为诊断工具，不能当作已经完成的反证。" | 押注 j|HOD 尾模型可定义/可替换 | **应降级** |
| A5 | `work/29_global_strategy_rank_boundary.md:317` | "…需要一条把 j|δ 从尾移位序列一致延拓到全部序数的定理。这个延拓正是当前 HOD/amenability 缺口的有界版本。若能证明它，L[B] 的 AC 会让 Kunen 分割闭合…" | 押注延拓定理 | **应降级** |
| A6 | `work/29_global_strategy_rank_boundary.md:385–387` | "…这正是 j 对非满射集合的像集缺少可和性的具体表现。…若证明所有自然候选 C 都会在 j(C) 中产生非固定种子，则得到的是 amenability 障碍的具体见证" | 押注"C 可构造/可固定" | **应降级** |
| A7 | `02_覆盖与正规理想分支/TraceAtoms.md:34` | "HOD 中的测度不要求对 V 中的任意子集作决定，也不能在 HOD 中把外部的可数共尾列当作现成参数。" | 使用 HOD 测度 U（测度原子分支核心）；只用 HOD 内事实合法，但由此产生的"U 在 V 可用"期待不应有 | **中性（HOD 内合法）；路线期待降级** |
| A8 | `work/ds_B2_split_open.md:13, 15, 155` | "非可突破…SPLIT-OPEN 没有在现有对象上留下「待证不等式」，留下的是一个 V-侧 j-相容表示对象…其余缺口 = 这一条（墙 c: HOD amenability / 固定序数平稳分割）" | 把 SPLIT-OPEN 的剩余缺口等同于 amenability | **应降级**（并入墙，同码） |
| A9 | `work/ds_B1_u_open.md:218` | "HOD amenability 缺口 ｜ 可证蕴含：命题 B1-B（C1 ⇒ cf^{HOD}χ=ω ∨ HOD⊨χ 可测…）｜ 落入该墙（可证蕴含，非字面等价）" | 把 U-OPEN 的剩余缺口归到 HOD amenability | **应降级**（已归墙） |
| A10 | `work/37_deepseek_bottleneck_assault.md:15, 35` | "B2…正是第 28 轮墙 (c) HOD amenability 的实例…"；"命题 B1-B…正是 TraceAtoms §2 的原子/可测分支与 §5 的「HOD 测度不能当 V 测度」那堵墙" | 同上两条的总裁决 | **应降级**（裁决已定） |
| A11 | `02_覆盖与正规理想分支/MovingCells.md:108` | "…即使 J 没有这么多互不相交的正集，也能单凭 HOD 平稳性重做第 1 至 4 节中关于外移和支配的推导。" | 这是 HOD ⊨ ZFC 内构造 HOD 平稳集（合法），并不据此宣称 V-平稳 | **中性** |
| A12 | `01_主线/Reinhardt-rank-boundary.md:236` | "不能预设完整嵌入可以用序数参数编码，也不能仅由 A_{n+1}=j(A_n) 宣称 HOD[A_n] 形成下降链。" | 旧 HOD 尾模型路线押注的撤回声明 | **中性**（已撤回） |

### 1.3 不算押注、论文后仍合法的 HOD 使用（防止"红线"误伤）

| # | 文件:行 | 原文摘录 | 为何不是押注 | 判定 |
|---|---|---|---|---|
| N1 | `01_主线/Reinhardt-strategy-audit.md:8`；`:71–75` | "证明 μ=(h^+)HOD 来启用统一时限｜在高源前提下可推出 μ>(h^+)HOD"；"H_B=I ⇒ cf^V((h^+)HOD)=ω, (2^τ)^M < (h^+)V ≤ μ, τ=(2^h)M" | 条件性 HOD 基数比较；未假设 HOD 与 V 相等或 HOD 猜想 | **中性** |
| N2 | `STATUS.md:168` | "仅假设 |P|HOD=(h^+)HOD 就足够。该等式尚未证明。" | 这是 HOD 内部基数等式，不是 (λ+)HOD=λ+ 型 HOD 猜想 | **中性** |
| N3 | `01_主线/Round28Summary.md:68` | "固定点闭包函数的逐点性质不能替代集合级 amenability。" | 项目已明示不能从逐点固定推集合级 amenability | **中性** |
| N4 | `01_主线/Round29Summary.md:49` | "第三十三轮证明在这里新的像成员必然破坏 j|Vδ∈j(X_C)。这给出了原有 amenability 障碍的一个具体闭包版本。" | 已把 amenability 缺口定位为障碍，不是赌注 | **中性** |
| N5 | `work/ds_NS1_iterated_ultrapowers.md:259` | "`(OPEN-AMENABLE)`…已被 Theorem 3.21/§3.5 的不可定义性结论堵住" | NS1 已关闭，不再押注 | **不受影响** |
| N6 | `work/28_deepseek_screening_summary.md:74, 108–116` | "可当主攻的存活（SURVIVED）：0 个"；"wellfounded 两义律"等墓碑清单 | NS1–NS5 初筛全无存活；论文不复活它们 | **不受影响** |

### 1.4 非 HOD 的 Ultimate-L 相关条目（项目唯一一处）

| # | 文件:行 | 原文摘录 | 为什么算押注 | 判定 |
|---|---|---|---|---|
| U1 | `work/05_literature.md:59` | "BKW：… 若 choiceless cardinals 一致则 Ultimate-L 猜想失败" | 把 Ultimate-L 猜想失败当作"choiceless 条件下的待证项" | **中性／文献更新**：Poveda Cor 3.9 给出了 ZFC+Woodin+supercompact 下的另一条证明；更重要的是，**全文仅此一处**提到 Ultimate-L，项目没有以 Ultimate-L 为工作路线的分支，故 Poveda 对项目路线图的直接影响≈0（只作环境旁证） |

---

## 2　两篇论文之后的三个主线评估

先说明对应关系（依据 `01_主线/Round28Summary.md:72–78` 的三墙）：

- 任务里的「(CW_α)/small family 试金石」＝ 三墙 1「低支撑覆盖缺口」的两个外观：CW_α 是测度原子分支入口（`02_覆盖与正规理想分支/SeparatorLimits.md`、`UniversalTrace.md`、`FixedTests.md`，见 `HANDOFF.md:85–91`），small family 试金石是全局形式（`Round28Summary.md:84–92`）。
- 「[η,η⁺) 编码层」＝ 三墙 2「下一层编码缺口」在 δ=η⁺ 层的精确化（第 29–37 轮主线）。
- 「HOD amenability 墙」＝ 三墙 3。

### 2.1 结论表

| 主线 | 论文前状态（项目已有结论） | 是否依赖 HOD 猜想/HOD amenability？ | 两篇论文后 | 判定 |
|---|---|---|---|---|
| (CW_α)/small family 试金石 | 【项目】(CW_α) 的两条充分条件（D3/D4）已被第 15 轮否证（B3 裁决，`work/37:77–81`）；small-family 试金石与根族逃逸层未得到 X（第 28–29 轮） | **否**（CW_α 的语境使用 HOD 测度，但其语句是 OD 族/逐截段见证的组合命题；试金石完全不用 HOD） | ZFC 内的 HOD 猜想失败不改变这些 ZF(j) 命题的真值/可证性 | **不受影响**（作为路线本已因第 15 轮/B3 降级，新论文不是原因） |
| [η,η⁺) 编码层（第 29–37 轮） | 【项目】根族 X_η 满足 j|V_δ∈j(X_η)，逃逸坐标被压到 [η,η⁺)；第 33 轮参数层 V_{η+1}/V_{δ+1}；第 35–37 轮全记录/长交/共同区间定理 | **否**（用的是 Goldberg 的 ZF 内模型结果、Θ(V_η)=δ、no-small 等） | 论文不涉及该层 | **不受影响**（仍是最有生产力的主线） |
| HOD amenability 墙 | 【项目】三墙之一；方案三 N1–N4 关闭 B1–B4 四条桥并判"不可行"（`05_FinalVerdict:14–18`）；B1-B/B2 剩余缺口归入此墙 | **是**（这正是押注） | 论文在 ZFC 强假设下证 HOD 猜想失败（Thm 3.11）、Ultimate-L 失败（Cor 3.9），把"HOD/V 可及"的期待进一步压低；**不**构成 ZF(j) 内证否 | **受损（期待层面）**；"墙"仍是障碍而非定理 |

### 2.2 逐条理由

**（1）(CW_α)/small family 试金石：不受影响**

- 【项目】CW_α 需要一份见证同时满足所有 V_ξ 截段要求，或给出与真实两图递归相容的失败见证；第 15 轮已否证两条充分条件 D3/D4；B3 裁决（`work/37_deepseek_bottleneck_assault.md:16`、`:73–90`）称它与 low-support 打包"同型但无已证双向蕴含，未证未否"。
- 【项目】small family 试金石（`Round28Summary.md:84–92`；`Reinhardt-rank-boundary.md:195–232`）的证明链条是 no-small 定理 + eventually-dominating 论证 + j 对 V_δ 的初等性；**没有一步使用 HOD 猜想或 HOD amenability**。
- 【论文】Goldberg Thm 3.11 与 Poveda Cor 3.9 均以 ZFC 为前提；项目的 ZF(j) 已否定 AC（ZFC + j:V→V 推出 Kunen 矛盾）。论文的假设在 ZF(j) 中不可满足，**因此论文不改变这些命题的真值/可证性**。
- 【本报告推断】判定"不受影响"；但"该线作为投入方向"早已被第 15 轮 + B3 削弱——这与新论文无关，不要混同。

**（2）[η,η⁺) 编码层：不受影响**

- 【项目】第 29 轮（`Round29Summary.md:19–33`）：根族 X_η 的逃逸坐标 a∈[η,δ)（δ=η⁺ 正则时 a∈[η,η⁺)）。第 33 轮：按逐坐标有界组覆盖最小参数层 V_{η+1}，列出完整嵌入的最小参数层 V_{δ+1}（`HANDOFF.md:31`）。第 34–37 轮：AllRecords/LongIntersections/StationaryEscape 等。
- 【项目】该层的外部输入是 Goldberg 的 ZF 内模型结果（Theorem 3.27 / 3.12 / 2.20 / Cor 2.22 / 3.13 的证明；见 `Round35Summary.md:54`、`Round37Summary.md:30–32`），以及第 37 轮 B5 指出的假设 (H)（`work/37:117–119`：$\exists\alpha>\eta\ \exists$ 初等 $j:V_\alpha\to V_\alpha,\ j(\eta)=\eta,\ \operatorname{crit}(j)<\lambda_0$）。**这些都与 HOD 猜想无关**。
- 【论文】不涉及 Θ(V_η)、可良序闭无界族、长交、共同区间；假设也不匹配。
- 【本报告推断】判定"不受影响"，保留为当前最值得推进的主线。但必须继续把 (H) 作为显式假设（或补证），否则第 35 轮底座的条件性不变（B5）。这是既有技术债务，与两篇论文无关。

**（3）HOD amenability 墙：受损（战略层面），不能说"被论文证否"**

- 【项目】`Round28Summary.md:76` 把它列为三墙之一；第 12 轮测度原子分支、第 9 轮 SPLIT、第 8 轮 U-OPEN 的所有剩余缺口，经 B1–B3 裁决都归到这一墙（`work/37:15–16, 143–146`；`ds_B2:13, 15`；`ds_B3:9`）。
- 【论文】Goldberg Thm 3.11：在 ZFC + proper class extendible 下 `(λ+)^{HOD^W} < (λ+)^N` 对真类多个 λ 成立、HOD 假设失败（L719–729）。Poveda Cor 3.9：Ultimate-L 猜想失败。这两条从"外部世界"给出明确信号：**HOD 与 V 的距离可以是定理级的，并不必然"贴近"**；"用 HOD 作为 canonical 模型来约束 V"这一 Ultimate-L 程序的乐观预期已被反转。
- 【外部】Goldberg 2023（JML，《Strongly compact cardinals and ordinal definability》）摘要：假设存在强紧基数且 HOD 假设成立，则不存在 HOD→HOD 的初等嵌入。BKW 2019：HOD 猜想 + 真类 extendible ⇒ 无 j:V→V。结合项目一侧最基本的事实（j|HOD: HOD→HOD 初等且非平凡；见 `02_HOD_Amenability_Barrier.md:5–16`），可形成一个立刻可用的**派生问题**："在 ZF(j) 中，HOD 假设一旦（在足够的 HOD 大基数下）成立，就与 j|HOD 冲突"——即"HOD 假设必败"而非"我们得到矛盾"。
- 【本报告推断】"HOD amenability 墙受损"的准确含义：**押注"HOD 与 V 足够接近、HOD 侧资料足以搬到 V"的工作假说，被外部结果进一步否定；把它当"可以跨过"的墙去攻，应停止。** 但两篇论文不是 ZF(j) 定理，不能写成"论文证明 amenability 墙不可跨"；项目至今没证该墙可跨（也没证不可跨）。账本里应写「策略性降级」，不是「已证否」。

### 2.3 什么完全没变

- 【项目】no-small 定理、eventually-dominating 论证、尾固定引理（第 14 轮）、第 33–37 轮所有由 ZF(j) 推出的定理：只要不用"HOD 与 V 贴近"，都不受论文影响。
- 【项目】`work/37_deepseek_bottleneck_assault.md` 的 5 条 B1–B5 裁决仍有效：B1（U-OPEN 归墙 + 对 C1 的硬否定）、B2（SPLIT 归墙）、B3（CW_α 同型）、B4（轨道外壳链归并）、B5（(H) 缺口排雷）。五条中没有任何一条的数学内容依赖这两篇新论文。
- 【项目】`work/28_deepseek_screening_summary.md` 的 NS1–NS5：五个方向存活 0；新论文不复活它们（无一条用到 HOD 猜想）。NS4 的 L(V_λ)、L[j] 刚性路线仍被 I0/I1 校准判死。

---

## 3　「精确障碍定理」候选（若 ZF(j) 不一致不可达，能留下的最强障碍）

说明：候选按"可作为独立论文/报告发表、并且是 ZF(j) 的形式定理（或在明确补足条件下）"的标准提。每条给"陈述（量词与条件）、现状、增值、风险/待证点、验收标准"。

### 候选 A　HOD-不可和障碍（把 K1–K4/N4 定理化）

**陈述（候选）.** 在 ZF(j) 中，设 κ=crit(j)，δ=sup_n j^n(κ)，λ 为任一满足 j(λ)=λ 且 λ≥δ 的基数。则

- (A1) ¬∃ C ∈ HOD ( C ⊆ j[λ] ∧ |C|^{HOD} = λ )；
- (A2) ¬∃ ⟨A_n : n<ω⟩ ∈ HOD ( ∀n (A_n ⊆ j[λ]) ∧ sup_n |A_n|^{HOD} = λ )；
- (A3) 对任意 θ<λ 与 ⟨C_i : i<θ⟩ ∈ HOD（各 C_i ⊆ j[λ]），|⋃_{i<θ} C_i|^{HOD} < λ。

**现状.** 【项目/外部评估】K1（`02_HOD_Amenability_Barrier.md:31–52`）、K3（同文件 `:77–81`）、N4（`04_ObstructionProofs_N1_to_N4.md:81–90`）已给出证明骨架；N4 更强：对每个 C∈HOD∩P(λ) 且 |C|^{HOD}=λ，存在 N<ω 使 ∀i≥N，Q_i(C)=C 且 C⊄Q_i[λ]。**但这些只在 `方案一与方案三评估/` 的"外部 AI 评估"里，尚未作为 canonical 定理归档。**

**（本报告推断的）待审计点.** K1/N4 的证明把 `[C]^ω_HOD` 的 s 拉回 x，然后断言 x ∈ [λ]^ω_HOD。其中 x ∈ HOD 可从初等性推出，但"x 在 HOD 中可数"（HOD-可数性）未被原文严格证明：若 e:ω→s 的双射来自 HOD、而 j^{-1} 不在 HOD，那么 n↦j^{-1}(e(n)) 未必属于 HOD。**要把它当定理，必须先补一个 HOD-可数性小引理，或把 [C]^ω_HOD 改为 [C]^ω∩HOD 并把论证相应调整。** 本次核对未能从 K1 原文读到这一步的补足。

**增值（相对现有结论）.**
- 把"方向三不可行"（研究筛选判断，`05_FinalVerdict_Direction3.md:14–18`）提升为可引用、可 Lean 化的定理/条件定理；
- 给出"HOD 内部无法构造 j[λ] 的大块/可和族"的统一红线（A2 正是 K3 的否定形式；A3 是"任意 HOD-短序数列也不行"）；
- 直接封死一切"HOD-侧大集 → ω-Jónsson 收尾"的路线（K1 型），并把成功标准写清楚。

**风险与验收.**
- 证明缺口：HOD-可数性（见上）。
- 若补不上：可退为"以 HOD-可数性为附加假设"的条件定理；这仍有 red-line 价值。
- 验收：写成 2–3 页 note，附独立复核（或 Lean 抽象版），并检查是否与 ZF(j) 的已知事实（如 j(HOD)=HOD、HOD ⊨ ZFC）冲突。

### 候选 B　small 族不存在 + 逃逸坐标无界（根族试金石的反面定理）

**陈述（候选）.** 在 ZF(j) 中，设 δ>κ 为正则 j-不动基数（取 δ=η⁺ 情形），E_δ = {K : K:V_δ→V_δ elementary, crit(K)<δ}，J=j|V_δ。则对所有 X ⊆ E_δ：

- (B1)（已可推出，来自 no-small）  
  J∈j(X) ⇒ { ξ<δ : sup_{K∈X} K(ξ) = δ } ≠ ∅。  
  等价地：不存在 X 满足 J∈j(X) 且 ∀ξ<δ sup_{K∈X}K(ξ)<δ（即"不存在 (j,δ)-small 族"）。
- (B2)（候选强化；待证）  
  J∈j(X) ⇒ ∀β<δ ∃ξ∈(β,δ) sup_{K∈X} K(ξ) = δ。即逃逸坐标集在 δ 中无界（或至少在 δ 上共尾多个层次中反复出现）。

**现状.** 【项目】第 28 轮（`Round28Summary.md:84–92`、`Reinhardt-rank-boundary.md:195–232`）的试金石；第 29 轮（`Round29Summary.md:11–33`）已证存在单个坐标 a∈[η,η⁺)（δ=η⁺ 情形）；第 33 轮（`RootFibres.md`）证共尾固定点集不存在；第 29 轮说"逐点固定不能替代集合级固定"。**B2 尚未证明，项目没有相应引理。**

**增值.**
- B1 把"找 small 族"路线在 ZF(j) 内钉死：若 ZF(j) 一致，则此族不存在；任何宣称构造了它的结果必然是错的（可作为校验器）。
- B2 若成立，把第 29 轮"存在一个逃逸坐标"加强到"逃逸坐标无界多个"，于是"逐个加固定点条件/只移动有限个坐标"的所有策略被一次性否定（第 33 轮已证共尾固定点集不存在，B2 是"全坐标"版本的量化加强）。
- 可作为"如果 ZF(j) 不一致不可达，所留下的最强否定形式"。

**风险与待证点.**
- B2 可能比预期难：要证"逃逸坐标无界"，需把 X 限制到各 β 以上的子族而不失 J∈j(X)，这可能卡在"像成员条件"（`j|V_δ∈j(X)`）。若卡住，B2 作为独立开问题；不要写成已得。
- 验收：给出 B2 的证明（≥5 行、无选择）或明确的失败点（第几步哪个子族不再满足 J∈j(X)）。

### 候选 C　奇层覆盖不可编码障碍（V_{h+1} 代码不可能覆盖 H）

**陈述（候选）.** 在 ZF(j) 中，设 h 为 j-固定极限基数（h>λ），H=H(h)=ran ρ_h，W_h^∞ 为含尾段的超滤子类。若 C ⊆ W_h^∞ 由序数参数加上 V_{h+1} 内的参数一致地定义（即"在 V_{h+1} 内有统一代码"），则

  sup{ ρ_h(D) : D ∈ C } < H。

等价地：任何在 H 中共尾的真实种子族都**不能**在 V_{h+1} 之内被编码。

**现状.** 【项目】`01_主线/Reinhardt-rank-boundary.md:78–84`（§5 "下一试金石"）与 `:169–189`（§9）说的就是这个缺口：若存在来自 V_{h+1} 的统一代码且与商位置一起覆盖 H，就能把低限制分歧压回 Γ_h；否则说明"代码缺失"是局部分歧树无分支的原因。**这是未证命题。** 项目当前只知道"V_{h+1} 的唯一延伸不包含超滤子所在的 V_{h+2} 信息"（`Reinhardt-real-tests.md:270` 的表述）。

**增值.**
- 给"低支撑覆盖缺口"（三墙 1）与"奇层障碍"（三墙 2）提供一个精确的定理形式，替代"H=a 的边界"这类含糊记录；
- 如果证明的是（C 存在 ⇒ 矛盾），把它与 rank-boundary 的 Γ_h 论证合起来可给出"低限制分歧"的完整排除；如果证明的是上面的"不可能"陈述，则得到"低支撑覆盖必然失败"的否定性障碍（即 ZF(j) 一致时该路线永久关闭）；
- 相对现有（仅"若……则……"的条件讨论）：把结论/条件固定下来，作为未来每轮的验收标尺。

**风险.** 目前更像"把猜想写成精确形式"，而非有证明雏形的结果；短期不宜主攻，只能作为候选整理目标（1–2 页 proposal）。它与 (H)（B5）无关。

**候选优先级**：A > B > C（A 已有证明骨架、B 有可检验的强化、C 仍是"表述工作"）。

---

## 4　下一步定位的建议

### 4.1 选项比较

| 选项 | 收益 | 风险 | 建议 |
|---|---|---|---|
| 继续攻 ZF(j) 不一致 | 第 33–37 轮是真实的 ZF(j) 定理（无 HOD 依赖）；[η,η⁺) 层 + 长交 + 共同区间仍有可推进的明确接口（ImageClubFilter、CofinalTables、StationaryEscape 第 3–4 节，见 `Round37Summary.md:45–47`） | 37 轮无果；B1–B5 全"归约合并"（无硬阻塞也无突破）；继续可能只产局部不等式 | **主线保留、但设止损**：只做有"像成员/可良序族/闭无界像"接口的轮次；不再做纯局部不等式 |
| 转精确障碍定理 | 确定性高：A 有骨架、B1 现成、B2 可检；形成可发表/可引用的红线；不影响主线 | 学术上是"负面结果"；若写作不严谨（如 A 的 HOD-可数性）会制造假定理 | **并行做（低投入）**：先把 A 审计并写成 note，再试 B2；C 只写 proposal |
| 关注新派生问题 "HOD 猜想失败 + Reinhardt ⇒ ?" | 高话题度；可能与 BKW 2019 / Goldberg 2023（strongly compact + HOD hypothesis ⇒ 无 HOD→HOD 嵌入）直接对接：ZF(j) 的 j|HOD: HOD→HOD 是现成对象，若 HOD 中有强紧则可立刻得"HOD 假设必失败"（精确结论）；进一步或能得到"HOD 无强紧/无 extendible" | 高不确定：两论文都是 ZFC 理论，ZF(j) 无 AC；项目没有 ZFC 基数理论；翻译可能失败；容易陷入"外部理论依赖" | **仅做 1 轮筛查（明确预算）**，产出一页"能否在 ZF(j) 中形式化"的可行/不可行判据；不要投入主线 |

### 4.2 推荐的分层行动（【本报告推断】）

**主线（primary）**：继续第 38 轮 [η,η⁺) 编码层/像滤子线；保留 small-family 试金石为总目标的"形式化目标"（不再主动找 X）。理由：三条主线中只有它真正"不受论文影响 + 有近期进展"；B1 的否定已说明寻找 small 族不是末期的可行策略，而像滤子（`ImageClubFilter`）与共尾拼表（`CofinalTables`）的接口是新的、未穷尽的。

**副线（secondary，可并行）**：把 §3 的 A、B 写成正式的"障碍笔记"，并把 B1 和 A 的精确量词形式化（至少 Lean 抽象版）。若时间只够一项：**先做 A 的审计**（补 HOD-可数性，或加条件），因为它是"方向三不可行"的唯一证明基础。

**探索线（exploratory，最多 1 轮）**：把下面的"新派生问题"当问题清单过一遍（不承诺证明）：

1. ZF(j) 是否有"proper class of extendible"的 ZF 版本/项目内替代（例如在 HOD 内）？若有，Goldberg Thm 3.11 的 ZF 版本会给出"ZF(j) 下 HOD 假设在真类多处失败"——这会与 j 的 shearing 产生相互作用吗？
2. 用项目已有的 j|HOD: HOD→HOD 初等嵌入 + Goldberg 2023（strongly compact + HOD hypothesis ⇒ 无 HOD→HOD 嵌入）+ BKW 2019（HOD 猜想 + extendible ⇒ 无 j:V→V），能得到什么确切的 ZF(j) 结论？
3. Goldberg 2026 的 N（AD 模型、ω1 supercompact、λ+ 在 N 可测）能否在 ZF(j) 内有类似物（例如 L(Ord^ω) 或 HOD 侧）？若不能，说明是哪一条 ZFC 步骤不可移植（supercompact/Woodin 的定义、stationary tower forcing、或 HOD 二分）。

**明确停止/封存的**（沿用 `HANDOFF.md:307–315` 并加入本报告新增）：

- 不再投入：第 28 轮墙 (c) 的任何"攻墙"版本（含 j|HOD 可和/可定义/可延拓、HOD 测度转 V 测度、HOD 平稳转 V 平稳、HOD 尾模型）；B1-B/B2 的后续（id）；所有"等 HOD 猜想/弱 HOD 猜想/HOD 反射"的路线（H1–H9）。
- 不再投入：任何"以 Ultimate-L/canonical inner model 约束 V"的路线（项目本来没有，只此明确封存）。
- 不再新增：纯局部不等式 / 有限坐标修补（HANDOFF 已禁）；再提 HOD 的"技术性"修补。

### 4.3 风险与止损

- **时间风险**：主线 37 轮无果 → 设"两个完整轮次"的止损：若连续 2 轮只得到"归约合并/同型"（像 B1–B5 那样），应把资源切到障碍笔记 + 新派生问题筛查。
- **正确性风险**：新论文皆为 ZFC，且 Goldberg 的论文自述"significant use of AI"（`CanonicalModel.txt:14–15, 733–737`）——引用时不要把"AI 参与"当错误，但要等独立复核（外部）。本报告只把论文当"环境信号"，不作为 ZF(j) 的证明步骤。
- **迁移风险**：派生问题的 ZFC→ZF(j) 移植不自然（缺 AC、缺 supercompact 定义、缺 Woodin 基数、缺 choice-based 内模型论）；做一轮即止。
- **写作风险**：把"研究筛选判断"写成"定理"（`05_FinalVerdict_Direction3.md:18` 已警告）；本报告在 §3 给候选时把"已有证明"与"待证"分开，未来写论文须同守。

---

## 5　与现有战略清单的对齐 / 差异

- **对齐**：`HANDOFF.md:307–315` 的"不建议继续"清单全部保留（尤其"把 HOD 平稳集直接当成 V 平稳集"、"把无穷命中外壳链当良基性矛盾"等）。本报告不撤销任何已归档结论。
- **新增 2 条禁令**（由新论文支持，【本报告推断】）：
  1. 不得把"证明 HOD 猜想/弱 HOD 猜想/HOD 反射"当作任何路线的当前或预期步骤；
  2. 不得期待"HOD 与 V 在 λ+ 处一致"（或任何足以把 HOD 侧对象直接搬到 V 的近似）是定理级的。
- **核对**：`work/37` 的五条 B 裁决（B1–B5）与两篇论文无关，保持不变；`work/28` 的 NS1–NS5 仍 0 存活。
- **未改**：本报告不改动 STATUS/HANDOFF/01_主线 等 canonical；如需把 §1 的降级条目落账，建议由主控在下一轮在 STATUS 的"结论速览"或 HANDOFF 的"不建议继续"里加 2–3 句（不在本任务权限内）。

---

## 6　自检与边界

1. 只写 `work/ds_S5_strategy.md`。未修改任何现有文件。
2. 未读 `D:\CodexData\`；未使用 `work/gpt_log/`。
3. 未跑 Lean、未新增 Lean 文件；文中 Lean 提及均来自既有文件引用。
4. 所有【项目】引用均给"文件:行"；【论文】引用给 `work/papers_202612/*.txt` 行号；【外部】仅作背景，不作前提。
5. 本报告不主张 ZF(j) 一致或不一致；不声称两篇论文解决或影响 ZF(j) 的一致性。
6. skill 检查：可用 skill 目录无集合论匹配项（见文首）。
