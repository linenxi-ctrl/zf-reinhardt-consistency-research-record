# 子代理 X：第 19–24 轮跨轮接口核查、最小依赖链 v4 与读数框架抽象独立性检验

日期：2026-12-28  
执行：ds-x-round19-24-cross  
唯一写入文件：`work/ds_X_round19_24_cross_check.md`  
依据：`work/25_deepseek_round4_tasks.md` §一 与 §二.X；对照 `work/24_deepseek_round3_summary.md`

> **边界声明（强约束）**：本报告不修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 的任何文件；不新建/修改任何 Lean 文件；**不触碰第 25、26、27 轮的内容与开放问题**（`RestartRanks`、`TreeReplay`、`SeedDecoder`、`IntegerDelay`、`FiniteDelays`、`ExpandedDecoder`、`ExactRecovery`、`WaitingCount`、`JointClock`、`JointProjection`、`AuxiliaryDepth`、`RelativeEscape` 及第 27 轮在写文件均未读、未引）；不宣称 $\mathsf{ZF}(j)$ 被证伪或证相容。本报告的所有“已证”均指**在已接受上游前提下的条件纸面推导**。
>
> **skill 检查（开工前）**：已读本会话 `<available_skills>` 全表（HOI4 模组工具链、DSH 自身、Office、若干游戏逆向/建造、视频流水线等），**无任何条目匹配“集合论依赖图 / 跨轮记号审计 / 最小闭链 / 抽象公理模型”**，故未加载任何 skill。
>
> **必须披露的一次误触**：本任务明令“不读 `work/gpt_log/`”。本报告**未使用**该目录的任何内容；但在执行一次面向全仓的 `grep`（检索“元组形式”等词）时，返回结果尾部出现了 `work/gpt_log/rollout-*.jsonl` 的两行命中。发现后立即停止该路径检索，未再打开、未引用、未据此作任何判断；受影响段落（§1.3 第 2 条、§2.2）按“问题来源”只用 `work/24_deepseek_round3_summary.md`、`03_辅助/Marginal.md` 与 `01_主线/SeedClosure.md` 原文重核。

---

## 0　结论速览

| 编号 | 核查项 | 判定 | 级别 |
|---|---|---|---|
| X-1 | 第 19–22 轮“选图前高度阶梯”加码后，各参数族仍为 ZF 集合 | 逐条成立 | **绿灯** |
| X-2 | 第三批最高黄灯 **$\Gamma$ 下界**（S-Y1=T-Y2）在第 19–24 轮中的传播 | 未补，且要求**被放大**（须同步拉高） | **黄灯** |
| X-3 | 第三批黄灯 **$L>\sigma$**（Q-P6，ConeEscape §2 整表版）的传播 | `HitGaps` 未补；`OrbitLag` §6 对“新稳定区间”**已补**。剩一处待补 | **黄灯（部分已补）** |
| X-4 | 第三批黄灯 **Marginal 引理 G 的有限元组形式**（Q-P1）的传播 | 仍未写入 `Marginal`，但 19–21 轮引用面扩大（HitGaps、ShortRows） | **黄灯** |
| X-5 | 第三批黄灯 **R-Y1**（`CofinalPrediction` §1 的 $\mu\ge\lambda$）的传播 | 第 19–24 轮**未使用**该步；与主线闭链无关 | **绿灯（不相关）** |
| X-6 | 跨轮记号同名异物（$\sigma,\lambda,\tau,R(t),A(t),P_0,(B),H_b,\dots$） | 有碰撞登记；逐条查证**未造成实际误用** | **黄灯（表述）** |
| X-7 | 通往第 24 轮三结论的最小依赖闭链 v4 | 19 个新节点 + 12 个底座 + 外部；无环；`IndividualCones` 等不在闭链内 | **绿灯** |
| X-8 | `PredictionClosure` §3 式 (6) 的常界 $D_f$ 是否需在选图前纳入 $T$ | 不需要；可由“$\mathcal G$ 是集合、$T$ 是其首代码之替代上确界”验证；建议补一句 | **绿灯（+1 句补丁）** |
| X-9 | 第 22–24 轮读数抽象的可满足性（玩具模型） | **存在**满足所抽出的 (R1)–(R9) 的玩具模型 T2；唯一不自动满足的 (R10) 作为附加条件也可满足。抽象公理本身**不自证矛盾** | **黄灯（元评估，非漏洞）** |

**本子任务范围内：0 条红灯。** 逐条判绿处均写出“已核对的 2–3 个最易出错环节及成立理由”。

---

## 1　高度阶梯与第 18 轮黄灯传播审计

### 1.1　统一的“选图前高度依赖总表”

> 记号：$I=[h,H(h))$，$R=R(h)=\max\{h,H(h)\}+\omega\cdot4$（`RightMap.md:13`），$\delta=\sup_n j^n(\operatorname{crit}j)$，$k=d(h)$，$L=e(h)$。
> “选图前”= 在固定这对 $(d,e)$ **之前**必须已经取定的集合界或序数。

| 轮 | 文件·节（行） | 新增/加强的选图前要求（原文要点） | 必须先在 ZF 中成为集合的对象 | 集合性判定 |
|---|---|---|---|---|
| 18（基线） | `HighTableEscape.md:9–15` | 令 $\mathcal G$ = 所有 OD 函数 $h\to I$；对每个 $g$ 取**首定义代码** $c_g$；$T$ = 所有代码及解码计算的共同严格上界；$T>R(h)+\omega$（勘误：应 $\omega\cdot3$，T-Y1）；$d$ 的源 $>T+\omega$ 且 $k>h$；$e$ 使 $L>d(T)+\omega$；稳定种子区间（ConeEscape §2 型）使 $\Phi[I]\subseteq P$ | $\mathcal G\subseteq I^h$（集合）；$\{c_g\}$；$T$；稳定初始序数 | ✓（详见 §1.2） |
| 19 | `GlobalCoverFailure.md:11–15`（§1） | 给定任意界 $\beta$：取 $b>\max(\beta,\delta)$ 且 $j(b)=b$；再取 $h_b$ = “合格图的像在序数中无界的第一处”（新高度），且 $h_b>b$、$j(h_b)=h_b$ | 序数 $b$、$h_b$（本质是 Ord 上最小化） | ✓ |
| 19 | `GlobalCoverFailure.md:21`（§2） | 在**新高度** $h=h_b$ 上重做第 18 轮 §1：先收齐本高度 $h$→$I_h$ 的**全部 OD 表**首代码，再提 $d$ 的源、再提 $L$ | 同上，但以 $h_b$ 为参数 | ✓（同一构造，仅换参数） |
| 19 | `MinimalEscape.md:9`；`FixedIndexProduct.md:5,18,30–32` | 无新高度：只用 $M$ 内单射 $c:\beta^{<\omega}\to\beta$、HOD 后继基数列 $\theta_i$、外部的 $\rho_n$ | $\beta^{<\omega}$、$\theta_i$（HOD 递归） | ✓ |
| 20 | `HitGaps.md:9–15`（§1） | 表族从 $\mathcal G_{18}$ **扩大**到 $\mathcal G_{20}=\{$OD 部分函数 $g:I\times h\rightharpoonup I\}$；首代码加填充使 $c_g>H$；$T$ 覆盖它们；$T$ 还“超过前篇所需的界”；$d$ 源 $>T+\omega$；$L>d(T)+\omega$；$b_0>H(k)$；稳定初始序数包含 $d(T),b_0$ | $\mathcal G_{20}\subseteq\mathcal P(I\times h\times I)$（集合） | ✓ |
| 20 | `IndividualCones.md:9,17,23`（§1） | 无新高度：$\mathcal A_t=\{A\in V_R:\exists$ 有限 $B\subset h$，$\forall p\in\mathcal P_B(\{t\})\,p(A)=A\}$；$L_G(t)$；把局部参数统一消去为 $g:I\times h\rightharpoonup I$ | $\mathcal A_t\subseteq V_R$ | ✓ |
| 20 | `OrbitLag.md:90`（§6） | **稳定区间**须包含 $\pi(k,d(c))$（$c<T$）与 $\pi(k,d(z))$ 等全部首种子，“取 $e$ 时令 $L$ 超过这整个区间即可” | $\{\pi(k,d(c)):c<T\}$（$T$ 的像，集合） | ✓ |
| 21 | `ShortRows.md:9–13`（§1） | 表族再扩大为 $\mathcal G_{21}=\{$OD 部分函数 $g:I^{<\omega}\times h\rightharpoonup I\}$；“仍是一个集合”；把带填充首代码全部放进 $(H,T)$；随后稳定种子区间 | $\mathcal G_{21}\subseteq\mathcal P(I^{<\omega}\times h\times I)$；$I^{<\omega}=\bigcup_n I^n$ 是集合 | ✓ |
| 21 | `FirstMovement.md:24`（§1） | 取 $j$-不动极限 $\Gamma$，$Q_i=j^i(j\!\restriction\! V_\Gamma)$，充分晚固定 $R,h,\delta$（**未写定量下界**，见 X-Y2） | $\Gamma$ 序数 | ✓（存在，但下界未写） |
| 22 | `OrderedReadings.md:5`（§0） | 在 §1 的 $T$ 上**再加强**：$T>\sup_{x\in I}\pi(H+1,x)$（“这只是在选图前增大一个集合界”）；由此 $c(x):=\pi(H+1,x)<T$，$d(c(x))$ 有定义，$v:=\rho_h(U^e_{d(H+1)})$、$A(x)=\rho_h(U^e_{\pi(k,d(c(x)))})$ 等填充常量成为实际首秩 | $\{\pi(H+1,x):x\in I\}$（$I$ 是集合，$\pi$ 固定，像集为集合，上确界为序数） | ✓ |
| 22 | `OrderedReadings.md:14–16`（§1） | 事件代数 $\mathcal B$ = 由 $E(x,y,m,n)$（$x,y\in I,\ m,n\in\mathbb Z$）与全部有限集生成的布尔代数；良序；递归滤子 $\mathcal U\subseteq\mathcal P(\omega)$，秩 $<\kappa$ | $\mathcal B\subseteq\mathcal P(\omega)$（$I^2\times\mathbb Z^2$ 个生成元，有限布尔组合） | ✓ |
| 22 | `OrderedReadings.md:52–74`（§3） | $\nu$（共初列最小长度）、$\sigma=\min\{|Y|^M:Y\in M,Y\subseteq I,Y\ \text{共初}\}$、$\mu=|P|^M$ | 取最小序数/基数 | ✓ |
| 22 | `SuccessIndices.md:9–15`（§1） | $M$ 内单射 $q:\sigma\to P$（由 $\sigma\le|P|^M$ 取）；递归 $i_\xi$（第 1 个使读数低于 $<\nu$ 个需求的 $i$） | $q$ 的选取：先取 $M$ 内大小 $\sigma$ 的共初 $Y$ 与双射，再取 $p$…（在 $M$ 内，无须外部选择） | ✓ |
| 22 | `RecordClubs.md`、`ParentIntervals.md` | 无新高度 | — | — |
| 23 | `RegularCuts.md`、`WidthDeadline.md`、`BoundedCuts.md` | 无新高度（用 $M$ 内规范满射 $e_t:\rho\to t+1$、$M$ 内闭无界集族等；均由 HOD 的可定义良序规范选出，不用 AC） | — | — |
| 24 | `ReadingLayers.md`、`CrossRowExclusion.md`、`PredictionClosure.md`、`SharpPrediction.md` | 无新高度 | — | — |

**要点**：加码的只有 4 步——19 的“任意高标记 $b$”、20 的“全部 OD 表 $I\times h\rightharpoonup I$”、21 的“有限元组表 $I^{<\omega}\times h\rightharpoonup I$”、22 的“填充常量 $\pi(H+1,x)$ 与 $U^e_{d(H+1)}$”。23–24 轮**不再加高**。

（“18 轮基线”的 `T>R(h)+ω` 的 $\omega\cdot3$ 补丁 T-Y1，在第 20 轮由“令 $T$ 也超过前篇所需的界”一句显式承接；第 21 轮“全部放进 $(H,T)$”承接；第 22 轮“再要求它严格超过全部 $\pi(H+1,x)$”承接。这一条第三批黄灯在 19–24 轮被**吸收**，不再是活问题。）

### 1.2　集合性核查：4 个最易出错环节

1. **表族是集合而不是真类。** $\mathcal G_{18}\subseteq I^h$、$\mathcal G_{20}\subseteq\mathcal P(I\times h\times I)$、$\mathcal G_{21}\subseteq\mathcal P(I^{<\omega}\times h\times I)$，均由 $h$ 单独决定的集合的子集。`OD` 可由“存在序数元组与公式、且 $V_\zeta$ 的集合满足关系给出该函数”一阶表达，故 $\mathcal G\cap\{\text{OD}\}$ 由分离得到。**已核对**：(a) $I=I_h$ 是序数集，$I^{<\omega}$ 是可数并 $\bigcup_n I^n$（ZF 的有限序列集合，替代给出）；(b) 部分函数是 $I\times h\times I$ 的子集，其族是 $\mathcal P(I\times h\times I)$ 的子集；(c) 没把“所有序数参数”当作集合来用（下条）。
2. **首代码与 $T$ 的取法。** 对每个 $g\in\mathcal G$，因 $g$ 是集合，存在序数代码（高度、公式码、有限序数参数）；序数的良序保证**最小**代码 $c_g$ 存在。用**替代**于集合 $\mathcal G$ 得 $\{c_g\}$ 是集合，其并（含填充与解码秩余量）是序数 $T$。**没有**对“所有序数参数”取上确界（那是真类）；$T$ 是集合 $\mathcal G$ 的像之上确界。**已核对**：`HighTableEscape:13` 的“由替代”与 `HitGaps:13` 的“替代给出所有代码的共同严格上界 $T$”均为上述结构。
3. **稳定种子区间与 $L>\sigma^*$。** 稳定区间是一个“初始序数”（基数）$\sigma^*>$ 给定集合界（如 $b_0,d(T),\pi(k,d(c))$），存在性只用序数。**最易漏**：ConeEscape §2 的整表 $\langle U^e_\xi:\xi<\sigma^*\rangle$ 中的 $U_z=\{A\subseteq h:z\in e(A)\}$ 仅在 $z<L$ 有定义，故需 $L=e(h)>\sigma^*$。详见 §1.3 第 3 条。
4. **第 22 轮的 $T>\sup_{x\in I}\pi(H+1,x)$。** $I$ 是集合、$\pi$ 是固定可定义的序数配对（按最大坐标再字典序），故像集及上确界是集合（替代 + 并）。**已核对**：$x\in I$ 的序数不大于 $H(h)$，但本要求是**上确界**，由替代一次取到，不需遍历类；且该要求提前于选 $d,e$，使 $c(x)<T$ 与 $d(c(x))<d(T)<L$ 都成立（`OrderedReadings:84–90` 的 “由预留界”）。

**其余需在 ZF 中成集合的族（本批新用，均成立）**：$\mathcal B$（布尔代数，有限表达式生成）；$\mathcal U$（滤子，$\mathcal B$ 的子集）；良序后的递归（集合上的序数递归）；$\{i_\xi\}$、$\{B_\xi\}$、$X_\xi,L_\xi$（$\sigma$ 的子集）；$H_b(Z)$（标签有限树的根集，$\sigma$ 的子集）；$H^{<\omega}(Z)$（可数并）；所有读数列 $\mathcal L\subseteq{}^{\omega}\omega$；M 内闭无界集族（一致 OD 由参数 $\theta\le\sigma$ 展开，仍为集合，因为 Form 固定、$\theta$ 取值于集合 $\sigma+1$）；$\mathcal A_t$（$V_R$ 的子集）；$M$ 内单射 $q:\sigma\to P$ 及其余族。**Guess 检查**：不出现“对每个 $\theta$ 选一个 $C_\theta$”这种对族的选择，偶有“一致 OD 地给出”的族是**同一个公式**在 $\theta$ 上的求值，无需选择。

### 1.3　第 18 轮 4 条高优先级黄灯在本批的传播

| 第三批编号 | 内容（第 24 汇总 §三.1–4） | 19–24 的引用/放大 | 判定 |
|---|---|---|---|
| 1（最高） | $\Gamma$ 的秩下界：`HighTableEscape:37,82`、`NoMarkedBound:50,54` 应写 $\Gamma>H(h)+\omega$（且高于反射高度） | `FirstMovement:24`“取足够高的 $j$ 不动极限基数 $\Gamma$，充分晚的 $Q_i$ 固定 $R,h,\delta$”；`ShortRows:60`“取正确反射该定义的高度及充分晚的高图 $Q_j$ 固定该高度、序数参数、低序号和全部末父秩” | **未补，且要求被放大** → **X-Y2** |
| 2 | Marginal 引理 G 只有二元形式，SeedClosure 引其“有限元组形式” | `HitGaps:49`“投影引理 G 的元组形式给出 $p(J)=J$”；`ShortRows:19`“投影引理 G 固定全部边缘及联合超滤子”——两处均在**主线闭链**上 | **未补，引用面扩大** → **X-Y3** |
| 3 | ConeEscape §2 整表版缺 $L>\sigma$（否则 $U^e_\xi$ 无定义） | `HitGaps:15`“还可稳定高于 $d(T),b_0$ 的初始序数以内的种子表，见上锥逃逸 §2”——**未写** $L>\sigma^*$；`OrbitLag:90`“取 $e$ 时令 $L$ 超过这整个区间即可”——**已补**（但只对 §6 的稳定区间） | **部分已补** → **X-Y1** |
| 4 | `CofinalPrediction` §1 的 $\mu\ge\lambda$ 缺“$P$ 是 OD 序数集”一步（R-Y1） | 19–24 轮**未引用**该步；`CofinalPrediction` 在 19–24 中仅被 `IndividualCones:51`（引其 §1 的小族定义）用到，而 IndividualCones 不在闭链 | **不相关** |

**放大细节（第 1 条）**：第 18 轮的 $\Gamma$ 只需固定 $g,W_c,h,\delta$ 与递归（秩约 $H(h)+O(1)$）。第 21 轮起，$Q_i$ 还要：
- 固定 $R(h)$（$= \max\{h,H(h)\}+\omega\cdot4$，**大于** $H(h)+\omega$）；
- 逐项固定 $T_n(A)$ 的全部元素（$\subseteq I=[h,H(h))$，故要 $\Gamma>H(h)$）；
- 按格固定“反射高度 $\tau_G$”（可远大于 $H(h)$）及其序数参数（`ShortRows:60`）；
- `FirstMovement:24` 还要固定 $\delta$。
故第 18 轮“$\Gamma>H(h)+\omega$”的字面下界在 19–24 已**不够**；建议统一写成一句：
> “以下凡出现 $Q_i=j^i(j\!\restriction\!V_\Gamma)$，均取 $j$-不动极限 $\Gamma>R(h)+\omega$ 且严格超过本段出现的反射高度与全部已固定参数之秩；$Q_i$ 的尾固定性（$\forall\alpha<\Gamma\exists N\forall i\ge N\,Q_i(\alpha)=\alpha$，`TestChain` 第 14 轮勘误）对如此 $\Gamma$ 成立。”

**为什么仍是黄灯不是红灯**：$\Gamma$ 只作为“选得足够大即可”的存在参数出现（`FirstMovement:24` 的 “足够高”），不进入任何界的分母/上界，且对任意大的 $j$-不动极限基数成立，不改变结论。补一句即可。

### 1.4　本批新登记的表述级黄灯

| 编号 | 位置 | 内容 | 建议 |
|---|---|---|---|
| X-Y1 | `HitGaps.md:15` | 稳定种子区间（初始序数 $\sigma^*$）后没有写 $L>\sigma^*$；$L>d(T)+\omega$ 不能推出 $L>\sigma^*$（$\sigma^*$ 是大于 $d(T)$ 的**基数**，可远大于 $d(T)+\omega$） | 在 `HitGaps` §1“这些要求相容”处加一句“（先定稳定区间 $\sigma^*$，再取 $e$ 使 $L>\sigma^*$，由 `AdaptiveCover` §2 的 $L$ 可跨任意给定界）”，或统一引用 `OrbitLag` §6 的写法 |
| X-Y2 | `FirstMovement.md:24`、`ShortRows.md:60` | $\Gamma$ 无定量下界（见 §1.3） | 见上引句 |
| X-Y3 | `HitGaps.md:49`、`ShortRows.md:19` | 引 `Marginal` 引理 G 的“元组形式”，但 `03_辅助/Marginal.md:9–28` 只证二元 | 在 Marginal 补“有限元组形式”三行（与 Q-P1 同） |
| X-Y4 | `PredictionClosure.md:68` | §3 (6) 的 $D_f$ 来源建议补一句“该读回表属于 `ShortRows` §1 的 $\mathcal G_{21}$，其代码 $<T$”（见 §2.4 的绿灯核实） | 一句 |
| X-Y5 | `ShortRows.md:13` | “把带填充的首代码全部放进 $(H,T)$” —— $(H,T)$ 未定义（应为两个界并列） | 改为“把首代码置于 $H$ 以上、$T$ 以下” |
| X-Y6 | §2.2 记号表 | 跨轮同名异物（见下） | 在续写处统一 |

---

## 2　跨轮记号碰撞与最小依赖骨架 v4

### 2.1　关键基数与读数记号的精确关系

| 记号 | 定义（出处） | 与其他量的关系 |
|---|---|---|
| $h$ | 第 3 轮封闭高度（`AdaptiveCover:30–32`），$h>\delta$，$\operatorname{cf}^Vh>\omega$，$h$ 是 V 基数因而是 HOD 基数（`GlobalCoverFailure:34`） | 一切 $I,R,H$ 的基 |
| $h_b$ | 第 19 轮带标记的对应高度：$h_b>b$，$j(h_b)=h_b$，$h_b$ 封闭（`GlobalCoverFailure:11–17`） | 与 `H_b(Z)` 无关（撞名，见 §2.2） |
| $H(s)$ | $\operatorname{ran}\rho_s$（`RightMap:11`），$H(s)>s$ | $I_s=[s,H(s))$，$\Phi:I\to P\subseteq I$ |
| $R(h)$ 与 $R(s)$ | 高度/`RightMap:13`：$R(s)=\max\{s,H(s)\}+\omega\cdot4$ | 与第 22 轮后的读数 $R(t)$ **同名异物**（见 §2.2） |
| $\alpha(t)$、$\alpha(h)$ | 最小失败序数（`GlobalCoverFailure:49`）——即“有可数列不被任何 HOD 大小 $\le t$ 的集合覆盖”的最小序数。$\alpha(h)$ 是其中 $t=h$ 的特例 | $\alpha(t)$ 为 HOD 基数，$\operatorname{cf}^V\alpha(t)=\omega$；$t<\alpha(t)$ 单调；$\alpha(u)=\alpha(t)$（$t\le u<\alpha(t)$，`MinimalEscape:32`）；$\alpha(h)\le W(\vec z)\le\Lambda\le\mu$（`ActualWidths:57`）；$\alpha(h)\le\mu$（`HighTableEscape:63`、`WidthDeadline:87`） |
| $\Lambda$ | $W(\vec r)=W(\vec u)=W(\vec w)$（`ActualWidths:38`），$W(f)=\min\{|Y|^M:Y\in M,\operatorname{ran}f\subseteq Y\subseteq I\}$（`ActualWidths:16–20`） | $h<W(\vec z)\le\Lambda\le\mu$；$\operatorname{cf}^V\Lambda=\operatorname{cf}^VW(\vec z)=\omega$（`ActualWidths:58`）；$W(\vec a)=\Lambda(a)$；$\Lambda(a)=\sigma$ 是 `SharpPrediction:56` 的分支 |
| $\lambda$ | **两义**：(i) 第 19 轮 `FixedIndexProduct:5` 的 $\lambda=\alpha(h)$，并在 `FixedIndexProduct:41` 等用作失败高度类成员；(ii) 第 21 轮 `ShortRows:45` 的 $\lambda$ = $S$ 上（最终严格不等式 $\prec$ 的）无上界列的最小长度，$\lambda<\kappa$。`OrderedReadings:56` 明确写“若 $\lambda$ 是上一轮……”即 (ii) | (i) 与 (ii) **没有任何一行同时出现**；`OrderedReadings:56` 给 $\lambda_{(ii)}\le\nu$。合写时建议改记 $\lambda_{\rm fail}=\alpha(h)$、$\lambda_{\rm chain}$ |
| $\nu$ | 共初列的最小长度（`OrderedReadings:52–55`）；无限正则，$\omega\le\nu<\kappa$ | $\operatorname{cf}^V\sigma=\nu$（`OrderedReadings:72`）；$\operatorname{cf}^V\chi=\nu$（`SuccessIndices:69`）；“最终”即 $\nu$ 的有界初段之后（`ReadingLayers:11`） |
| $\sigma$ | 第 22 轮：$\min\{|Y|^M:Y\in M,Y\subseteq I,Y\text{ 共初}\}$（`OrderedReadings:60`）；$h<\sigma\le\mu$，HOD 集合共初 $\iff$ $|Y|^M\ge\sigma$ | 与第 16 轮 `ConeEscape:33` 的 $\sigma$（“大于 $b,H(k)$ 的**无限初始序数**”，用于整表稳定）**同名异物**；19–24 轮正文未用 ConeEscape 的 $\sigma$（`HitGaps:15` 只引“上锥逃逸 §2”而不写字母），无实际混用。第 23 轮 `WidthDeadline:5` 起在“$\sigma=(\rho^+)^M$”下工作；`SharpPrediction:53` 亦设 $\mu=\sigma=(\rho^+)^M$ |
| $\chi$ | 最小 HOD 基数使得有 HOD 大小 $\chi$ 的成功代码表（`SuccessIndices:66`） | $\sigma\le\chi\le\mu$，$\operatorname{cf}^V\chi=\nu$（`SuccessIndices:68–69`） |
| $\mu$ | $|P|^M$（`ActualWidths:7`、`OrderedReadings:62`、`SuccessIndices:5`、`ParentIntervals:5`、`WidthDeadline:5`、`SharpPrediction:5`） | $\sigma\le\mu$；$\mu=\sigma=(\rho^+)^M$ 为 `WidthDeadline` §4–5、`SharpPrediction` §3–4 的分支；`SharpPrediction` 前两节改用 $q:\mu\to P$ 双射作标签表 |
| $R(t)$ | 第 23 轮起：$R(t)=r(q(t))$（`RegularCuts:7`、`WidthDeadline:5`、`BoundedCuts:5`、`ReadingLayers:5`、`CrossRowExclusion:5`、`PredictionClosure:5`、`SharpPrediction:5`） | $B_\xi=R(i_\xi)$；$X_\xi=\{t:R(t)>B_\xi\}$；$L_\xi=\{t:R(t)=B_\xi\}$（`ReadingLayers:8–9`） |
| $A(t)$ | `PredictionClosure:11`：$A(t):=r(a(t))=\min(P_0,R(t)-1)$ | $r(u^t_n)=A(t)-n$，$r(w^t_n)=A(t)-n-1$。与 `OrderedReadings:80–82` 的 $A(x)=\rho_h(U^e_{\pi(k,d(c(x)))})$ 是**同名异物**（一个是读数，一个是手文首秩）。与 $a(t)$（`CrossRowExclusion:5`）、$a(x)$（`RightMap:25` 的“最大封闭序数”）也不同（见 §2.2） |
| $X_\xi$ | 第 23–24 轮：$\{t<\sigma:R(t)>B_\xi\}$（`RegularCuts:8`）；递增、并覆盖 $\sigma$；$i_\xi=\min(\sigma\setminus X_\xi)$ 即“首次缺失” | 与 `GlobalCoverFailure:40` 的任意集合 $X$ 无关；也不同于第 20 轮 `ActualWidths`/`HitGaps` 的 $\mathcal X'$ 等 |
| $(\mathrm B)$ | 第 23 轮 `BoundedCuts:9–17` 的三条等价条件（每个 $X_\xi$ 有界 ⬄ 每个无界外部集读数共初 ⬄ ∀x {t:R(t)≥r(x)} 有界） | 与“有限低标记集 $B$”/`OrbitLag` 的 $B$（有限集）/`FirstMovement` 的 $B$（(1) 中的集合）**同名异物**；`HitGaps`、`OrbitLag` 的 $B$ 不是条件 |
| $H_b(Z)$ | 第 24 轮 `PredictionClosure:54`：所有 $b(T)\le b$ 的根标签，$b(T)=$ 从根到叶的边标 $e_j$ 之和的最大值 | 与 `h_b`、`H(h)` 无混用；与 `HighTableEscape` 的 $H$ 不是同一物件（一个是函数符号 $H(h)$，一个是下标表达式 $H_b$） |
| $P_0$ | **两义**：`PredictionClosure:9` 的 $P_0=\min$ of 两个填充常量的读数；`FixedIndexProduct:74` 的 $P_0$=只含空串（$\prod_{i<0}\emptyset$） | 两文件不在同一引用链的同一处，**未实际混用**；合写时注意 |
| $\tau$ | **两义**：(i) `ShortRows:113` 的 $\tau$ = 长度 $\lambda$ 的严格无上界链首秩值域的最小 HOD 覆盖基数（$h<\tau\le|P|^M$，$\operatorname{cf}^V\tau=\lambda$）；(ii) `GlobalCoverFailure:9` 的 $q:V_\tau\to V_\tau$ 中的高度变量 | 不共现；无实际误用 |
| $\theta_\xi$、$\gamma$、$\rho$ | **多义**：`RegularCuts:27` 的 $\theta_\xi$=首个更大 $X_\xi$ 成员；`FixedIndexProduct:30` 的 $\theta_i$=HOD 后继基线；`RightMap:38` 的 $\theta_B(A)=\operatorname{otp}\widehat C_B(A)$。`MinimalEscape:50`/`FixedIndexProduct:5` 的 $\gamma=\operatorname{cf}^M\lambda$；`ShortRows:123` 的 $\gamma=\operatorname{cf}^M\tau$；`RegularCuts:62` 的 $\gamma=\operatorname{cf}^M\sigma$。$\rho$：$\rho_h$（比较秩）、$|i_\xi|^M$（`RecordClubs:25`）、$\rho_n$（`FixedIndexProduct:32`）、$(\rho^+)^M$（`WidthDeadline:5`）、`SharpPrediction:81` 的 $\rho$ | 均有局部上下文，未实际混用 |

### 2.2　同名碰撞登记与“是否已造成误用”

| 碰撞 | A | B | 核查结论 |
|---|---|---|---|
| $\sigma$ | 第 16 轮 ConeEscape 的稳定初始序数 | 22–24 轮最小共初宽度 | 19–24 轮正文**未出现** A；引用 ConeEscape §2 处只写“上锥逃逸 §2”而无 $\sigma$。无混用，但建议以后分开命名 |
| $\lambda$ | 19 轮 $\alpha(h)$ | 21 轮最小无上界长度 | 无一行共现；`OrderedReadings:56` 的“若 $\lambda$ 是上一轮……”字面指 B。无混用 |
| $R(t)$ / $R(h)$ | 读数 | 高度 $R(s)=\max\{s,H(s)\}+\omega\cdot4$ | 第 20 轮前用 $R=R(h)$（`HitGaps:9`、`ActualWidths`），第 22 轮起用 $R(t)$（`RegularCuts:7` 等）。两者的“文件内”从未同时作不同义使用；**跨轮**是同一字母两义。无混用 |
| $A(t)$ / $A(x)$ / $A$ | 读数 $r(a(t))$ | 手文首秩 $A(x)=\rho_h(U^e_{\pi(k,d(c(x)))})$；有限集 $A\subset I$ | 无混用；`PredictionClosure:11` 与 `OrderedReadings:80` 不同文件 |
| $(B)$ / $B$ | 条件 (B) | 有限低标记 / 有限集 / $B\subset I$ | 无混用；`BoundedCuts` 内只作条件义（大写括号体），其余文件里的 $B$ 是集 |
| $P_0$ / $P_n$ | `PredictionClosure:9` 的读数常量 | `FixedIndexProduct:74` 的空串积、$P_n$ | 未共现；无混用 |
| $H_b(Z)$ / $h_b$ / $H$ | 根标签闭包 | 第 19 轮带标记高度；$H(h)$ | 无混用 |
| $\tau$ / $\theta_\xi$ / $\gamma$ / $\rho$ | 见 §2.1 末两行 | — | 均为局部多义，未混用 |
| $C$ | `PredictionClosure:28` 的常界 $C=\min(D_G,P_0)$ | `RightMap:33` 的 $C_B(A)$、$C(t)$、$C(A)$（`FixedRanks:17`） | 无混用；但建议 `PredictionClosure` 改用 $K$ 或 $\Theta$ 避免与 $C(t)$ 撞 |
| $D$ | `OrbitLag:23` 的 $D(A,B)$（步差集） | `OrderedReadings` 的常界 $D$；`HitGaps:35` 的 $D_x$ | 无混用 |
| $L$ | `L=e(h)` | `FirstMovement:11` 的 $L_p(A)$；`ReadingLayers:9` 的 $L_\xi$ | 无混用（$L_\xi$ 是新层记号，`ReadingLayers` 内没有 $L=e(h)$；但跨文件撞字母，注） |
| $V$ / $V_h$ / $V_R$ | — | — | 一致 |
| $p$ / $p_i$ / $p$（图） | `FirstMovement:24` 的测试列 $p_i$ | `RightMap:33` 的图 $p\in\mathcal P_B(A)$；$p:\theta\to P$（`SuccessIndices:50`） | 无混用 |
| $B_\xi$ / $B_\xi(B)$ | 读数 $R(i_\xi)$ | 第 19–21 轮无 $B_\xi$；仅 $B$ 为集 | 无混用 |

**总判定**：碰撞登记共 14 组，**没有一处两义在同一定理的同一步里混用**。这是本批跨轮一致性的主要成果之一（与 T 报告“13 组碰撞、未误用”的结论同型）。级别：**黄灯（表述）**，不触及推导。

**注**：有一处会令人务必注意——`GlobalCoverFailure:9` 的 $q:V_\tau\to V_\tau$ 与 `OrderedReadings:62` 的“$q:\sigma\to Y_0$ 双射”、`SuccessIndices:9` 的“$q:\sigma\to P$ 单射”、`SharpPrediction` 的“$q:\mu\to P$ 双射”都是 $q$：同字母共 4 义（图、满射、单射、双射）。这 4 处之间同样无混用，但后续合写时建议：
- 图：保留 $d,e$；
- 满射/单射：$q_\sigma$；
- 双射：$q_\mu$。

### 2.3　最小依赖闭链 v4

**目标三节点**：`BoundedCuts`（BC）、`PredictionClosure`（PRC）、`SharpPrediction`（SP）。

**第 0 层（外部/公理，5 项）**：ZF($j$)（含 j 的分离与替代）；第 14 轮尾固定性（`TestChain` 拉回 + `LimitOrder` §3 的 $N(\xi)$ 型：$\forall\alpha<\Gamma\exists N\forall i\ge N\ Q_i(\alpha)=\alpha$）；No-Berkeley §2–§3（比较秩保护）；$\mathrm{HOD}=M$ 的常规事实（M 有可定义良序）；$h>\delta$ 的封闭高度与其基数性（`AdaptiveCover`）。

**第 1 层（第 5–18 轮底座，11 条）**：

1. `RightMap`（§1 $H,R,I,\Phi$；§2 定理 O、$C_B,\widehat C_B$；§3 定理 P；§4–5 全交为空/下界）
2. `OrbitCover`（定理 Q；定理 R；定理 S 的起点形式如需）
3. `FixedRanks`（§1 引理 1；§3 定理 J；§4 定理 K）
4. `Marginal`（§1 引理 G，**需补有限元组形式**）
5. `AdaptiveCover`（§2 $h$ 封闭、$s,d,e$ 的“两图同源”；§3 可移动性）
6. `SeedClosure`（§1：$h\subseteq K(u)$、$C^+(u)\hookrightarrow h$；§2–4）
7. `RankCones`（§1 固定种子引理、§2 乘积引理）
8. `ConeEscape`（§2 整表版的种子稳定；含要与 $L>\sigma^*$ 对齐——见 X-Y1）
9. `HighTableEscape`（§1 全部表首代码的 $T$；§2 解码恒等；§3 最终避开 (2)）
10. `NoMarkedBound`（§1 (1)）与 `MarkedBounds`（§6 (5)）——**可省**：`HitGaps:86` 只在“若只用一般高度”的备选句用 NoMarkedBound；MarkedBounds 仅由 HighTableEscape §4 进入而未进闭链；**若删去这两个文件，闭链仍可运行。**
11. `TestChain`/`LimitOrder` 的尾固定性（与第 0 层重叠，可并入）。

**第 2 层（19–21 轮，9 项）**：

| 节点 | 供出的关键输入 | 直接依赖（同层/下层） |
|---|---|---|
| `GlobalCoverFailure` | §1 $h_b$；§2 $T$ 重做；§4 $\alpha(t)$ 及 $\alpha(t)$ 是 HOD 基数、$\operatorname{cf}^V\alpha(t)=\omega$、$\gamma(t)$ 两条（`GlobalCoverFailure:49–60`） | `HighTableEscape`、`AdaptiveCover`、`RightMap`；$h_b$ 的“反证+序数最小” |
| `MinimalEscape` | §1 前缀编码（把整列覆盖 ⇔ 最终避开）；§2 (1)（$|Y|^M<\alpha$ 最终避开）；§2 (2) $\alpha(u)=\alpha(t)$；§3 失败高度类 $\mathcal S$ | `GlobalCoverFailure`、`HighTableEscape` |
| `FixedIndexProduct` | §1 低参数消去；§2 奇异分支的 $\theta_i$；§3 (2) 逐坐标窄表；§4 $\mathcal R$ 有界/无界二分与固定 $q$；§6 $y^*$ | `MinimalEscape`、`GlobalCoverFailure` |
| `ActualWidths` | §1 $W(f)$；§2 (1) $h<W(\vec z)\le\Lambda\le\mu$；§3 $\Lambda,W(\vec z)\in\mathcal S$，$\operatorname{cf}^V\Lambda=\omega$；§5 闭包矛盾；§6 (2) | `FixedIndexProduct`、`FixedRanks`、`HighTableEscape`、`MinimalEscape`、`OrbitCover`、`RightMap` |
| `HitGaps` | §1 $T$ 扩到 $I\times h\rightharpoonup I$；§2 提升引理 (3)；§3 (4)；§4 (5) 任意长漏猜区间；§5 (6)；§6 适用范围 | `ActualWidths`、`AdaptiveCover`、`ConeEscape`、`FixedRanks`、`HighTableEscape`、`Marginal`、`RightMap` |
| `OrbitLag` | §1 $T_n(A)$；§2 $D(A,B)$ 为下闭/相加/校准；§3 (3)；§3 (4) 一次命中 $\Rightarrow n+2\in D$；§4 (5)；§5 等价检验；§6 $S$ 与 $L$ 超区间 | `HitGaps`、`ActualWidths`、`OrbitCover` |
| `FirstMovement` | §1 $L_p(A)$、$\exists$ 有限性、$L_i(A)\to\infty$；§2 保留同一标记 (3)；§3 (4) 一次命中尾部下界；§4 有限/无穷比较 | `HitGaps`、`OrbitCover`、`OrbitLag`、`RightMap`、`TestChain/LimitOrder`（尾固定性） |
| `ShortRows` | §1 $\mathcal G_{21}$ 与有限元组提升 (1)；§2 (2) $\ell_i$ 不等式、(3) HOD 小集上界、(4) 无上界链；§3 多行化简；§4 整行排除；§6 $\tau$ (7)；§7 成功代码列 | `FirstMovement`、`HitGaps`、`OrbitLag`、`OrbitCover`、`RightMap` |
| `OrderedReadings` | §1 $\mathcal B$、$\mathcal U$、$r$，连同 (1) **$r(\Phi(x))=r(x)-1$**、(2)；§2 (3) **OD 下界** 与 OD 双射保读；§3 (4)(5) $\sigma,\nu$ 与共初/宽度分界；§4 (6) 填充投影等价、(7) | `FirstMovement`、`ShortRows`、`OrbitCover`、`Marginal`、`RightMap` |

**第 3 层（22–23 轮，5 项）**：

| 节点 | 供出 | 依赖 |
|---|---|---|
| `SuccessIndices` | §1 标签 $i_\xi$ 与 (1)；§2 允许索引宽度随行增、(2)；§3 (3)(4)；§4 $\chi$ (5) 与最小成功族 | `OrderedReadings`、`ShortRows`、`FixedRanks` |
| `RecordClubs` | §1 (1)（更小序号不能生成 $i_\xi$）；§2 (2) 闭包；§3 后继基数处 (3)、$\mathfrak A\restriction i_\xi\prec\mathfrak A$；§4 初始序数行 | `OrderedReadings`、`SuccessIndices` |
| `ParentIntervals` | §1 (1) 越过任意界；§2 强硬二分 (2)；§3 区间与 $s_\xi$ | `FirstMovement`、`OrderedReadings`、`RecordClubs`、`SuccessIndices` |
| `RegularCuts` | §1 (1) 闭包；§2 $\theta_\xi$ 正则、共尾；§3 一致 OD 族 (4)；§4 两种行；§5 奇异分支 | `OrderedReadings`、`SuccessIndices`、`RecordClubs`、`FixedIndexProduct`（§5） |
| `WidthDeadline` | §1 尾段单调 (1)(2)；§2 统一时限 (3)；§3 (4) $W$ 与共初；§4 (5) $\mu=\sigma$ 等价；§5 $\alpha(h)=\mu$ 与 $(h^+)^M$ | `OrderedReadings`、`ActualWidths`、`FirstMovement`、`ParentIntervals`、`RegularCuts`、`ShortRows`、`SuccessIndices` |

**第 4 层（24 轮，5 项，含三目标 BC/PRC/SP）**：

| 节点 | 供出 | 依赖 |
|---|---|---|
| `BoundedCuts` | §1 (B) 三等价；§2 有界分支（$\sigma$ 正则、$s_\xi$、统一时限替代后继假设）；§3 无界分支（$X_\xi\prec\mathfrak A$、$\sup X_\xi=\sigma$）；§4 (B) 失败时的实际轨道要求 | `OrderedReadings`、`RegularCuts`、`WidthDeadline` |
| `ReadingLayers` | §1 (1) $e(\pi(s,t))\in L_\xi$；§2 (2) 层无界 ⬄ HOD 大小 $\sigma$；§3 同一行号界；§4 两两不交层 | `BoundedCuts`、`RegularCuts`、`OrderedReadings`、`SuccessIndices` |
| `CrossRowExclusion` | §1（两批索引的预测排除）；§2 (3) $H_G(Z)$ 的 HOD 小限制；§3 (4) 全深度读取；§4 共同下界轨道 | `BoundedCuts`、`OrderedReadings`、`ParentIntervals`、`ShortRows`、`WidthDeadline` |
| `PredictionClosure` | §1 (2) 单次命中（$C=\min(D_G,P_0)$）；§2 (4) 树下界 $R(t_{\rm root})\ge D-b(T)$；§3 (5)(6) **OD($V_h$) 序型 $<\sigma$**；§4 有限二分 | `CrossRowExclusion`、`OrderedReadings`、`WidthDeadline`、`ParentIntervals` |
| `SharpPrediction` | §1 (3) 最小代价恰 $b$；§2 等价 1↔2；§3 三个等价、取得全部标签；§4 (5) $d_s(t)\le c_s(t)\le d_s(t)+1$ | `OrderedReadings`、`PredictionClosure`、`ShortRows`、`WidthDeadline` |

**v4 = 第 0 层 5 条（外部/公理）+ 第 1 层 11 条（其中第 10 条的 2 个文件可省、第 11 条与第 0 层重叠）+ 第 2 层 9 + 第 3 层 5 + 第 4 层 5（含 BC/PRC/SP 三目标）= 35 条，净 32 条。**

**最小性论证（“每个节点都被三目标经传递闭包需要”）**：
- 三目标的直接依赖已列；逐项沿引用链向上（`RegularCuts`→`SuccessIndices`→`OrderedReadings`→`FirstMovement`→`HitGaps`→`ActualWidths`→`MinimalEscape`→`GlobalCoverFailure`→`HighTableEscape`；`CrossRowExclusion`→`ReadingLayers`→`BoundedCuts`；等）都可追到由三目标出发的有向路径。
- **不在闭链里的**：`IndividualCones`（无任何 19–24 文件引它；它只引 `Branching`/`CofinalPrediction`/`RankCones`）、`CofinalPrediction`（只被 `IndividualCones` 引）、`Branching`（只被 IndividualCones 引）、第 8–13 轮的分支机器（BK/BC/BP、$(U\text{-}OPEN)$、SPLIT-OPEN 等）、`Fibre`、`SeedGap`、`LocalProfileWidth`、`SeparatorLimits`（后者只给 $\mathrm{OD}(V_h)$ 记号）。
- **可以改为一句内联的**：`FixedTests` §1–2（只被 HighTableEscape §6 与 NoMarkedBound §3 用，本闭链未用其结论）、`MarkedBounds` §6(5)（只经 HighTableEscape §4）、`AdaptiveCover` 的 §3 可移动性（可直接引用其结论）。
- **无环检查**：对 19 个新节点做拓扑排序得到上表自下而上严格的层序（第 2 层 < 第 3 层 < 第 4 层）；扫过所有 19–24 文件内的跨节点引用，**无一条从高层指回低层**（例如 `BoundedCuts` 只引 OrderedReadings/RegularCuts/WidthDeadline；`ReadingLayers` 只引 BoundedCuts/RegularCuts/OrderedReadings/SuccessIndices；`CrossRowExclusion` 只引 BoundedCuts/OrderedReadings/ParentIntervals/ShortRows/WidthDeadline；`PredictionClosure` 只引 CrossRowExclusion/OrderedReadings/WidthDeadline/ParentIntervals；`SharpPrediction` 只引 OrderedReadings/PredictionClosure/ShortRows/WidthDeadline）。**无环。**

**与 v3 的差别**：v3（第 18 轮）的 12 项闭链在此仍然完整；v4 是在其上加 19 个新节点，并有 3 处“可能去掉”（NoMarkedBound、MarkedBounds、FixedTests）。“IndividualCones 不在闭链”是本批最大去冗余（它是 20 轮的一个完整独立侧支：锥底、共尾预测理想的限制，但 21–24 轮没有任何文件引它）。

### 2.4　“逐条依赖清单（含是否用选择）”

| 依赖步 | 出处 | 是否用选择 |
|---|---|---|
| $h_b$ 存在（反证 + 序数最小） | `GlobalCoverFailure:11–15` | 否（序数良序取最小；反设下“像族有界”使“全部像”成为集合） |
| 首代码 $c_g$、共同上界 $T$ | `HighTableEscape:9–13`、`HitGaps:13`、`ShortRows:11–13` | 否（对集合 $\mathcal G$ 作替代，序数上确界；取最小代码） |
| 两图延伸 $d,e$ 与 $L$ 跨给定界 | `AdaptiveCover:34–38` | 否（单个存在断言） |
| 稳定初始序数 $\sigma^*$ | `ConeEscape:33`、`OrbitLag:90` | 否（序数存在） |
| $\alpha(t)$ 的定义与最小性 | `GlobalCoverFailure:49` | 否（序数良序最小） |
| $M$ 内单射 $c:\beta^{<\omega}\to\beta$、$\theta_i$、$\rho_n$ | `MinimalEscape:9`、`FixedIndexProduct:30–32` | 否（$M$ 有可定义良序；序数的规范配对） |
| 两图见证 $s$ 的选取 | `GlobalCoverFailure:15`、`AdaptiveCover:32` | 否（从非空集合取一个，单次，不是族） |
| 共初列、最小可行 $a_\xi$ | `OrderedReadings:52`、`ShortRows:47` | 否（逐步取最小序数） |
| $i_\xi$ 递归 | `SuccessIndices:9–15` | 否（取最小 $i$；可行性靠 <$\nu$ 个需求）
| $\mathcal B$ 的良序与 $\mathcal U$ 递归 | `OrderedReadings:14–16` | 否（最小表达式代码；有限交性质递归） |
| $\mathcal L$ 的良序与序型 <$\kappa$ | `ShortRows:43–45` | 否（最小实现序数；$j(f)$ 论证无选择） |
| $M$ 内规范满射 $e_t:\rho\to t+1$ | `WidthDeadline:13` | 否（HOD 的规范良序；“规范”=least in M 的良序） |
| 闭无界集族、一致 OD 结构的最小见证 | `RegularCuts:51–57`、`BoundedCuts:48` | 否（域是序数 $\theta$ 或 $\sigma$，取“最小”见证；一致 OD 同公式展开） |
| 有限树 / $H_b(Z)$ | `PredictionClosure:42,54` | 否（有限树是集合；根标签是 $\sigma$ 的子集） |
| 所有可数规则列的共同结论 | `HitGaps:114` | 否（外部按给定列递归，逐步取最小起点；不合并成一条 OD 规则） |

**没有一步用 AC**；唯一像“选”的地方（每个截面的“取最小”）都由序数良序或 $\mathrm{HOD}$ 的可定义良序规范化。

### 2.5　X-8：`PredictionClosure` §3 (6) 的常界 $D_f$ 不需要在选图前纳入 $T$（绿灯核实）

原文 `PredictionClosure.md:68`：“若序型为 $\sigma$，取由固定序数参数和某个 $v\in V_h$ 定义的递增枚举 $f:\sigma\to A$。从 $q(f(t))$ 和 $v$ 读回 $q(t)$ 是固定的 OD 低输入运算。存在常界 $D_f$ 使 $R(t)\ge\min(D_f,R(f(t)))$ 对所有 $t$ 成立。”

**疑问（任务书 W.5）**：$A$ 的定义可能用到任意高的序数参数；“$D_f$”是否要在选两图之前就被统一纳入高度界 $T$？

**核实（绿）**：
1. 读回运算 $T_A$ 的输入是 $y=q(f(t))\in I$ 和低输入（$v\in V_h$ 经层化编码成 $t_0<h$，以及 $f$ 的定义所用的序数参数、$q$ 的逆编号），输出 $q(t)\in I$。它是**这部分参数的一阶 OD 偏函数**，形如 $I\times h\rightharpoonup I$，而 $\mathcal G_{21}$（`ShortRows:9–11`）正是**全部**这类 OD 偏函数；其首代码集合由**替代**于集合 $\mathcal G_{21}$ 得到共同上界 $T$，与参数值高低无关（代码通过填充使 ord 参数分量不超过代码；$T$ 已超过全部代码）。故 $T_A$ 的首代码 $<T$，由 `OrderedReadings` (3)（其 (3) 的常数即此表 $g$ 的界）得
   $$
   R(\text{输出}) \ge \min(C_{T_A},\, R(y),\, R(\text{低输入层号})),\qquad C_{T_A}\ \text{只依赖 }T_A\text{ 的代码}.
   $$
   取 $D_f:=r(b_{T_A})+1$（`OrderedReadings` (3) 的常数项）即可；低输入 $t<h$ 不进入极小式（`ShortRows` (2) 的写法）。**它不是选图前需要纳入 $T$ 的新对象**：$T$ 早就对所有此类代码取了上确界，而 $A$（以及它用到的序数参数）只决定“取哪张表”，不决定“界有多大”。
2. 唯一要保证的是该构造用到的是**同一个** $\mathcal G_{21}$ 与同一个 $T$：`OrderedReadings:5` 还另要求 $T>\sup_{x\in I}\pi(H+1,x)$，使填充常量可读；与本步无冲突（$T$ 是选图前的一次放大）。
3. 因而对任意单个 $A$ 的“存在常界 $D_f$”可**在选定两图之后**由 $A$ 的定义构造出来，无须提前把所有可能的序数参数纳入 $T$。*这与 `OrderedReadings:101` “$\nu,\sigma$ 可以依赖测试列、$\Phi$ 及 $\mathcal U$”的精神一致：逐 $A$ 的常数存在即可，不允许的是“对所有 $A$ 统一一个常数”。*

**建议（1 句）**：在 `PredictionClosure.md:68` 末补“（该读回表属 `ShortRows` §1 的 $\mathcal G_{21}$，其代码 $<T$，故 $D_f$ 可选为与 $T$ 无关的只依赖该代码的常数）”。

---

## 3　抽象接口独立性检验（高价值元评估）

### 3.1　把 22–24 轮真正用到的读数性质抽成公理

固定一个“读数结构” $\mathfrak S=(\sigma,I,\mathcal L,<,-,R,a,\mathcal O,M)$，其中 $\mathcal L$ 是全序、带保序的 $\mathbb Z$-平移（写 $B-n$），$R:I\to\mathcal L$ 是“读数”，$a=I\to I$（或 $\sigma\to\sigma$）是“步降”，$\mathcal O$ 是“可允许的 OD 运算类”，$M$ 是“HOD 族”，$\sigma$ 是“宽度”。第 22–24 轮实际使用的性质可归为：

> **(R1) 全序 + 无最小 + 非标准整数。** $\mathcal L$ 全序；每个 $R(x)$ 大于任意“标准整数” $n$；$R[I]$ 共初（$\forall z\in I\ \exists x\in I\;R(x)<R(z)$），无最小元。  
> 出处：`OrderedReadings:18`（“每个 $r(x)$ 大于任意标准整数”“$I$ 共初且无最小读数”）。

> **(R2) 步降一。** $\exists a$: $R(a(x))=R(x)-1$；实际历史 $r(u_n)=r(a)-n$ 等。  
> 出处：`OrderedReadings:20–30` 的 (1)(2)；`CrossRowExclusion` 的 (1)；`PredictionClosure` 的 $A(t)$ 公式。

> **(R3) OD 运算的读数下界。** 对每个固定 OD 表 $G$（输入为若干 $I$ ／$V_h$ 参数），$\exists C_G$: $G(\vec x)=y\Rightarrow R(y)\ge\min(C_G,R(x_i))$。  
> 出处：`OrderedReadings:35–38` 的 (3)；`ShortRows:21–25` 的 (2)。

> **(R4) OD 双射保读**（由 R3 对 $f,f^{-1}$ 各用一次）：存在 $D$，$R(x)<D$ 或 $R(f(x))<D$ 时 $R(f(x))=R(x)$。  
> 出处：`OrderedReadings:42–46`。

> **(R5) 共初/宽度二分。** $\sigma=\min\{|Y|^M:Y\in M,\;Y\subseteq I,\;Y\ \text{共初}\}$；$Y\in M\Rightarrow(Y\ \text{共初}\iff |Y|^M\ge\sigma)$；$h<\sigma\le\mu$；$\nu$=最小共初列长度（无限正则，$\omega\le\nu<\kappa$）；$\operatorname{cf}^V\sigma=\nu$。  
> 出处：`OrderedReadings:52–74`。

> **(R6) 无界 ⟺ 共初。** 在条件 $(\mathrm B)$ 下，对任意外部 $A\subseteq\sigma$：$A$ 无界 $\iff R[A]$ 共初；三条等价。  
> 出处：`WidthDeadline:19–25`；`BoundedCuts:9–17`。

> **(R7) 层结构。** $B_\xi=R(i_\xi)$ 严格下降共初；$X_\xi=\{t:R(t)>B_\xi\}=i_\xi$ 为“首次缺失”；$L_\xi=\{t:R(t)=B_\xi\}$；$i_\xi$ 严格增共尾。  
> 出处：`RegularCuts:7–10`；`SuccessIndices:9–24`；`ReadingLayers:8–11`。

> **(R8) 预测树的读数不等式。** 单次命中：$R(t)\ge\min(\{C\}\cup\{\min(C,R(s_j))-e_j\})$；树：$R(t_{\rm root})\ge D-b(T)$；闭包：$H_b(Z)$ 有共同下界（$b(T)\le b$ 的根标签）。  
> 出处：`PredictionClosure:22–58`。

> **(R9) 无界分支的初等子结构。** 若 $(\mathrm B)$ 失败，则对每个论域 $\sigma$ 的可数语言一致 OD 结构 $\mathfrak A$：$\exists\xi\ \forall\xi'\ge\xi\ \mathfrak A\restriction X_{\xi'}\prec\mathfrak A$；$X_{\xi'}$ 递增、$\sup X=\sigma$、$i_{\xi'}\notin X_{\xi'}$。  
> 出处：`BoundedCuts:40–50`。

> **(R10) 宽度/序型。** 对 $A\subseteq H_b(Z)$、$A\in\mathrm{OD}(V_h)$：$\operatorname{otp}(A)<\sigma$；以及 $W(\vec x)\ge\sigma$ 型下界。  
> 出处：`PredictionClosure:61–70`；`WidthDeadline:52–55`。

### 3.2　极简玩具模型：满足 (R1)–(R9) 的读数结构存在（(R10) 另加可满足）

**玩具 T1（纯序层）。** 取
\[
\sigma=I=\omega,\qquad \mathcal L=\omega+\mathbb Z,\qquad R(n)=B-n,
\]
其中 $B$ 是 $\omega+\mathbb Z$ 的 $\mathbb Z$-块中第 0 个元素（$\mathbb Z$-块整体在 $\omega$ 之上），$M=\mathcal P(\omega)$，$|Y|^M=|Y|$，$a(n)=n+1$（玩具里的 $M$ 只当作一组被选出的集合族与大小记号，**不**要求满足 ZF）。

**逐条核验：**
- (R1) $\mathcal L=\omega+\mathbb Z$ 是全序；$R(n)=B-n$ 大于任意**标准整数**（$\omega$-块的所有元素都小于 $\mathbb Z$-块）；$R[\omega]=\{B-n\}$ 共初、无最小。✓
- (R2) $a(n)=n+1$，$R(n+1)=B-n-1=R(n)-1$。✓
- (R5) 共初子集恰为无限子集；最小“$M$-大小”为 $\omega=\sigma$；$|Y|^M< \omega$（有限）⇒ 有最小读数；$\nu=\omega$（共初列必无界）；$\operatorname{cf}^V\omega=\omega$。✓
- (R6) $A\subseteq\omega$ 无界 $\iff A$ 无限 $\iff R[A]$ 共初；$X_\xi=\xi$ 有界，三条等价（此处 (B) 成立）。✓
- (R7) $i_\xi=\xi$，$B_\xi=R(\xi)=B-\xi$，$X_\xi=\xi$，$L_\xi=\{i_\xi\}$（层为单点集）；$i_\xi$ 严格增共尾。✓
- (R10) 在 T1 中需另行解释（见 §3.2 末与 T2 后的说明），不由 (R1)–(R9) 自动得出。
- (R3)(R4)(R8) 在 T1 中**不成立**（例见下）；若把 $\mathcal O$ 取空、或把“命中”规定为不发生，则 (R8) 可空虚成立，(R3)(R4) 对空类空真成立。

**T1 的失败示例（(R3) 的刚性）**：若取 $\mathcal O$ 为**全体** OD 运算，则 $g(n)=2n$ 在 $\mathcal O$；$R(g(n))=B-2n<R(n)-n$，故不存在常数 $C$ 使 $R(g(n))\ge\min(C,R(n))$ 对一切 $n$ 成立。所以 T1 **不**满足“含全部 OD 运算”的 (R3)。（证明：$R(0)-2n<R(0)-n$ 且 $\to-\infty$，取 $n$ 大即反。）

**玩具 T2（把 $\mathcal O$ 收成“层有界”类，让 (R3) 也为真）。** 同 T1 的 $\sigma,I,\mathcal L,R,M$，令
\[
\mathcal O_{\rm lev}=\{g:\omega^{<\omega}\to\omega:\ \exists c\ \forall x\ \ g(x)\le\max(c,x_1,\dots,x_k)\}.
\]
（$k=0$ 时理解为常数界。）则对 $g\in\mathcal O_{\rm lev}$，取 $C_g=B-c$：
\[
R(g(x))=B-g(x)\ \ge\ B-\max(c,x_1,\dots,x_k)
=\min\big(C_g,\ R(x_1),\dots,R(x_k)\big).
\]
又 $a(n)=n+1\notin\mathcal O_{\rm lev}$（这与真实体系一致：`ConeEscape:9` 明言“没有要求具体的 $\Phi$ 是 OD”，`OrderedReadings:101` 说 $\nu,\sigma$ 可依赖 $\Phi$；$\Phi$ 是由超滤子定义的非 OD 映射）；$\mathcal O_{\rm lev}$ 对复合封闭、含投影与常值；任意 $\mathcal O_{\rm lev}$-**双射**（甚至不需逆在 $\mathcal O_{\rm lev}$ 中）必最终恒等：$f(x)\le\max(c,x)$，故 $x\ge c$ 时 $f$ 把 $[0,x]$ 单射入自身、从而双射到 $[0,x]$，又 $f([0,x-1])=[0,x-1]$，故 $f(x)=x$（$x\ge c+1$）；于是 (R4) 成立；(R8) 由 (R3)+(R2) 的形式推演得到（`PredictionClosure:24–38` 的代数只用 (R3)、$R(t)\ge A(t)+1$ 与 $A(s)=\min(P_0,R(s)-1)$，在 T2 中只需把 $P_0$ 解释为某个读数即逐字成立）。

**结论**：(R1)–(R9)（作为“存在一个类 $\mathcal O$ 使其满足”的抽象公理）**可满足**，且把 (R10) 作为附加假设也可同时满足；因此**这组抽象读数公理本身不可能证明矛盾**。T2 满足：
- 全序、步降、无最小、非标准整数（R1–R2）；
- 对 $\mathcal O_{\rm lev}$ 的“OD 下界”（R3）与双射保读（R4）；
- 共初/宽度二分与 $\operatorname{cf}^V\sigma=\nu$（R5）；
- 无界⟺共初、三条 (B)（R6）；
- 层结构（R7）；
- 预测树/闭包不等式（R8）；
- (R9) 空真（(B) 成立，故其“失败分支”为空）；
- (R10) **不能**从 (R1)–(R9) 自动推出（在 T2 中可取 $H_b(Z)$ 有限而使其成立；这说明第 24 轮的 (6) 是一条**额外**信息，而不是读数公理的推论）。

**T2 与 T1 的差别，正是抽象公理“漏掉”的东西：** T2 的 $\mathcal O_{\rm lev}$ 不包含**快速增长但 OD 的运算**（$\pi$ 配对、$e_\beta:\rho\to\beta+1$ 的规范满射、$\alpha\mapsto\aleph_\alpha$、$x\mapsto 2x$、$x\mapsto x^2$ 等）。而第 22–24 轮的证明**必须**在这些运算上使用 (R3)：例如
- `ReadingLayers:15` 用 $\pi:\sigma^2\to\sigma$ 的**双射**且 $\pi(s,t)\ge s,t$（计数上它不可能“层有界”）；
- `WidthDeadline:13` 用 $e_t:\rho\to t+1$ 的规范满射；
- `RegularCuts:37` 用“计算 $\operatorname{cf}^M\theta_\xi$”“取首个共尾映射”；
- `SuccessIndices:66`、`SharpPrediction:61` 用“取规范的首个满射”。
这些都在真实体系里由 (R3) 提供下界（其可行**恰恰依赖于 $r$ 是超滤子商这一“粗”序，而不取决于 $x$ 的基数大小**）。抽象的公理没有约束 $\mathcal O$ 必须含这些运算、也不约束 $r$ 的“粗/细”结构，所以**偷懒的模型 T2 能满足公理却跑不了证明的下一步**。

### 3.3　一个不可满足的“强形式”与它说明的事

若把 (R2) 中的 $a$ 取成 $\sigma=\omega$ 上的**后继**，同时把 (R3) 的 $\mathcal O$ 取成**全体 OD 运算**（含 $g(n)=2n$），则 (R1)+(R2)+(R3) **矛盾**：
\[
R(n)=R(0)-n,\quad R(2n)=R(0)-2n<R(0)-n=R(n),\quad
R(2n)<\min(C,R(n))\ \text{对大的 }n,
\]
与 (R3) 冲突。

这说明：**真实体系里的“步降” $a$（即 $\Phi$）不能与序数后继混同，读数 $R$ 也不能是单射**。`OrderedReadings:101` 说“$\nu,\sigma$ 可以依赖测试列、$\Phi$ 及 $\mathcal U$，没有把它们当成由 $h$ 单独决定的 HOD 参数函数”，$\Phi$ 是由超滤子定义的、**非 OD** 的映射；而 $R$ 是 $\ell_i(x)$ 模 $\mathcal U$ 的**商**，同一读数可由多个 $x$ 实现（`OrderedReadings:52` 的“所有读数列……按最小实现序数”暗示非单射）。这一层“粗商”结构是抽象的纯序公理（R1–R10）没有刻画（也无法刻画）的。换句话说：

> **不可满足的是“把 $a$ 当作后继 + 把 $\mathcal O$ 当作全体可定义运算”的强形式；可满足的是抽出的抽象公理本身。真实体系介于两者之间——它把“全体 OD 运算”的 (R3) 与“非后继的、非 OD 的、非单射的”读数商结合在一起。这一组合正是 j 的信息。**

### 3.4　读数抽象漏掉的 $j:V\to V$ 原始信息（八条，逐条对应）

1. **读数的来源（超滤子商的粗结构）。** 真实 $r(x)=[\ell_i(x)]_{\mathcal U}$ 是“首个移动位置序列”模 $\mathcal U$ 的商序；$\mathcal L$ 是**非标准整数序**（有序阿贝尔群商），$r(x)$ 大于所有标准整数、无最小。抽象只保留了“全序+$\mathbb Z$-作用+共初”的序型；丢掉了“$r$ 是同一个 $\omega$-序列的商”和“$r$ 的粗商使快速增长 OD 运算不降读数”这条机制（见 3.2 末）。
2. **$\ell_i$ 是 $j$ 的迭代的极限。** $\ell_i(x)=L_{p_i}(\{x\})$，$p_i=Q_i\!\restriction\!V_R$，$Q_i=j^i(j\!\restriction\!V_\Gamma)$；尾固定性给 $\ell_i$ 的一致收敛（`FirstMovement:24–28`）。抽象里 $R$ 是任意函数，没有“$i$-序列的极限”结构，也没有随之而来的**一致尾界**（同一个 $N$ 对所有起点/所有调用；`WidthDeadline:39–45` 的关键）。
3. **$j$-不变性与 $j$ 的初等性。** 真实的 $\sigma,\mu,h,P,R$ 等是由 $h,\delta$ 一阶定义或被 $j$ 固定（`GlobalCoverFailure:53`“$j(\alpha(t))=\alpha(t)$”；`ShortRows:43–45` 用 $j(f)$ 与 $j$ 在 $\kappa$ 下与 $f$ 一致来证 $|\mathcal L|<\kappa$）。玩具里 $\sigma,\nu,\mu$ 是任意序数，不需要 $j$ 的固定性。
4. **HOD 的实体与宽度不变量。** $\sigma,\chi,\mu$ 是 HOD 基数；$P=I\cap\rho_h[\mathcal W^\infty]$；$\Lambda,W(\vec x),W(\vec z),\alpha(h)$ 与 HOD 的基数、$P$ 的“超滤子秩集”绑定；$\operatorname{cf}^V\sigma=\nu$、$\operatorname{cf}^V\chi=\nu$、$\operatorname{cf}^V\Lambda=\omega$ 等由 $M$ 的结构推出。抽象把 $M$ 当作任意“大／小”的划分；T2 取 $M=\mathcal P(\omega)$ 就够了。
5. **$\mathcal O$ 的“丰度”与具体运算。** 真实证明需要 $\mathcal O$ 包含 $\pi$、$e_\beta,e_t$、$\aleph_\alpha$、$\operatorname{cf}$、最小见证、$C(A)$ 枚举等，并且这些运算**都满足** (R3)。这是 $r$ 的粗商所保证的、也是 $j$ 的全部内容倒出来的地方。抽象公理（R3）不约束 $\mathcal O$ 的“大小／增长速度”，T2 用层有界类就满足。
6. **“$X_\xi\prec\mathfrak A$”的初等性根基。** `BoundedCuts` §3 的 $X_\xi\prec\mathfrak A$ 是把 (R3) 应用到 $\mathfrak A$ 的 Skolem 函数（最小见证）上得到；抽象只要 (R9) 作为公理，**不需要**说明它从哪里来，也不需要 $\mathfrak A$ 的“一致 OD 解释”。真实体系的这条性质由 $\sigma$ 之为 HOD 基数、$X_\xi$ 之为读数层、以及 $\mathrm{OD}$ 的闭包提供。
7. **量词/Tail 的统一性。** `SuccessIndices:28`、`WidthDeadline:39`、`RecordClubs:15`、`RegularCuts:16`、`BoundedCuts:43` 都是“$\exists\xi_0\forall\xi\ge\xi_0$”的统一尾界；其证明的共同来源是“同一个 $Q_i$ 固定全部有限参数”（尾固定性）+有限标记合并。抽象把这种统一性降为“存在一个 $\xi_0$”，未记录“同一个 $i$-极限”这一来源。
8. **$j$ 对 $\mathrm{OD}(V_h)$ 参数的限制与 $\operatorname{otp}A<\sigma$。** `PredictionClosure` (6) 之所以成立，是把 $A$ 的 OD 枚举 $f$ 的**定义参数**通过 $v\in V_h$ 与 $q$ 的读数下界（(R3)）压回；而 (R3) 对含**任意高序数参数**的 $f$ 也成立（因为 $\mathcal G$ 是集合、$T$ 是其首代码的替代上确界，见 X-8 的核实）。纯序公理没有“$V_h$ 参数可被吸收”、也没有“$\mathrm{otp}$ 由 $\sigma$ 控”的内容。

**补充（不是证明）**：T2 说明，若把第 22–24 轮的论证完全代数化为（R1–R10），则**这些公理有模型**；所以任何在 22–24 轮框架内推出矛盾的尝试，都必须额外用上上述八条中的至少一条——而它们全部来自 $j$（超滤子、$j$ 的迭代/初等性/固定性、HOD）。**这为“是否需要让 GPT 跳出读数框架”提供了一点硬证据**：要么补上新的 $j$-信息（如 $j$ 对 $\Phi$、对 $\mathcal O$ 的约束，或把 $W,\Lambda,\sigma$ 的 HOD-基数论再推进一格），要么换一套能同时看到“读数商”与“$\mathrm{OD}$ 类的丰度”的语言；单靠读数公理的组合不会自动闭合。

---

## 4　是否建议向 Gemini 申请升级汇报给 GPT

**建议：申请“常规（非紧急）升级”，不建议为此刻中断第 27 轮。**

理由：
1. 本子任务范围 **0 红灯**；本批汇总尚未生成，未见“须立即上报”的实质漏洞证据。
2. 但有**两类信息值得在下一批简报中随附**（非打断式）：
   - **高度阶梯补丁（3 条，1 句级）**：X-Y2（$\Gamma$ 的统一拉高）、X-Y1（`HitGaps` §1 的 $L>\sigma^*$）、X-Y3（`Marginal` 的有限元组形式）。这三条都只加一行，不影响结论；但对第 25–27 轮的“引文准确性”有直接影响（第 25–27 轮若继续引用 `HitGaps`/`ShortRows`/`FirstMovement` 的上尾结构，应与这些补丁同步）。
   - **读数抽象的玩具模型结论**：抽出的（R1–R10）有模型（T2），故读数框架本身不足以闭合；后续若继续读读法，需额外显式利用 $j$ 的特定信息（八条之一）。这条可作为“路线评估”的参考，而非缺陷报告。
3. 若 Gemini 决定升级，建议用“随批附材料”的方式：附 §1.1 总表、§1.3 传播表、§2.3 的 v4 闭链与 §3.2–3.4 的玩具模型要点；不要求 GPT 停下正在运行的轮次。

---

## 5　自检声明

- **只读主线**：本报告未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 的任何文件；唯一写入是 `work/ds_X_round19_24_cross_check.md`。
- **未碰第 25–27 轮**：未读 `RestartRanks`、`TreeReplay`、`SeedDecoder`、`IntegerDelay`、`FiniteDelays`、`ExpandedDecoder`、`ExactRecovery`、`WaitingCount`、`JointClock`、`JointProjection`、`AuxiliaryDepth`、`RelativeEscape` 及第 27 轮在写文件；本报告引用的最晚文件为第 24 轮的 `SharpPrediction.md`。
- **未新建或修改任何 Lean 文件**。
- **未读 `work/gpt_log/`**：未打开其任何文件、未引用；仅一次面向全仓的 `grep` 返回尾部误含两行，已按文首披露并说明未使用其内容。
- **未对 $\mathsf{ZF}(j)$ 作越界断言**：本报告不证明 $\mathsf{ZF}(j)$ 不一致，也不证明其一致；所有“成立”均指“在已接受上游前提下的条件纸面推导”。玩具模型是对**抽出的抽象公理**的模型（不是 $\mathsf{ZF}(j)$ 的模型，也不是对真实体系的相容性断言）。
- **任务板**：已 `team_task_get task-29` → `claim`（revision 2）→ 完成本报告后 `complete`。

---

## 附：本报告用到的关键行号索引（便于复核）

- 高度：`HighTableEscape.md:9–15,37,43,55,65,73,82`；`GlobalCoverFailure.md:11–17,21,34,49–60`；`HitGaps.md:9–15,37,49,86,114`；`OrbitLag.md:88–90`；`ShortRows.md:9–13,43–47,60,113–123`；`OrderedReadings.md:5,14–16,52–74,80–99`。
- 读数/标签：`OrderedReadings.md:18,22,30,35–38,42–46,52–74`；`SuccessIndices.md:9–24,28–42,50–60,66–74`；`RecordClubs.md:11–19,25–37,41–52`；`ParentIntervals.md:9–13,17–24,30–46`。
- 正则/边界：`RegularCuts.md:7–10,14–19,27–37,41–54,62–67,82–88`；`WidthDeadline.md:9–25,35–45,52–65,69–81,85–97`；`BoundedCuts.md:9–17,21–36,40–50,54–62`。
- 24 轮：`ReadingLayers.md:11–27,33–45,51–57`；`CrossRowExclusion.md:5–9,20–30,36–42,46–52,56–58`；`PredictionClosure.md:9–12,22–38,42–50,54–70,74–82`；`SharpPrediction.md:5,13–38,42–49,53–77,81–100`。
- 底座：`RightMap.md:11–16,25–29,33–46,69–88,113–125`；`OrbitCover.md:19–25,44–59`；`FixedRanks.md:22–30,70–83,101–117`；`AdaptiveCover.md:26–38`；`SeedClosure.md:9–29,37–41`；`ConeEscape.md:26–33`；`NoMarkedBound.md:9–22`；`MarkedBounds.md:86–97`；`TestChain.md:116–122`；`LimitOrder.md:59–70`；`Marginal.md:7–29`。
