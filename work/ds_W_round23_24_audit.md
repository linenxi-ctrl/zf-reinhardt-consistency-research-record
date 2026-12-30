# ds_W 第 23–24 轮逐行深审（7 篇：RegularCuts / WidthDeadline / BoundedCuts / ReadingLayers / CrossRowExclusion / PredictionClosure / SharpPrediction）

子代理 W（ds-w-round23-24）　2026-12-28　依据 `work/25_deepseek_round4_tasks.md` §二.W

---

## 0　开工说明（skill 检查、纪律、任务板）

- **skill 目录检查**：已核对本会话 `<available_skills>`（DSH 相关的 `dsh-doc`、Windows 沙箱 ACL 诊断、`office*`、`kiat-hoi4-*` 一组、`game-client-to-server-reverse`、`minimax-h3-local-pipeline`、`nms-base-build`、`ppt-master` 等）。**无任何一项匹配集合论 / 形式化审计 / 数学证明核查**，故未加载 skill；本次审计以纸面数学逻辑、shell 查询为主，无专用 MCP/CLI 可匹配，已在报告中注明此缺口。
- **任务板**：`team_task_get(task-28)` 读到 revision 1（pending）；claim 因 revision 竞争返回 stale（现 revision=2，owner=ds-w-round23-24，status=in_progress）。完成后以 revision=2 执行 `complete`。
- **只读纪律**：本次只写 `work/ds_W_round23_24_audit.md`；未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 的任何文件；未新建或修改任何 Lean 文件；**未读 `work/gpt_log/`**；未触碰第 25、26、27 轮任何文件（RestartRanks、TreeReplay、SeedDecoder、IntegerDelay、FiniteDelays、ExpandedDecoder、ExactRecovery、WaitingCount、JointClock、JointProjection、AuxiliaryDepth、RelativeEscape 及第 27 轮文件一律未读未引）。
- **已读材料**：7 篇目标文件全文；`work/25_deepseek_round4_tasks.md`；`work/24_deepseek_round3_summary.md`；上游对照：`OrderedReadings.md`（全文）、`SuccessIndices.md`、`RecordClubs.md`、`ParentIntervals.md`、`ShortRows.md`、`ActualWidths.md`、`MinimalEscape.md`、`FirstMovement.md`（全文）、`HitGaps.md`（全文）、`RightMap.md` §4–§5；另查 `STATUS.md` 第 58–61 行确认第 23 轮公开表述与正文一致。
- **不宣称**：本报告不宣称 $\mathsf{ZF}(j)$ 被证伪，也不宣称其相容；所有判定都是"在已接受上游前提下的条件纸面推导"层面的。

---

## 1　总结论

### 1.1　红黄绿总表

| # | 文件（本轮） | 红 | 黄 | 总评 |
|---|---|---:|---:|---|
| 23-1 | `01_主线/RegularCuts.md` | 0 | 3（W-Y1～W-Y3，均低） | 逐行无实质漏洞；两处"首个更大成员"与正则性证明、闭无界/结构尾段、奇异反向避开全部成立；三处措辞/引用级补句 |
| 23-2 | `01_主线/WidthDeadline.md` | 0 | 1（W-Y4，字面错位） | 量词次序 $\forall G\exists N_G\forall a\,\forall n\ge N_G$ 成立（$N_G$ 由 $a=h$ 与 $G$ 定，不依赖 $a$）；$|P|^{\mathrm{HOD}}=(h^+)^{\mathrm{HOD}}$ 的整链成立 |
| 23-3 | `01_主线/BoundedCuts.md` | 0 | 2（W-Y5、W-Y6，低） | 条件 (B) 三等价且与 $q$ 无关；无界分支的初等子结构构造在序数良序 $\sigma$ 上取最小见证、无 AC；可数语言一次封闭；§4 推论成立 |
| 24-1 | `01_主线/ReadingLayers.md` | 0 | 0 | 等读数层的四条性质、大集无界交、少于 $\sigma$ 项一致族共享尾界全部成立 |
| 24-2 | `01_主线/CrossRowExclusion.md` | 0 | 0 | 两批标签（$L_\xi$ 本行、$X_\xi$ 辅助）最多多读一步的晚层排除成立 |
| 24-3 | `01_主线/PredictionClosure.md` | 0 | 1（W-Y7，防御性补句） | 式 (1)–(3) 代数放缩无 ±1 差错；式 (4) 树归纳成立；**§3 式 (6) 深挖后判绿**（关键：$T$ 覆盖"全体 OD 偏函数（作为集合）"的首代码，$D_f$ 无须预先统一） |
| 24-4 | `01_主线/SharpPrediction.md` | 0 | 2（W-Y8、W-Y9，中/低） | §1 的真实见证 $F(s)=q^{-1}(a(s))$ 与单条 $G_*$（$k=0,m=1$）最小代价恰为 $b$ 的每一步成立；§3–4 的 $d_s(t)\le c_s(t)\le d_s(t)+1$ 成立（补一句读数序离散性） |

**合计：0 条红灯，9 条黄灯（W-Y1…W-Y9，全为补句/引用/措辞级，无一条动摇任何定理的结论）。**

### 1.2　五个焦点问题的判决（摘要）

| 焦点 | 判定 | 依据（本文 §2 的对应小节） |
|---|---|---|
| `WidthDeadline` 量词次序 | **绿**：$\forall G\,\exists N_G\,\forall a\,\forall n\ge N_G$，$N_G$ 只依赖 $G$ 与固定 $a=h$，不依赖 $a'$ | §2.2、§3.1 |
| $|P|^{\mathrm{HOD}}=(h^+)^{\mathrm{HOD}}\Rightarrow$ 统一时限 | **绿**：7 步链闭合 | §2.2、§3.4 |
| `BoundedCuts` (B) 三等价/编号无关；最小见证无 AC | **绿** | §2.3、§3.3 |
| `PredictionClosure` 式 (1)–(3) 代数、式 (4) 归纳、**§3 式 (6)** | **绿**（式 (6) 的"无需提前统一序数参数"成立） | §2.6、§3.2 |
| `SharpPrediction` §1 与 §§3–4 锐性天花板 | **绿**（两处补句） | §2.7 |

---

## 2　逐篇深审

### 2.1　`01_主线/RegularCuts.md`

**设置（L5）**：固定同一对图、$M=\mathrm{HOD}$、$h<\sigma\le\mu$、$M$ 中单射 $q:\sigma\to P$，$R(t)=r(q(t))$，$B_\xi=R(i_\xi)$，$X_\xi=\{t<\sigma:R(t)>B_\xi\}$。L10 承接 `SuccessIndices` §1：$i_\xi$ 是 $X_\xi$ 首个缺失的序号（$i_\xi\subseteq X_\xi$、$i_\xi\notin X_\xi$），$X_\xi$ 递增并为 $\sigma$。

#### ② 精确命题与量词

- **(1)（L14–18）**：对 **每个固定的** OD 偏函数 $F:\sigma^{<\omega}\times V_h\rightharpoonup\sigma$
  $$
  \exists\xi_F<\nu\ \forall\xi\in[\xi_F,\nu)\qquad F[X_\xi^{<\omega}\times V_h]\subseteq X_\xi .
  $$
  注意辖域是 $X_\xi^{<\omega}$（不是 $i_\xi^{<\omega}$）。量词为 $\forall F\exists\xi_F\forall\xi\ge\xi_F$；**不是** $\exists\xi_F\forall F$。
- **(2)（L27–33）**：$\theta_\xi=\min(\{\sigma\}\cup\{t\in X_\xi:t>i_\xi\})$，总有 $i_\xi<\theta_\xi\le\sigma$ 且 $X_\xi\cap\theta_\xi=i_\xi$。结论：充分晚行 $\theta_\xi$ 是 $M$ 中正则基数；若 $\sigma$ 在 $M$ 中奇异，则充分晚 $\theta_\xi<\sigma$ 而 $\{\theta_\xi\}$ 共尾于 $\sigma$。
- **(3)（L41–48）**：对**按 $\theta\le\sigma$ 一致 OD 给出的**任意族 $f_\theta:\theta^{<\omega}\times V_h\rightharpoonup\theta$：$\exists\xi\forall\xi\ge\xi\;f_{\theta_\xi}[i_\xi^{<\omega}\times V_h]\subseteq i_\xi$。
- **(4)（L51–54）**：对一致 OD 的闭无界集族 $C_\theta\subseteq\theta$（$\theta$ 遍历 $M$ 中不超过 $\sigma$ 的无穷正则基数）：$\exists\xi_C\forall\xi\ge\xi_C\; i_\xi\in\operatorname{acc}(C_{\theta_\xi})\subseteq C_{\theta_\xi}$。同段 L56–60：一致 OD 的结构族 $\mathfrak A_{\theta_\xi}\!\upharpoonright i_\xi\prec\mathfrak A_{\theta_\xi}$ 在尾段成立。
- **(5)（L62–67）**：$\sigma$ 在 $M$ 中奇异、$\gamma=\operatorname{cf}^M\sigma<\sigma$、$c:\gamma\to\sigma$ 在 $M$ 中严格递增连续共尾 $\Rightarrow$ $\exists\xi\forall\xi\ge\xi$：$\operatorname{ran}c\subseteq X_\xi$ 且 $[i_\xi,\theta_\xi)\cap\operatorname{ran}c=\varnothing$；并且每个固定 $Y\in M$、$|Y|^M<\sigma$ 最终 $\subseteq X_\xi$。
- **(6)（L71–78）**：二分：若 $i_\xi$ 非 $M$-基数，令 $\rho=|i_\xi|^M$ 则 $\theta_\xi=(\rho^+)^M$；若 $i_\xi$ 是 $M$-基数，则 $\theta_\xi$ 是 $M$ 正则极限基数且 $i_\xi=\aleph_{i_\xi}^M$；$\theta_\xi$ 正则极限时 $i_\xi$ 还是 $M$ 中底下阿列夫不动点的极限点。
- **(7)（L82–88）**：$\sigma$ 奇异时取 $k_\xi=\min\{k:c(k)>i_\xi\}$，则 $k_\xi$ 是后继、非降且共尾于 $\gamma$，可沿行号递归抽长 $\nu$ 的共尾子列使下标严格增；并为 `FixedIndexProduct` 提供"来自实际首种子标签的界"。

#### 逐行核对（最容易出错的三处）

1. **(1) 是否允许 $t>i_\xi$ 作输入？—— 是，这正是 (1) 的全部力量。**
   L14–17 的辖域是 $X_\xi^{<\omega}\times V_h$（任意 $t\in X_\xi$，不限 $t<i_\xi$），并在 L21 明言："关键在于允许任一 $t\in X_\xi$ 作输入，哪怕 $t>i_\xi$。还可在固定 OD 公式里用 $\sigma$ 作常元。"
   在 (2) 的证明里这一点被实际用到两次：把 $\theta_\xi$（$>i_\xi$）自身当输入求前驱/$\operatorname{cf}^M$，以及求 $f_\theta$ 的值。若不是任意 $t\in X_\xi$ 可作输入，(2) 立刻失效。**核对通过。**
   另核对：L19 "逐层将输出递增编号…封闭性使每层位置低于 $h$" 的 $V_h$ 分层编码与 `ShortRows` §1/L24 的同一套手法一致（$h$ 封闭）；L21 末"对一张按低序号一致给出的表族只需取一个行号界。下文凡用一组固定的有限多个操作，都先把行号界取最大"——有限个 $F$ 的 $\xi_F$ 取最大，正确。
2. **$\theta_\xi$ 正则性证明的两种情形（$\theta_\xi<\sigma$ 与 $\theta_\xi=\sigma$）。**
   L35："$\theta_\xi<\sigma$ 时它自身在 $X_\xi$，等于 $\sigma$ 时使用固定常元。因此下列依赖 $\theta_\xi$ 的运算都能用 (1)，可用一个低位标签区分两种情形。"
   - 后继情形：由 (1)（前驱运算，适用 $X_\xi$ 输入）得 $\delta=\theta_\xi-1\in X_\xi$；$\delta<\theta_\xi$ 故 $\delta\in X_\xi\cap\theta_\xi=i_\xi$，即 $\delta<i_\xi$；但 $\theta_\xi>i_\xi$ 且 $\theta_\xi=\delta+1$，故 $i_\xi<\delta+1\le i_\xi$，矛盾。$\theta_\xi=\sigma$ 时前驱用常元 $\sigma$ 代入同一运算，结论相同。**（文字表述有误，见 W-Y1：原文说"得到 … 一个不小于 $i_\xi$ 的点"，实际得到的是 $\delta<i_\xi$，再走一步才矛盾。）**
   - 极限后取 $\gamma=\operatorname{cf}^M\theta_\xi<\theta_\xi$：L37 "计算该共尾度是一个统一 OD 运算，故 $\gamma\in X_\xi\cap\theta_\xi$，即 $\gamma<i_\xi$。在 $M$ 中取规范的首个共尾映射 $f:\gamma\to\theta_\xi$。对每个 $\alpha<\gamma$，有 $\alpha<i_\xi$，沿统一的查值运算由 (1) 得 $f(\alpha)\in X_\xi\cap\theta_\xi$。于是全值域被 $i_\xi<\theta_\xi$ 所界，矛盾。"
     - 核对 $\gamma\in X_\xi$：$\operatorname{cf}^M$ 是固定 OD 偏函数，$\theta_\xi\in X_\xi$（或常元）；(1) 出 $\gamma\in X_\xi$。又 $\gamma<\theta_\xi$，故 $\gamma\in X_\xi\cap\theta_\xi=i_\xi$。
     - 核对 $\alpha\in X_\xi$：$\alpha<\gamma<i_\xi$ 且 $i_\xi\subseteq X_\xi$。
     - 核对"统一查值"：$f_\theta$ 由 $M$ 中的规范选择（$M=\mathrm{HOD}\models\mathsf{AC}$，取首共尾映射）得到，其依赖 $\theta$ 是 OD 一致的，故 (1) 适用；得 $f(\alpha)\in X_\xi\cap\theta_\xi=i_\xi$ 对一切 $\alpha<\gamma$ ⇒ $f$ 的值域 $\subseteq i_\xi$，但 $f$ 共尾于 $\theta_\xi>i_\xi$，矛盾。
     - "由 $\operatorname{cf}^M\theta_\xi=\theta_\xi$ 也就得到初始性"（L37）——在 $M$ 中用到 $M\models\mathsf{AC}$ 的标准事实：若 $\theta$ 非基数，$|\theta|^M=\rho<\theta$ 给满射 $\rho\to\theta$，于是 $\operatorname{cf}^M\theta\le\rho<\theta$。**文字缺一句说明（W-Y2）。**
   - $\sigma$ 奇异时："正则性排除等号，共尾性由 $i_\xi<\theta_\xi$ 即得"（L37 末）。**核对无误。**
3. **(3)(4) 与"一致 OD"在 ZF 下是否需要额外定义性条件？—— 不需要，但条件必须按"单一公式 + 固定参数"理解。**
   - (3) 的族是**单个** OD 公式（带固定参数）在各 $\theta\le\sigma$ 上的统一解释：这样"取下一个 $C_\theta$ 元素""取最小见证"都是**一个** OD 偏函数，才能一次用 (1) 得到单一 $\xi$。若只给"每个 $\theta$ 各自有某张 OD 定义"（没有统一公式），则 $\{\xi_\theta\}$ 没有共同的 $\xi$ 可控——此时结论不成立。文中 L51 明写"一致 OD"，L56 写"一致 OD 的结构族"，用法正确。
   - ZF 下不需要选择：$\theta\le\sigma$ 的指标集是序数集（有典序），族由替换存在（公式给集合）；取 $\xi$ 时用"存在最小 $\xi$"（序数良序）即可。
   - "给定集合的闭性和无界性在 $M,V$ 间绝对"（L56）：对 $C_\theta\subseteq\theta$ 且 $\theta$ 为序数，这是关于集合的 $\Delta_0$ 事实，在传递类 $M$ 中绝对。**核对通过。**
   - L56–60 的结构部分：可数语言固定编号，把"最小见证"和"函数符号"合成一表；用 (3) 的 $i_\xi$ 版本得 Tarski–Vaught 判据。见 §2.3 中同型论证的细节（这里只需注意 L60 的"这里运用集合满足关系，无需关于全宇宙的真值谓词"——只需 $V$ 中的集合满足关系，对 $\mathfrak A$ 是集合结构而言完全合法）。
   - 顺带核对 (4) 的"$\exists\xi_C$ 对所有 $\theta$ 的族一次给出"：$C_\theta$ 的指标 $\theta$ 是固定族，$\xi$ 不依赖 $\theta$，因为"下一个 $C_\theta$ 元素"已是一个统一函数 $(\theta,\alpha)\mapsto\dots$。**通过。**

4. **(5) 奇异情形"反向避开"推导核对。**
   - L62–66：$c:\gamma\to\sigma$ 连续严格递增共尾、$\gamma=\operatorname{cf}^M\sigma<\sigma$、$c\in M$。充分晚 $\gamma<i_\xi$（$i_\xi$ 共尾于 $\sigma$）。$\gamma\subseteq i_\xi\subseteq X_\xi$，对函数 $c$（视为 $\sigma$ 上偏函数，值域 $\sigma$）用 (1)：$\operatorname{ran}c\subseteq X_\xi$。⇒ $i_\xi\notin\operatorname{ran}c$（$i_\xi\notin X_\xi$）；又 $\theta_\xi$ 是 $>i_\xi$ 的首个 $X_\xi$ 成员，故 $[i_\xi,\theta_\xi)\cap\operatorname{ran}c=\varnothing$（若 $c(\alpha)>i_\xi$ 且 $c(\alpha)\in X_\xi$ 则 $c(\alpha)\ge\theta_\xi$）。**通过。**
   - "一般地，每个固定的 $M$ 中大小小于 $\sigma$ 的 $Y\subseteq\sigma$ 都最终包含于 $X_\xi$，由其 $M$ 枚举得到"：取 $M$ 中枚举 $e:\mu\to Y$，$\mu<\sigma$；最终 $\mu<i_\xi$ 且 $\mu\subseteq X_\xi$，对 $e$ 用 (1) 得 $e[\mu]\subseteq X_\xi$。**通过。**
   - L67 "上一轮对极限基数的保留在奇异分支上有了明确的反向结论"：对照 `RecordClubs.md:60` 的"尚不能将 (3) 对固定 $\sigma$ 的断言无条件推广到 HOD 极限基数"——这里对奇异 $\sigma$ 给出的是反向（避开），不冲突。**通过。**

5. **§4 的二分类核对（L71–78）。**
   - $\theta_\xi=(\rho^+)^M$ 时 $\rho$ 由 $\theta_\xi$ 一致算出（$M$ 中"前驱基数"是 OD 函子），(1) 给 $\rho\in X_\xi$；$\rho<\theta_\xi$ 故 $\rho\in X_\xi\cap\theta_\xi=i_\xi$，即 $\rho<i_\xi<(\rho^+)^M$。**通过。**
   - 若 $\theta_\xi$ 是极限基数而 $\rho=|i_\xi|^M<i_\xi$：$\rho<i_\xi\Rightarrow\rho\in i_\xi\subseteq X_\xi$；对"后继基数"运算用 (1)：$(\rho^+)^M\in X_\xi$ 且 $(\rho^+)^M<\theta_\xi$（$\theta_\xi$ 极限基数），于是 $(\rho^+)^M\in X_\xi\cap\theta_\xi=i_\xi$，即 $(\rho^+)^M<i_\xi$；但 $\rho=|i_\xi|^M$ 给 $i_\xi<(\rho^+)^M$，矛盾。**通过。**
   - "若 $\theta_\xi$ 是 $M$ 中正则极限基数…阿列夫不动点组成闭无界集…（4）得 $i_\xi$ 本身还是这批不动点的极限"（L78）：阿列夫函数 $(\aleph_\alpha)_{\alpha<\theta}$ 的闭无界性在 $M$ 中（$M\models$AC）成立；反复取 aleph 与可数上确界可越过任意起点——可数上确界用 $\theta$ 正则（>ω）闭合。**通过。** 注：此处的"可数上确界"步骤只用到 $\operatorname{cf}^M\theta\ge\omega$，不涉及外部 $\operatorname{cf}^V$。

6. **§5 的实际坐标（L82–88）。**
   - $k_\xi$ 为 $c(k_\xi)>i_\xi$ 的最小下标：存在（$c$ 共尾）；若 $k_\xi$ 极限，$c(k_\xi)=\sup_{\alpha<k_\xi}c(\alpha)\le i_\xi$ 与 $c(k_\xi)>i_\xi$ 矛盾 ⇒ $k_\xi$ 后继。$c(k_\xi-1)\le i_\xi$（最小性）且 $c(k_\xi-1)\in \operatorname{ran}c\subseteq X_\xi$、$i_\xi\notin X_\xi$ ⇒ $c(k_\xi-1)<i_\xi$。又 $c(k_\xi)\in X_\xi$、$c(k_\xi)>i_\xi$ ⇒ $\theta_\xi\le c(k_\xi)$。故 $c(k_\xi-1)<i_\xi<\theta_\xi\le c(k_\xi)$。**通过。**
   - "可沿行号递归抽取长 $\nu$ 的共尾子列…可行性用 $\operatorname{cf}^V\gamma=\operatorname{cf}^V\sigma=\nu$ 和 $\nu$ 正则"（L86）：$\operatorname{cf}^V\gamma=\operatorname{cf}^V\sigma$ 是 `ShortRows` §6（L123 同型："沿 $M$ 中严格递增共尾映射双向比较"）的引理：$\sigma$ 在 $M$ 奇异、$c:\gamma\to\sigma$ 是 $M$ 中的严格增共尾映射，外部任取共尾列长 $\operatorname{cf}^V\sigma$，沿 $c^{-1}$ 得 $\gamma$ 的共尾子列 ⇒ $\operatorname{cf}^V\gamma\le\operatorname{cf}^V\sigma$，反向由 $c$ 直接得。**这里只写了结论，没引出处（W-Y3）。** 递归第 $\alpha$ 步（$\alpha<\nu$）：此前取了 $\alpha$ 个下标（$\sup<\gamma$ 因 $\operatorname{cf}^V\gamma=\nu>\alpha$），要求新下标越过它并使行号足够大（$i_\xi$ 共尾于 $\sigma$ ⇒ 存在）。**无选择（用最小可行序数/最小行号）。通过。**
   - L88 "任一固定 OD 规则用有限个早行标签、早行的 $\theta$、本行的 $\theta$ 和低输入算出的序数，只要低于本行的 $\theta$，在充分晚行就严格低于本行的 $i$"：需在抽取子列时额外要求 $i_\xi$ 大于此前的有限个 $\theta_\eta$（每步只有 $<\nu$ 个条件，用 $\operatorname{cf}^V\sigma=\nu$ 的共尾性可满足），与 L86 的同一机制。**通过。**
   - L88 末"未声称这些正则基数坐标的整列属于 HOD"、L90"仍缺的反向…不能将其直接拼成矛盾"：诚实，与 `RecordClubs` §4 的开放表述一致。**通过。**

#### 判定

**RegularCuts：0 红灯。** 三处黄灯（W-Y1 措辞相反、W-Y2 缺 AC 一句、W-Y3 缺引出处），全部"补句级"，不改结论。

---

### 2.2　`01_主线/WidthDeadline.md`（重点：量词次序）

**设置（L5）**：$\sigma=(\rho^+)^M$，$M=\mathrm{HOD}$，$\mu=|P|^M$；除最后两节外不要求 $\mu=\sigma$；同一对加强高度的图与同一 $\Phi$；固定 $M$ 中单射 $q:\sigma\to P$，$R(t)=r(q(t))$，$z_n=\Phi^n(h)$。

#### 精确命题与量词

- **(1)（L9–11）**：$\exists d<\sigma\ \forall t\in[d,\sigma)\ \forall s\le t:\ R(s)\ge R(t)$。
- **(2)（L19–23）**：对**任意外部** $A\subseteq\sigma$：$A$ 在 $\sigma$ 无界 $\iff\{R(t):t\in A\}$ 共初。
- **(3)（L31）**：对固定 OD 的 $g$（$g:\sigma\to\sigma$），充分大 $t$ 使 $f(t)>g(s)$ 对**全部** $s\le t$。
- **§2（L37–39）**：若 $a\in I$ 满足
  $$\tag{3}\{r(a)-m:m<\omega\}\ \text{共初},$$
  则对每条允许读本行超滤子前缀和低输入的 OD 规则 $G$，**存在 $N_G$**，使同一对图上**全部**满足 $r(a')\le r(a)$ 的实际首秩 $a'$，在 $n\ge N_G$ 时不会被 $G$ 猜中**当前或未来右秩**，也不会被猜中**下一或更晚父秩**。
  - 证明 L43–45 关键式：一次命中必有
    $$r(a')-n-1\ \ge\ \min(D_G,\ r(a')-n).$$
    左边严格小于第二个候选，故命中要求 $D_G\le r(a')-n-1$。取 $N_G$ 使 $r(a)-N_G<D_G$。"表与 $N_G$ 都不依赖 $a'$。"
  - L45 末："若 $a=h$ 满足 (3)，由[首次移动位置 §1](FirstMovement.md)的共同下界关系 $r(a')\le r(h)$，便涵盖所有实际首秩。"
- **(4)（L49–56）** 箱式：
  $$\operatorname{cf}^M W(\vec x)=\sigma\ \Longrightarrow\ \{r(x)-n:n<\omega\}\ \text{共初}\ \Longrightarrow\ W(\vec x)\ge\sigma .$$
  这里 $W(\vec x)$ 是覆盖 $\langle\Phi^n(x):n<\omega\rangle$ 的最小 $M$-基数（覆盖集 $\subseteq I$）。两条箭头的前提不同（第一条在 $\operatorname{cf}^M W=\sigma$ 下证；第二条无条件）。
- **(5)（L69–77）**：再设 $\mu=\sigma$，则
  $$W(\vec x)=\sigma\ \Longleftrightarrow\ \{r(x)-n\}\ \text{共初}\ \Longleftrightarrow\ \sup_{n\ge1}p^{-1}(\Phi^n(x))=\sigma .$$
- **§5（L85–95）**：$\alpha(h)\le W(\vec z)\le\mu$；若 $\alpha(h)=\mu$ 则 (5) 对 $h$ 成立；特别地，仅假设
  $$\tag{L91}|P|^M=(h^+)^M$$
  就有 $h<\sigma\le\mu=(h^+)^M$ 且 $h<W(\vec z)\le\mu$，"此时所有起点同时满足 §2 的结论"；L95 的反向与范围声明。

#### 逐行核对：量词次序（本任务重点）

**要证的最终形状**（与 `BoundedCuts.md:33–34` 的箱式一致）：
$$
\forall G\in\mathrm{OD}\ \exists N_G\ \forall a\ \forall n\ge N_G\quad
\text{第 }n\text{ 步无未来命中},
$$
其中 $a$ 遍历同一对图的实际起点（$a$ 此处是"被预测的历史起点"，不是 $N_G$ 的依赖参数）。

**逐字追踪 $N_G$ 的依赖**（`WidthDeadline.md:45`）：
> "取 $N_G$ 使 $r(a)-N_G<D_G$ 即可。表与 $N_G$ 都不依赖 $a'$。若 $a=h$ 满足 (3)，由[首次移动位置 §1](FirstMovement.md)的共同下界关系 $r(a')\le r(h)$，便涵盖所有实际首秩。"

- 这里的 $a$ 是 §2 假设 (3) 中的那个参数，**在应用中固定成 $a=h$**（一个固定的、依赖 $\Phi$ 与固定两图的序数，不依赖被检验的 $a'$）。
- $D_G$ 来自 $G$ 的固定化简表（L41 的"记常界为 $D_G$"），只依赖 $G$ 与固定见证。
- 所以 $N_G$ 依赖 $G$ 与 $h$；**不依赖 $a'$**。
- $a'$ 的范围：$r(a')\le r(a)$；当 $a=h$ 时，`FirstMovement.md:20` 的 $L_p(A)\le L_p(h)$ 给出读数层面的 $r(a')\le r(h)$（`FirstMovement` §1 的共同下界关系；`ShortRows` §1 (3) 的同型论证）。于是 $a'$ 遍历**全部实际首秩**。
- 核对符号方向：命中给出 $D_G\le r(a')-n-1$；又 $r(a')\le r(a)$，故 $D_G\le r(a')-n-1\le r(a)-n-1\le r(a)-N_G-1$。而 $r(a)-N_G<D_G$ ⇒ $r(a)-N_G-1<D_G$。矛盾。第 43 行的"左侧严格小于第二个候选"指 $r(a')-n-1<r(a')-n$（整数平移的严格序），故 $\min(D_G,r(a')-n)$ 只能取 $D_G$——这一步与"命中要求 $D_G\le r(a')-n-1$"等价，**无符号错、无 ±1 错**（$n$ 与 $n-1$ 的错位是由"展开到 $u_n$ / $w_{n-1}$ 的读数 $A-n$"与 $w_k\ (k\ge n)$ 的读数 $A-k-1\le A-n-1$ 算出来的，已在 §2.6 对同型式 (1)–(3) 做了完整重算）。
- **是否存在"$N_G$ 偷偷依赖 $a$"的滑坡？** 在 §2 的陈述里，$a$ 是"满足 (3) 的任意 $a$"——此时 $N_G$ 当然可以依赖这个 $a$（因为 $a$ 是固定参数）；但进入应用时，取 $a=h$（**对全部实际起点同时固定的一个合法 $a$**），于是 $N_G$ 依赖的是 $h$ 与 $G$，不是被检验的 $a'$。L45 末句与 L65（"只要 $\operatorname{cf}^M W(\vec z)=\sigma$，§2 的结论就对所有真实起点成立"）把这一替换写清了。**量词次序成立。**
- **唯一文字隐患**：L39 的陈述与 L45 的证明用同一个字母 $a$ 表示"作为上界的那个首秩"和（在箱式里）"被遍历的所有起点"；建议在箱式里换成 $a_0$ 或加一句"末两行的 $a'$ 即箱式的 $a$"。属措辞级（不列入黄灯，见 §3.1 的说明）。

#### 逐行核对：其它易错处

1. **§1 (1) 的构造（L13–17）。**
   - L13：对每个 $t<\sigma$ 取 $M$ 中规范满射 $e_t:\rho\to t+1$（合法：$t<\sigma=(\rho^+)^M\Rightarrow|t|^M\le\rho$）。
   - L14：表 $(q(t),q(l))\mapsto q(e_t(l))$ 是固定 OD 表（$q\in M$）。用 `OrderedReadings` (3) 得 $R(e_t(l))\ge\min(D,R(t),R(l))$。
   - L15–17：因 $|q[\rho]|^M=\rho<\sigma$，$\{R(l):l<\rho\}$ 有共同读数下界（`OrderedReadings` (4) 的否定：$M$ 中大小 $<\sigma$ 的集读数不共初）；与其与 $D$ 取小得 $D'$。取 $d$ 使 $R(d)<D'$。对 $t\ge d$，取 $l$ 使 $e_t(l)=d$ 得 $R(d)\ge\min(D',R(t),R(l))=\min(D',R(t))$，由 $R(d)<D'$ 逼 $R(t)\le R(d)$；再对 $s\le t$ 取 $l$ 使 $e_t(l)=s$ 得 $R(s)\ge\min(D',R(t))=R(t)$（因 $R(t)\le R(d)<D'$）。**核对通过，无 ±1。**
2. **(2) 的两向（L19–25）。**
   - 正向：给定 $z\in I$，取 $s$ 使 $r(s)<r(z)$（$S$ 共初），再取 $t\in A$ 大于 $s$ 与 $d$（$A$ 无界），(1) 得 $R(t)\le R(s)<r(z)$。**通过。**
   - 反向：$A\subseteq\alpha<\sigma$ ⇒ $|A|^M\le|\alpha|^M<\sigma$，由 `OrderedReadings` (4) $\{R(t):t\in A\}$ 不共初。**通过。**（此处用了 $\alpha<\sigma$ 且 $q$ 是 $M$ 中单射：$|q[\alpha+1]|^M=|\alpha|^M<\sigma$。）
   - **W-Y4**：L25 末"在正则基数定位中 $X_\xi=i_\xi$ 在尾段成立"是字面错位：`RegularCuts.md` §2 (2) 是 $X_\xi\cap\theta_\xi=i_\xi$，一般 $X_\xi\ne i_\xi$（$X_\xi$ 在 $\theta_\xi$ 之上还有成员，如 $\theta_\xi$ 自身）。应改为"$X_\xi\cap\theta_\xi=i_\xi$ 在尾段成立"。
3. **§1 末段（L27–31）$f$ 超过所有固定 OD 的 $g$。**
   - $R(f(t))=R(t)-1$（`OrderedReadings` (1)，$f(t)=p^{-1}(\Phi(p(t)))$）；表 $(q(s)\mapsto q(g(s)))$ 给 $R(g(s))\ge\min(D_g,R(s))$。
   - 取 $t$ 充分大且 $R(t)<D_g$（用 $S$ 共初无最小读数），则 $R(s)\ge R(t)$（$s\le t$，(1)），故 $R(g(s))\ge R(t)$。
   - 若 $g(s)\ge f(t)$：先由 (1) 反证 $f(t)>t$（若 $f(t)\le t$ 则 $R(f(t))\ge R(t)$，与 $R(f(t))=R(t)-1$ 矛盾）；再对 $t\rightsquigarrow g(s)$、$s\rightsquigarrow f(t)$ 用 (1)（$f(t)<g(s)$）：$R(f(t))\ge R(g(s))\ge R(t)$，与 $R(f(t))=R(t)-1$ 矛盾。**通过。**
4. **§3 (4) 的证明（L59–63）。**
   - $W=W(\vec x)$，$b:W\to Y$ 是 $M$ 中双射；$\{b^{-1}(\Phi^n(x))\}$ 在 $W$ 中无界（否则 $b[\gamma]$（$\gamma<W$）覆盖整列，违反 $W$ 最小）。
   - $\operatorname{cf}^M W=\sigma$ ⇒ 取 $M$ 中严格增共尾 $c:\sigma\to W$；$t_n=\min\{t:b^{-1}(\Phi^n(x))<c(t)\}$；$t_n$ 无界（$b^{-1}$ 无界 + $c$ 共尾）⇒ 由 §1 (2) $R(t_n)$ 共初。
   - 表 $y\mapsto q(\min\{t:b^{-1}(y)<c(t)\})$（由 $y\in Y$ 计算）是固定 OD 运算（输入 $q(\Phi^n(x))$ 读数 $r(x)-n$，输出 $q(t_n)$ 读数 $R(t_n)$）；`OrderedReadings` (3) 给 $R(t_n)\ge\min(D,r(x)-n)$。
   - 若 $\{r(x)-n\}$ 有共同读数下界，则 $\{R(t_n)\}$ 有（由上式），与共初矛盾；故 $\{r(x)-n\}$ 共初。**通过。**
   - 第二条箭头：若 $W<\sigma$，取 $M$ 覆盖集 $Y$（$|Y|^M=W<\sigma$），`OrderedReadings` (4) 说 $\{r(y):y\in Y\}$ 不共初，但 $\Phi^n(x)\in Y$ 的读数 $r(x)-n$ 共初，矛盾。**通过。**
   - L63 "这里没有要求 $W$ 在 $M$ 中正则"：确实，前一条只用 $\operatorname{cf}^M W=\sigma$、后一条 $\sigma$ 是 $M$-基数。**核对通过。**
5. **§4 (5)（L69–81）。**
   - 第一条等价：$W=\sigma$ 时 $\operatorname{cf}^M W=\operatorname{cf}^M\sigma=\sigma$（$\sigma=(\rho^+)^M$ 在 $M$ 正则）⇒ 由 (4) 第一箭头得 $R$ 共初；反向由 (4) 第二箭头 $W\ge\sigma$，又 $W\le\mu=\sigma$。**通过。**
   - 第二条：$A=\{p^{-1}(\Phi^n(x)):n\ge1\}\subseteq\sigma$，$R(A)=\{r(x)-n\}$，用 §1 (2) 得 $A$ 无界 $\iff$ 读数共初；$A$ 无界 $\iff \sup A=\sigma$。**通过。**
   - L81 的"整批覆盖"：若 (5) 对所有 $x$ 失败，则每个 $r(x)-n$ 有共同读数下界；对 $Y\in M$、$|Y|^M\le\rho$（$<\sigma$），取 $r(x)\le r(y)\ (y\in Y)$，再取 $r(x)-n$ 的共同下界，得 $r(\Phi^n(y))$ 全体的共同下界；由 §1 (2) 的否定（有界初段读数不共初）取有界初段像并上 $Y$ 得覆盖，大小 $\le\rho$。**"不保证 OD 选择函数"正确。通过。**

#### 判定

**WidthDeadline：0 红灯。** 1 条字面错位黄灯（W-Y4）；量词次序、$|P|^M=(h^+)^M$ 的链、其余证明逐行通过。

---

### 2.3　`01_主线/BoundedCuts.md`

**设置（L5）**：不假设 $\sigma$ 是 HOD 后继基数；条件 (B) 与读数单调性分开。

#### 精确命题与量词

- **(B)（L11–13）** 等价：
  1. 每个 $X_\xi$ 在 $\sigma$ 中有界；
  2. 每个在 $\sigma$ 中无界的外部子集，其读数共初；
  3. $\forall x\in I$，$\{t<\sigma:R(t)\ge r(x)\}$ 在 $\sigma$ 中有界。
- **L17**：不依赖 $M$ 中单射 $q:\sigma\to P$ 的选择。
- **L21**：(B) ⇒ $\sigma$ 在 $M$ 正则；后继基数的反向；一般 HOD 正则极限基数未证。
- **L23–27**：$s_\xi=\sup X_\xi<\sigma$；由 (1) 后继函数 $X_\xi$ 无最大元；对 $M$ 闭无界 $C\subseteq\sigma$，取"下一个 $C$ 元素"用 (1) 得最终 $s_\xi\in\operatorname{acc}(C)$；"只有 $X_\xi=i_\xi$ 时才能直接将两者等同"。
- **L29–36**：在 (B) 下替换 §3 后继假设：
  $$\operatorname{cf}^M W(\vec z)=\sigma\ \wedge\ (\mathrm{B})\ \Longrightarrow\
  \forall G\in\mathrm{OD}\ \exists N_G\ \forall a\ \forall n\ge N_G\ \text{第 }n\text{ 步无未来命中},$$
  $a$ 遍历实际起点。
- **§3（L40–50）**：(B) 失败 ⇒ 某行起所有 $X_\xi$ 无界、漏 $i_\xi$、递增并为 $\sigma$；对每个论域 $\sigma$、可数语言固定编号、解释一致 OD 的结构 $\mathfrak A$：
  $$\exists\xi_{\mathfrak A}<\nu\ \forall\xi\ge\xi_{\mathfrak A}\quad
  \mathfrak A\!\upharpoonright X_\xi\prec\mathfrak A,\quad \sup X_\xi=\sigma,\quad i_\xi\notin X_\xi .$$
  L48：对全体函数符号与存在公式的最小见证合并使用 (1)。L50：充分条件：存在 OD 表 $F:\sigma^{<\omega}\times V_h\rightharpoonup\sigma$ 能从任意无界 $A$ 有限次生成 $\sigma$ ⇒ (B) 必成立。
- **§4（L54–60）**：$\operatorname{cf}^M W(\vec z)=\sigma$ 且统一时限失败 ⇒ $\sigma$ 是 $M$ 正则极限基数、$\operatorname{cf}^V\sigma=\omega$、$\theta_\xi<\sigma$ 共尾多 $M$-正则基数；$t_n$ 是可数共尾集，从某行起一并 $\in X_\xi$。L62 未决点。

#### 逐行核对

1. **(B) 三等价与 $q$-无关（L9–17）。**
   - L15 的四段：
     - $1\Rightarrow2$：若 $A$ 无界而 $\{R(t):t\in A\}$ 有下界 $r(x)$（即不共初），取 $\xi$ 使 $B_\xi<r(x)$（$B_\xi$ 严格降、共初），则 $A\subseteq X_\xi$，$X_\xi$ 无界，违反 1。**通过。**
     - $2\Rightarrow3$：$A_x=\{t:R(t)\ge r(x)\}$ 若在 $\sigma$ 无界，则 2 给 $\{R(t):t\in A_x\}$ 共初；但全体 $\ge r(x)$，不共初，矛盾。**通过。**
     - $3\Rightarrow1$：取 $x=q(i_\xi)\in P\subseteq I$，$r(x)=B_\xi$，$X_\xi=\{R>B_\xi\}\subseteq\{R\ge B_\xi\}$ 有界。**通过。**
     - "因 $X_\xi$ 递增，1 只须在共尾多行验证"：递增真（$B_\xi$ 降）。**通过。**
   - **$q$-无关（L17）**：设 $q,q'$ 两个 $M$-单射 $\sigma\to P$，$h=q'q^{-1}:q[\sigma]\to q'[\sigma]$ 是 OD 双射。`OrderedReadings` §2（L42–46）：存在共同界 $D$，只要 $r(x)<D$ 或 $r(h(x))<D$ 就有 $r(h(x))=r(x)$。给定无界 $A$ 和 $z\in I$：用 $q$-编号的 2 取 $t_0\in A$ 使 $R(t_0)$ 同时低于 $D$ 与 $r(z)$（把 $R(t_0)$ 压到 $\min(D,r(z))$ 以下：$\{R(t):t\in A\}$ 共初 ⇒ 可取），则 $R'(t_0)=r(q'(t_0))=r(h(q(t_0)))=r(q(t_0))=R(t_0)<r(z)$（因 $R(t_0)<D$）。**用 $q$ 的 2 证 $q'$ 的 2；逆向同理。无选择。通过。**
2. **(B) ⇒ $\sigma$ $M$-正则（L21）。** 若 $\sigma$ $M$-奇异，有 $Z\in M$、$|Z|^M<\sigma$、$Z\subseteq\sigma$ 共尾。$Z$ 是 $\sigma$ 的无界子集 ⇒ 由 2 $\{R(t):t\in Z\}$ 共初；但 $Z\in M$、$|Z|^M<\sigma$，`OrderedReadings` (4) 说不共初，矛盾。**通过。**（"反向已知在后继基数时成立"—— 由 §2.2 已核对的 (1)(2) 可推：§1 (2) 给 (B).2，其反向由 `OrderedReadings` (4) 的否定给 (B).3，再 3⇒1。）
3. **$s_\xi$ 段落（L23–27）。**
   - 由 (1) 对后继运算：$t\in X_\xi\Rightarrow t+1\in X_\xi$ ⇒ 无最大元（$\sigma$ 为极限序数，$t+1<\sigma$）。**通过。**
   - 对"下一个 $C$ 元素"函数 $f_C$ 用 (1)：$f_C[X_\xi]\subseteq X_\xi$ ⇒ $C\cap X_\xi$ 在 $X_\xi$ 中无界 ⇒ $s_\xi=\sup X_\xi\in\operatorname{acc}(C)$（$C$ 闭）。**通过。**
   - L27 的提醒（"这是关于上确界的结论，只有 $X_\xi=i_\xi$ 时才能直接将两者等同"）：正确——有界分支 $X_\xi$ 有上确界 $s_\xi$，不能把 $s_\xi$ 与 $i_\xi$ 等同；只有 $X_\xi$ 恰为初段 $i_\xi$ 时 $s_\xi=i_\xi$。**通过。**（此处"$X_\xi=i_\xi$"与 §2.1 的 W-Y4 是两回事，此处的用法正确。）
   - "列非降共尾，可抽取严格递增共尾子列"（L27）：$X_\xi$ 递增 ⇒ $s_\xi$ 非降；若最终 $\le\beta<\sigma$ 则 $\cup X_\xi\subseteq\beta+1$ 与 $\cup X_\xi=\sigma$ 矛盾 ⇒ 共尾。抽子列：由共尾性与序数良序逐步取最小 $\xi$ 使 $s_\xi$ 严格越过前项；**无 AC**。**通过。**
4. **(B) 下 §2 的替换（L29–36）逐句。**
   - 原 §3（`WidthDeadline` L59–63）证明用到的只有：① $t_n$ 无界 ⇒ $\{R(t_n)\}$ 共初；② $M$ 中小于 $\sigma$ 的覆盖集读数不共初。①在 (B) 下由 (B).2 直接给（不再需要 §1 (2)）；②无条件。再加上 $c:\sigma\to W$（$M$ 中共尾映射，$\operatorname{cf}^M W=\sigma$）与固定投影表。⇒ (4) 的第一箭头在 (B) 下成立，$\{r(h)-n\}$ 共初，§2 得出 $N_G$。**通过。**
   - 箱式的量词：$N_G$ 由 $a=h$（§2 的 (3) 对 $h$ 成立）与 $G$ 定；$a$ 遍实际起点由 `FirstMovement` $r(a')\le r(h)$。**与 §3.1 相同，通过。**
   - L36 的补充"若 $\mu=\sigma$，则 $\sigma$ 在 $M$ 中正则，原文式 (5) 及其整批覆盖推论也成立（上界改成严格小于 $\sigma$）"——核对：(B) 给 $M$-正则（L21），§2.2 的 (5) 的证明只用 $M$-正则 [及 $\mu=\sigma$ 给 $p$ 双射]；整批覆盖用 §2.2 L81 的否定 (5) 及"$M$ 中大小 $<\sigma$ 的集读数不共初"，在 (B) 下也成立。**通过。**
5. **§3 无界分支与 $\mathfrak A\!\upharpoonright X_\xi\prec\mathfrak A$（L40–48）——"最小见证无 AC、可数语言一次封闭"。**
   - (B) 失败（即 (B).1 失败）：$X_\xi$ 递增 ⇒ 存在 $\xi_0$ 使 $X_{\xi_0}$ 无界，此后都无界；$i_\xi\notin X_\xi$（定义）；$\cup X_\xi=\sigma$。**通过。**
   - Tarski–Vaught 判据：$\mathfrak A\!\upharpoonright X\prec\mathfrak A$ 当且仅当 $X$ 在函数符号下封闭且对每一条存在公式 $\exists y\,\varphi(y,\vec a)$（$\vec a\in X$）在 $X$ 中有见证。
   - **最小见证在序数良序 $\sigma$ 上取（无 AC）**：对每个公式（固定可数编号 $n<\omega$）和参数元组 $\vec a$、低参数 $v$，令 $F(n,\vec a,v)$ 为"$\mathfrak A\models\exists y\,\varphi_n(y,\vec a)$ 时最小的 $y<\sigma$ 使 $\varphi_n(y,\vec a)$"。由于 $\sigma$ 是序数（良序，不需选择），最小 $y$ 由"$\exists y<\sigma$"与序数最小值定义；$F$ 是由固定公式 + 结构 $\mathfrak A$（解释一致 OD）给出的 **OD 偏函数** $F:\sigma^{<\omega}\times V_h\rightharpoonup\sigma$（把公式编号 $n$ 放入输入元组）。
   - **可数语言统一编码一次封闭**：用 (1)（对 $F$）得一个 $\xi_F$：对**所有** $n<\omega$、所有 $\vec a\in X_\xi$、所有 $v\in V_h$，$F(n,\vec a,v)\in X_\xi$。这里只需一个 $\xi_F$ 一次封闭全部公式——不需要把可数多个 $\xi_F$ 取上确界也**不使用** $\nu$ 的正则性来做可数并；因为 $F$ 的输入已把 $n$ 编码进去，而 $n\in\omega\subseteq X_\xi$（最终 $i_\xi>\omega$，$\omega$ 是极限且 $i_\xi\to\sigma$）。函数符号一并作为"见证"或另由同一闭包（把 $n$ 编号为函数符号的求值函数）处理。**核对通过。**
   - 参数 $\vec a\in X_\xi$、$\vec a\in i_\xi\subseteq X_\xi$、$v\in V_h$ 都在 (1) 的辖域内；(1) 是 $\forall \vec t\in X_\xi^{<\omega}\,\forall v$ 的全称，故结论对**所有**参数同时成立，不需要逐个取界。L48 "对所有函数符号和存在公式的最小见证合并使用闭包式 (1)" 与 L60 的"可数语言"一致。
   - L48 末"$X_\xi$ 不要求属于 $M$，也未证明它的外部基数等于 $\sigma$。因此这里不能直接调用 HOD 内部只谈等势子集的结论"——诚实；该处只用了 "$\mathfrak A$ 是集合结构"（满足关系定义于 $V$ 中）。
   - **核对一处可能被忽略的点**：$\mathfrak A$ 的论域是 $\sigma$，"解释一致 OD"满足 (1) 的前提（$F$ 是 OD 偏函数），但 $\mathfrak A$ 本身是外部给定（不需 $\mathfrak A\in M$）。因为 $F$ 的定义用 $\mathfrak A$ 作参数——若 $\mathfrak A$ 一致 OD，则 $F$ 是 OD 一致，符合 (1)。**通过。**
6. **L50 的充分条件。** 若 (B) 失败，取无界且对 $F$ 封闭的晚行 $X_\xi$（(1) 给封闭）；若某表 $F$ 能从任意无界 $A\subseteq\sigma$ 的有限次迭代生成 $\sigma$，取 $A=X_\xi$（无界）⇒ 其闭包 $\subseteq X_\xi$ ⇒ $\sigma\subseteq X_\xi$，与 $i_\xi\notin X_\xi$ 矛盾。**通过。**
7. **§4（L54–60）。**
   - $t_n$ 的定义同 §2.2（`WidthDeadline`）的证明；由统一时限失败 ⇒ $\{r(h)-n\}$ 不共初 ⇒ 取共同下界 $r(x)$；投影表给 $R(t_n)\ge\min(D,r(x))$ ⇒ 取 $\xi$ 使 $B_\xi$ 严格低于此界 ⇒ 全部 $t_n\in X_\xi$。**通过。**
   - $\sigma$ 是 $M$-正则极限基数：正则性来自 $\sigma=\operatorname{cf}^M W(\vec z)$；极限性来自"若 $\sigma$ 为 $M$-后继基数，则 `WidthDeadline` §1 的 (1)(2) 已给 (B)（见 §2.2 核对），与 (B) 失败矛盾"；外部共尾度 $\omega$ 来自可数共尾的 $t_n$。**通过。**
   - "由首次缺失序号定位出的 $\theta_\xi<\sigma$ 为共尾多 $M$-正则基数"：`RegularCuts` §2 给 $\theta_\xi$ $M$-正则，但 $\theta_\xi<\sigma$ 需要一句：若 $\theta_\xi=\sigma$，则 $X_\xi\cap\sigma=X_\xi=i_\xi$（由 (2)），与 $X_\xi$ 无界矛盾。**补句级（W-Y5）。**
   - "每个固定 HOD 闭无界集的后继操作最终保持这些无界 $X_\xi$，却未必保持初段 $i_\xi$"：由 (1) 对"下一个 $C$ 元素"封闭可得；"未必保持初段"因 $i_\xi\notin X_\xi$。**通过。**
   - L62 未决点（未识别一般情形宽度的 $M$-共尾度、未排除无界真子结构列、统一时限弱于矛盾）——诚实。

#### 判定

**BoundedCuts：0 红灯。** 2 条低优先级黄灯（W-Y5、W-Y6，见 §5 的编号说明）。

---

### 2.4　`01_主线/ReadingLayers.md`

**设置（L5–11）**：$B_\xi=R(i_\xi)$，$X_\xi=\{R>B_\xi\}$，$L_\xi=\{R=B_\xi\}$；$B_\xi$ 严格降、共初；$L_\xi$ 最小元 $i_\xi$；不同 $L_\xi$ 两两不交。L11："大集"= $M$ 内大小 $=\sigma$ 的 HOD 子集；"最终"指 $\nu$ 中有界初段之后，界可依赖所说的固定表或集合。

#### 精确命题与量词

- **(1)（L15–17）**：对**固定 OD 单射** $e:\sigma\to\sigma$，
  $$\exists\xi_0\ \forall\xi\ge\xi_0\ \forall t\in L_\xi\ \forall s\in X_\xi:\quad e(\pi(s,t))\in L_\xi .$$
- **(2)（L40–47）**：在 (B) 失败（无界分支）下，
  $$\forall A\in M\cap\mathcal P(\sigma)\quad
  |A|^M=\sigma\ \Longleftrightarrow\ \text{最终 }A\cap L_\xi\text{ 在 }\sigma\text{ 中无界}.$$
  L47："这是逐个 $A$ 的断言。不能固定一行，再让 $A$ 随意变化。"
- **§3（L51–53）**：若 $\langle A_b:b<\gamma\rangle\in M$ 是一族大集、$\gamma<\sigma$，则 (2) 的无界交结论在同一行号界后对**全部** $b<\gamma$ 成立（即使 $\gamma\ge\nu$）。一致 OD 的 $b<\sigma$ 族可对同行的所有 $b\in X_\xi$ 同时处理；小集族有共界时可先取并统一避开。
- **§4（L57–59）**：$\mathcal F$ 是 $M$ 中大小 $<\sigma$ 的一族大集。无界分支中，给定 $m$，可在一段尾部任取 $m$ 个不同行号，其读数层两两不交且同时与 $\mathcal F$ 的每一项无界相交；实际上整个尾段的 $\nu$ 个层同时成立。L57："该分解是在 $V$ 中构造的，未断言整个分解属于 HOD。"

#### 逐行核对

1. **(1) 的证明（L20–25）。**
   - 输入用 $q$ 编码：$g_0(q(s),q(t))=q(e(\pi(s,t)))$ 与"由 $z=e(\pi(s,t))$ 取回 $t$ 的（部分）逆运算" $g_1(q(z))=q(\pi_2(e^{-1}(z)))$（$e$ 为单射故 $e^{-1}$ 在 $e[\sigma]$ 有定义），各得常界 $D_0,D_1$（`OrderedReadings` §2 (3)）。
   - 若 $B_\xi<\min(D_0,D_1)$：第一式
     $$R(z)\ge\min(D_0,R(s),R(t))=\min(D_0,>B_\xi,B_\xi)=B_\xi$$
     （$s\in X_\xi\Rightarrow R(s)>B_\xi$，$t\in L_\xi\Rightarrow R(t)=B_\xi$）。第二式：$B_\xi=R(t)\ge\min(D_1,R(z))$，$D_1>B_\xi$ ⇒ 只能 $R(z)\le B_\xi$。于是 $R(z)=B_\xi$，$z\in L_\xi$。**通过。**
   - "这也允许 $R(s)=B_\xi$"（L25）：是，$s$ 只要求 $\in X_\xi$ 时 $R(s)>B_\xi$，但如果只看第二式，$s$ 读数为 $B_\xi$ 也不破坏（第一式 min 仍 $B_\xi$）。**核对通过。**
   - "同样的证明对任意固定有限元数成立，只有需要读回的那个分量必须能从输出及其余高读数参数中复原"：核对——$g_1$ 只需要 $z$ 和（要读回的）分量；若不需读回，则无需第二式。**通过。**
2. **§1 末的"递增枚举"应用（L27）。**
   - $e$ 是大集 $A$ 的递增枚举：定义域 $\sigma$（$A\subseteq\sigma$、$|A|^M=\sigma$，$M$ 内有双射）。$e(\pi(s,t))\ge s$（$e$ 递增枚举子集，故 $e(\beta)\ge\beta$ 且 $\pi(s,t)\ge s$）。
   - 取 $t=i_\xi\in L_\xi$，则 $s\mapsto e(\pi(s,i_\xi))$ 把 $X_\xi$ 一一送入 $L_\xi\cap A$，且像无界（像 $\ge s$）。**通过。**
   - L27 "若 $X_\xi$ 有一条固定共尾列，用同一公式逐项取像也共尾"：同一 $e$（OD 单射），逐项得 $e(\pi(\alpha_n,i_\xi))\ge\alpha_n$，共尾。**通过。**
3. **§2 四等价（L31–47）。**
   - 由 1（$\Leftrightarrow$ (B) 失败）得最终 $X_\xi$ 无界；式 (1) 用 $e=e_A$（$A$ 大集枚举）给 $\{e_A(\pi(s,i_\xi)):s\in X_\xi\}\subseteq L_\xi\cap A$ 无界 ⇒ "4"（$A\cap L_\xi$、$A\cap X_\xi$ 都无界：$L_\eta\subseteq X_\xi$ 对 $\eta<\xi$ 成立，因 $B_\eta>B_\xi$）。
   - 取 $A=\sigma$（大集）得 2；2⇒3；3⇒(B) 失败：若 $L_\xi$ 无界，$L_\xi\subseteq X_{\xi+1}$（$B_\xi>B_{\xi+1}$）故 $X_{\xi+1}$ 无界 ⇒ 1 失败。**通过。**
   - 小集检验 L40：若 $A\in M$、$|A|^M<\sigma$，由 `RegularCuts` §3（L67 同型）$A\subseteq X_\xi$ 最终；然后 $A\cap L_\xi=\varnothing$（$L_\xi\cap X_\xi=\varnothing$）。⇒ (2) 的 $\Leftarrow$。**通过。**
   - **"逐个 $A$"的警告（L47）**：重要且正确——(2) 的"最终"的界允许依赖 $A$，不可在一个固定行上让 $A$ 变化；也不能据此说某一行"在 $V$ 中平稳"。
   - L47 "若 $\sigma$ 在 $M$ 中奇异，短闭无界集由小集一侧处理"：长（短）闭无界集若是小集（如 `RegularCuts` (5) 的 $\operatorname{ran}c$），则最终 $\subseteq X_\xi$，与 $L_\xi$ 不交（对照 `RegularCuts` L62–67）。**通过。**
4. **§3 的一致族（L51–53）。**
   - 给定 $\langle A_b:b<\gamma\rangle\in M$、$\gamma<\sigma$：因为 $\gamma\le i_\xi$ 最终成立（$i_\xi$ 共尾），$[0,\gamma)\subseteq X_\xi$ 最终。表 $(b,s,t)\mapsto e_b(\pi(s,t))$ 与 $(b,z)\mapsto$ 读回 $t$ 是固定 OD（$b\mapsto e_b$ 一致 OD，因族 $\in M$）。$b$ 作为额外输入 $\in X_\xi$（最终 $\gamma\subseteq X_\xi$），故 (1) 式论证对所有 $b<\gamma$ 同时成立（min 中多出 $R(b)>B_\xi$，仍为 $B_\xi$）。**通过。**
   - "不需要对 $\gamma$ 个行号界取上确界"：界从**一个**固定表得到（表已把 $b$ 编为输入）。**通过。**
   - 一致 OD 的 $b<\sigma$ 族：对同一行所有 $b\in X_\xi$ 同时成立（(1) 的全称形式 $F[X_\xi^{<\omega}]\subseteq X_\xi$，$b\in X_\xi$）。**通过。**
   - L53："若只有 $\gamma<\sigma$ 个且大小有同一个严格小于 $\sigma$ 的 HOD 界，则可先在 $M$ 中取并得到统一避开。若 $\sigma$ 奇异且各集合大小没有共同界，不能这样取并"：用 `RegularCuts` §3 的"小集最终 $\subseteq X_\xi$"：并（$M$ 中大小 $<\sigma$）最终 $\subseteq X_\xi$，且层不相交；无共界时（$M$ 中并可能 $=\sigma$）不能这样做。**通过。**
5. **§4 不交性与 $m$ 个层（L57–59）。**
   - 层两两不交：$B_\xi$ 严格降 ⇒ 值不同 ⇒ $L_\xi$ 不交。**通过。**
   - 同时与 $\mathcal F$ 每项无界相交：$\mathcal F\in M$、$|\mathcal F|^M<\sigma$，枚举为 $\langle A_b:b<\gamma\rangle$、$\gamma<\sigma$，用 §3。**通过。**
   - "整个尾段的 $\nu$ 个层同时成立"：§3 的界对 $\gamma<\sigma$ 的族，一次给出所有 $\xi\ge\xi_0$。**通过。**
   - "该分解是在 $V$ 中构造的"：$\langle L_\xi\rangle$ 由外部读数定义，未声称 $\in M$。**通过。**
   - L59："若一个 HOD 子集最终完全避开这些层，就必须在 HOD 中小于 $\sigma$"：(2) 的 $\Leftarrow$ 取逆否。**通过。**

#### 判定

**ReadingLayers：0 红灯、0 黄灯。** 逐行通过。唯一的"理解性提醒"：§4 的"任取 $m$ 个层"与"整个尾段"都指 $V$ 中的对象，文中已明说。

---

### 2.5　`01_主线/CrossRowExclusion.md`

**设置（L5–9）**：每个 $t<\sigma$ 作一次固定填充（`OrderedReadings` §4：$c(x)=\pi(H+1,x)$），$a(t)$ 的首秩；实际超滤子前缀 $\vec E^t$，父秩 $u^t_n$、右秩 $w^t_n$。**式 (1)（L6–8）**：对所有足够晚的 $\xi$ 及全部 $t\in L_\xi$，
$$r(a(t))=B_\xi-1,\quad r(u^t_n)=B_\xi-n-1,\quad r(w^t_n)=B_\xi-n-2.$$
（两个填充常量读数高于 $B_\xi$ 由"同一对图"保证，尾界与 $t,n$ 无关。）

#### 精确命题与量词

- **§1（L13–18）**：固定 OD 规则 $G$。允许它取本行 $t$、$q(t)$，任意低输入，任意有限多个辅助标签 $s\in X_\xi$ 及其 $q(s)$，并允许读取相应辅助行的实际超滤子前缀。以下对**充分晚的所有 $\xi$、所有 $t\in L_\xi$、所有上述辅助标签**同时成立：
  1. 尚未取得本行首超滤子、辅助行仅给首超滤子 ⇒ 不能命中本行任何父秩；
  2. 本行截至 $n$ 的完整前缀、辅助行分别读到 $m\le n+1$ ⇒ 不能命中任何 $w^t_k$ 或 $u^t_{k+1}$，$k\ge n$。
- **L20–28 的证明**：化简到一张固定表的界 (2)：
  $$r(y)\ge\min\big(\{D_G\}\cup\{r(z):z\text{ 是此次调用的秩输入}\}\big),\tag{2}$$
  尾段 $D_G>B_\xi$、填充常量 $>B_\xi$。$s\in X_\xi$ 给 $r(a(s))=\min(r(\Phi(h)),r(v),R(s)-1)\ge B_\xi$。第一项：所有输入 $\ge B_\xi$，目标 $a(t)$ 读数 $B_\xi-1$，与 (2) 冲突；第二项：辅助末父秩读数 $\ge B_\xi-m\ge B_\xi-n-1$，本行末父秩读数 $B_\xi-n-1$，而目标 $B_\xi-n-2$，冲突。
- **L30 的加强**：第二项若只给辅助标签（不读前缀），条件可放宽为 $R(s)\ge B_\xi-n-1$；同层标签可作辅助输入；读同层前缀时读至 $m\le n$ 仍可；不能一律多给一步（辅助行可以是当前行）。
- **§2（L34–42）**：(B) 失败 ⇒ 每个固定大集 $A\subset\sigma$ 充分晚时 $A\cap L_\xi$、$A\cap X_\xi$ 均无界 ⇒ §1 给两批无界标签。对任何固定 $Z\subseteq\sigma$（不要求 $Z\in M$）只要 $R[Z]$ 有读数下界，则 $Z\subseteq X_\xi$ 最终。令 $H_G(Z)$ 为所有存在一次 §1 规定的成功调用的目标标签（辅助限于 $Z$、低输入可变）：
  $$\forall A\in M\quad A\subseteq H_G(Z)\ \Longrightarrow\ |A|^M<\sigma .\tag{3}$$
- **§3（L46–52）**：若固定 $Z$ 满足
  $$\forall s\in Z\ \forall m<\omega\qquad R(s)-m>D,\tag{4}$$
  且两个填充常量的所有有限下移有共同读数下界，则 §1 中用 $Z$ 作辅助标签可读到任意有限深度；在"没有任何读数的有限下移共初"的二分分支下 (4) 自动成立，且可递归抽共尾多行 $\xi_\alpha$ 使任意有限多个早选层的真实前缀可同时使用。
- **§4（L56–60）**：只假设 $\operatorname{cf}^M W(\vec z)=\sigma$ 且对所有起点的统一时限失败。$z_n=\Phi^n(h)$，$t_n$ 为 `BoundedCuts` §4 的实际投影列 ⇒ 对充分晚层，可额外提供任意有限多个 $z_n,t_n$（下标无上限）；若一条固定 OD 规则能借这些有限样本在某个 HOD 大集的每个目标标签各成功一次，则与 (3) 的证明冲突。

#### 逐行核对

1. **式 (1)（L6–8）从 `OrderedReadings` (6)。** `OrderedReadings` L90：$r(A(x))=\min\{r(\Phi(h)),r(v),r(x)-1\}$；而 `OrderedReadings` L30（2）$r(u_n)=r(a)-n$、$r(w_n)=r(a)-n-1$。取 $x=q(t)$、$t\in L_\xi$：$r(x)=B_\xi$，两常量 $>B_\xi$ 充分晚 ⇒ $r(a(t))=B_\xi-1$。**通过。**
2. **§1 两种检验的冲突核算（L24–28）。**
   - 第一项（$k=0$，本行无前缀，辅助只读首超滤子）；"首超滤子"给出 $a(s)$（通过首超滤子的首秩读数 $r(a(s))$），其读数 $\ge B_\xi$ 已算。输入还包括 $q(t)$（读数 $B_\xi$）、辅助标签 $s$ 的读数 $R(s)>B_\xi$、$q(s)$、低输入（无读数）。
   - 目标 $a(t)$ 的读数 $B_\xi-1$：由 (2)，输出 $\ge\min(D_G,\ge B_\xi)$；$D_G>B_\xi$ ⇒ 输出 $\ge B_\xi$，与 $B_\xi-1$ 矛盾。对 $u^t_l$（$l\ge1$，读数 $B_\xi-l-1$）同理（更小）。**通过。**
   - 第二项（本行读至 $n$，辅助读至 $m\le n+1$）：输入读数最小值 $\ge B_\xi-n-1$（本行末父秩 $u^t_n$：$B_\xi-n-1$；辅助末父秩 $u^s_m$：$B_\xi-m\ge B_\xi-n-1$；其余输入更高）。目标 $w^t_k( k\ge n)$ 读数 $B_\xi-k-2\le B_\xi-n-2$；$u^t_{k+1}$ 读数 $B_\xi-k-2$。与 (2) 矛盾（$D_G>B_\xi$ 故 min 至少 $B_\xi-n-1$）。**通过。**
   - **L30 加强的核对**："只给辅助标签"⇒ 输入读数中辅助部分为 $R(s)$（其余同），要求 $R(s)\ge B_\xi-n-1$ 才能沿用同一个 min 下界；"读同层辅助前缀读至 $m\le n$ 仍有结论"⇒ $r(u^s_m)=R(s)-m=B_\xi-m\ge B_\xi-n$；$n$ 步时本行末父秩 $B_\xi-n-1$，因此 $m\le n$ 时辅助读数 $\ge B_\xi-n>B_\xi-n-1$ 仍 $\ge$ min 的瓶颈 $\ge B_\xi-n-1$（需要 $\ge B_\xi-n-1$，成立）。"不能一律多给一步，因为辅助行可以就是当前行"——若 $s=t$ 且读至 $m=n+1$，则辅助读数 $u^t_{n+1}$ 为 $B_\xi-n-2$，等于目标，破坏了"min 高于目标"；故正确。**通过。**
   - L20"按多行化简（`ShortRows` §3）…"：`ShortRows` §3（L58–62）的"前缀换末父秩 + 编入 $q$ + 展开到当前目标"对"猜中 $w^t_k\,(k\ge n)$ 展开到 $w^t_n$（因 $w_n\in C(w_k)$）"和"猜中 $u^t_{k+1}$ 展开到 $u^t_n$ 或 $u^t_{k}$"都给出；读数差处理与 §2.6 同型。**通过。**
3. **§2 的 (3) 与 $Z\subseteq X_\xi$ 最终（L34–42）。**
   - $Z\subseteq X_\xi$ 最终：$R[Z]$ 有下界 $r(x)$；$B_\xi<r(x)$ 最终 ⇒ $\forall s\in Z$，$R(s)\ge r(x)>B_\xi$ ⇒ $s\in X_\xi$。**通过。**
   - $H_G(Z)$ 的失败：设 $A\in M$、$|A|^M=\sigma$。由 ReadingLayers §2 的无界分支（(B) 失败）$A\cap L_\xi$ 最终无界；取 $t\in A\cap L_\xi\cap H_G(Z)$：$t\in L_\xi$，$t\in H_G(Z)$ 表示一次满足 §1 的成功调用（辅助 $\in Z\subseteq X_\xi$），与 §1 的排除矛盾。**通过。**
   - "不能推出它有小的 HOD 外覆盖"：正确；$Z$ 可无界（如 $X_\eta$）。**通过。**
4. **§3 的 (4)、二分支与递归（L46–52）。**
   - "所有 $r(u^s_m)$ 有同一个下界"的验算：$r(u^s_m)=r(a(s))-m=\min(c_1,c_2,R(s)-1)-m$（$c_1=r(\Phi(h)),c_2=r(v)$）。由 (4)：$R(s)-1-m>D$（对 $m+1$ 用 (4)），$R(s)-1-m$ 全体以 $D$ 为下界；而"两常量所有有限下移有共同下界"给 $c_i-m\ge r(z_i)$（$\forall m$）。于是每个 $m$：$r(u^s_m)\ge\min(r(z_1),r(z_2),D)$ —— 这个下界与 $s,m$ 无关。**（注意：这里用到了 (4) 对**所有** $m$ 成立——"$R(s)-m>D$ for all $m$" 提供 第三项的下界 $D$，从而把 $m$ 的无限下降"吃掉"。）通过。**
   - "在足够晚行该下界高于 $B_\xi$"：固定读数下界 $G$，$B_\xi$ 共初 ⇒ 最终 $B_\xi<G$。于是 §1 的冲突对任意 $m$ 成立（输入 $\ge G$）。**通过。**
   - `ParentIntervals` §2 的第二分支（"没有任何读数的有限下移共初"）⇒ 对任一读数 $E$，$\{E-n\}$ 有共同下界 ⇒ (4) 对任一有下界的 $Z$ 成立（先给 $R[Z]$ 的下界 $r(z_0)$，给其有限下移一个下界 $r(z_1)$，再取 $D=r(z_1)-1$）。**通过。**
   - 递归抽 $\xi_\alpha$：第 $\alpha<\nu$ 步需 $B_{\xi_\alpha}$ 低于"此前 $\alpha$ 个 $B_\beta$ 的全部有限下移（共 $\alpha\cdot\omega<\nu$ 个读数）及两常量的全部有限下移（$\omega$ 个）"。$\nu$ 正则（$\nu\ge\omega$ 且正则 ⇒ 对 $\alpha<\nu$，$\alpha\cdot\omega<\nu$）故读数总数 $<\nu$；$B_\xi$ 共初且严格降 ⇒ 有 $\xi$；取最小者。**无 AC。通过。**
   - "于是所有早选层的任意有限多个真实前缀可同时使用。若 (B) 失败，每个这样的早层本身都无界"：ReadingLayers §2 的 2。**通过。**
5. **§4（L56–60）。**
   - $t_n$ 的读数有共同下界（BoundedCuts §4 已核），$r(z_n)=r(h)-n$ 有共同下界（否则统一时限）。两列都可"直接作为秩 / 编成 $q(t_n)$"加入 (2) 的输入，因两项下界与 $n$ 无关。**通过。**
   - "没有把 $t_n$ 对应的辅助行无限延长"：$t_n$ 在 §4 中是作为**标签**输入（$q(t_n)$）或用 $z_n$ 直接作为秩，不是作为读任意长前缀的辅助行。**通过。**
   - "若存在一条固定 OD 规则，能借这些有限样本在某个 HOD 大集的每个目标标签上各成功一次，就与 (3) 的同一证明冲突。即使样本的下标和数量可因目标而异也成立"：对固定的规则与固定 $Z$，成功集合的 HOD 大集子集必 $<\sigma$；样本下标可变不影响 (3)（$H_G(Z)$ 定义已允许低输入变化）。**通过。**

#### 判定

**CrossRowExclusion：0 红灯、0 黄灯。** 逐行通过。

---

### 2.6　`01_主线/PredictionClosure.md`（重点：式 (1)–(3) 代数、式 (4) 归纳、**§3 式 (6)**）

**设置（L5）**：固定 $q:\sigma\to P$、$R(t)=r(q(t))$ 与由 $t<\sigma$ 得到的全部实际历史；不假设 (B) 失败，也不假设 $\mu=\sigma$。"有共同读数下界"= 有某个 $x\in I$ 使涉及读数全 $>\!=$ $r(x)$ ——注意"这样的下界再减任意固定自然数仍为读数"（用 $r(\Phi^k(x))=r(x)-k$）。

#### 精确命题与量词

- **§1（L9–12）**：$P_0=\min\{r(\Phi(h)),r(v)\}$；对所有 $t<\sigma$（不要求来自选中的层）
  $$A(t)=r(a(t))=\min(P_0,R(t)-1),\qquad r(u^t_n)=A(t)-n,\qquad r(w^t_n)=A(t)-n-1 .$$
- **§1 规则模型（L14）**：固定 OD 规则 $G$。$k$ = 被预测的父秩下标；$k=0$ 时不给本行任何超滤子，$k>0$ 时本行最多读到 $k-1$。命中：猜到某个 $u^t_l$（$l\ge k$），或 $k>0$ 时猜到某个 $w^t_l$（$l\ge k-1$）；两者"可展开到" $u^t_k$ / $w^t_{k-1}$，读数均为 $A(t)-k$。
- **L16–20**：允许本行标签 $t$、任意低输入、有限多个辅助标签 $s_j$；每个辅助行允许读到任意 $m_j<\omega$；仅给标签时视为允许再读第零项。$e_j=\max(0,m_j-k)$。
- **单次命中引理（L22–38）**：存在只依赖 $G$ 和固定见证的常界 $C$，使任一次成功调用满足 (2)。中途：
  $$\tag{1}A(t)-k\ \ge\ \min\big(\{D_G\}\cup\{A(s_j)-m_j:j<d\}\big),$$
  $$\tag{2}R(t)\ \ge\ \min\Big(\{C\}\cup\{\min(C,R(s_j))-e_j:j<d\}\Big),\quad C=\min(D_G,P_0),$$
  $$\tag{3}\text{若 }m_j\le k\ \forall j:\quad R(t)\ \ge\ \min\big(\{C\}\cup\{R(s_j):j<d\}\big).$$
- **§2（L42–50）**：有限树，叶可 $\in Z$ 或无辅助成功预测；其余结点为真实成功调用；边标 $e_j$；$b(T)$ 为根到叶边标和的最大值（单点树 $0$）；$D=\min(C,D_Z)$：
  $$\tag{4}R(t_{\rm root})\ \ge\ D-b(T).$$
- **§3（L54–70）**：$H_b(Z)=\{b(T)\le b\text{ 的根标签}\}$；对每个固定 $b<\omega$：
  $$\tag{5}R[H_b(Z)]\text{ 有共同下界},\qquad H_b(Z)\cap L_\xi=\varnothing\ \text{在充分晚行成立}.$$
  L59：$H_0(Z)$ 是零代价闭包（(3) 的读取要求下），对有限多个已加入标签同时作辅助仍封闭；自然数步取并已封闭，继续超限迭代不增加元素。
  L61：$A\subseteq H_b(Z),A\in M\Rightarrow|A|^M<\sigma$。
  $$\tag{6}A\subseteq H_b(Z),\quad A\in\mathrm{OD}(V_h)\ \Longrightarrow\ \operatorname{otp}(A)<\sigma .$$
  L68 的证明（**本任务重点**）：
  > "若序型为 $\sigma$，取由固定序数参数和某个 $v\in V_h$ 定义的递增枚举 $f:\sigma\to A$。从 $q(f(t))$ 和 $v$ 读回 $q(t)$ 是固定的 OD 低输入运算。存在常界 $D_f$ 使 $R(t)\ge\min(D_f,R(f(t)))$ 对所有 $t$ 成立。由 (4) 将使全域读数有共同下界，矛盾。此处只对一个假定的 $A$ 使用其定义，不需要把所有序数参数提前统一。"
- **§4（L74–82）**：若没有任何读数的有限下移共初，则取低于全部 $D-b$ 的同一个读数，$H_{<\omega}(Z)=\bigcup_bH_b(Z)$ 仍满足 (5)(6)；反向：若 $H_{<\omega}(Z)$ 含一个序型为 $\sigma$ 的 $\mathrm{OD}(V_h)$ 集，则 $D$ 的有限下移必共初，由 `WidthDeadline` §2 得统一时限。L80："特别地，存在这样的真实历史，因为 $S$ 的读数共初。" L82：换结点规则带新高序数参数时不适用。

#### 逐行核对：式 (1)–(3) 的代数放缩（重算）

在"读数序"作为 $\mathbb Z$-torsor（平移保序、整数差有离散性）中验算；所有不等式都是读数序的比较。

**从命中到 (1)。** 命中（展开后）给 $A(t)-k$ 不小于"常界 $D_G$"与"全部秩输入读数"的最小值。秩输入为：本行 $q(t)$（读数 $R(t)$）、$k>0$ 时本行末父秩（读数 $A(t)-k+1$，因为读到 $u_{k-1}$）、辅助标签 $s_j$（读数 $R(s_j)$）、辅助末父秩（读数 $A(s_j)-m_j$）、低输入（非读数）。

- $R(t)>A(t)-k$（因 $R(t)\ge A(t)+1$）；
- $A(t)-k+1>A(t)-k$；
- $R(s_j)\ge A(s_j)+1\ge A(s_j)-m_j$（因 $m_j\ge0$）。
若 $R(t)$（或 $A(t)-k+1$）是 min 的取值，则 min$>A(t)-k$，与"$A(t)-k\ge\min$"矛盾 ⇒ 它们不可能是 min 的取值，删去不影响 min；$R(s_j)\ge A(s_j)-m_j$ 故删去 $R(s_j)$ 也不影响 min。于是
$$A(t)-k\ge\min\big(D_G,\ \{A(s_j)-m_j\}\big).\tag{1}$$

**从 (1) 到 (2)。** 记 $A=A(t)=\min(P_0,R(t)-1)$、$A_j=A(s_j)=\min(P_0,R(s_j)-1)$、$C=\min(D_G,P_0)$、$e_j=\max(0,m_j-k)$。要证
$$R(t)\ \ge\ \min\Big(C,\ \min(C,R(s_j))-e_j\Big).$$
等价（$\ge$ 的真实含义为"不小于"）证：若 $R(t)<C$ 且对某 $j$ 有 $R(t)<\min(C,R(s_j))-e_j$，则矛盾。逐项：
- 由 $R(t)<C\le P_0$：$A=R(t)-1$；且 $R(t)<D_G$。
- 由 (1)：$A-k=R(t)-1-k\ge\min(D_G,\{A_j-m_j\})$。左边 $<D_G$，故 $\min$ 必在某个 $A_j-m_j$ 取到：$\exists j:\ A_j-m_j\le R(t)-1-k$，即 $A_j\le R(t)+m_j-k-1$。
- **情形 $m_j\ge k$（$e_j=m_j-k\ge0$）**：$A_j\le R(t)+e_j-1$。另由 $R(t)+e_j<\min(C,R(s_j))\le R(s_j)$ 得 $R(s_j)-1>R(t)+e_j-1$；由 $R(t)+e_j<C\le P_0$ 得 $P_0-1>R(t)+e_j-1$。因此 $A_j=\min(P_0,R(s_j)-1)>R(t)+e_j-1$，与上界矛盾。
- **情形 $m_j<k$（$e_j=0$）**：$A_j\le R(t)+m_j-k-1<R(t)-1<R(t)$。另 $R(t)<\min(C,R(s_j))\le R(s_j)$，在整数读数序中 $R(s_j)\ge R(t)+1$ ⇒ $R(s_j)-1\ge R(t)$；$P_0>R(t)$ ⇒ $P_0-1\ge R(t)$；故 $A_j\ge R(t)$，矛盾。

两种情形都矛盾 ⇒ (2) 成立。**核对：无符号错、无 ±1 错。** 特别核对 $m_j=k$ 归入第一情形（$e_j=0$）时与第二情形不冲突：$A_j\le R(t)-1$，$P_0-1>R(t)-1$、$R(s_j)-1>R(t)+0-1$（因 $R(t)<R(s_j)$ ⇒ $R(s_j)-1\ge R(t)$>R(t)-1），矛盾同理。

**从 (2) 到 (3)。** $m_j\le k\Rightarrow e_j=0$；$\min(C,\min(C,R(s_j)))=\min(C,R(s_j))$。故 (2) 化为 (3)。**通过。**
**无辅助行**：$d=0$，(2) 成为 $R(t)\ge C$。**通过。**
**"上一章 §1 的上限为零代价"（L20）**：`CrossRowExclusion` §1 第二项允许辅助读到 $m\le n+1$，本行读到 $n$；对应本文记号 $k=n+1$ 时 $m\le k$ ⇒ $e_j=\max(0,m_j-k)=0$。**核对通过。**

#### 逐行核对：式 (2) 的树归纳（§2）

- 叶：若叶标签 $t\in Z$，$R(t)\ge D_Z\ge D$（$D=\min(C,D_Z)$）；若无辅助成功预测，用 (2) 的 $d=0$ 情形 $R(t)\ge C\ge D$。$b=0$。
- 内部结点：设其子结点 $s_j$ 各有 $R(s_j)\ge D-b_j$。由 (2)，
  $$R(t)\ge\min\Big(C,\ \min_j(\min(C,R(s_j))-e_j)\Big).$$
  $\min(C,R(s_j))\ge\min(C,D-b_j)\ge D-b_j$（因 $C\ge D\ge D-b_j$）。故括号中各项 $\ge D-b_j-e_j$；与 $C\ge D$ 取最小，得 $R(t)\ge\min(D,\min_j(D-b_j-e_j))=D-\max_j(b_j+e_j)$。而 $b(T)=\max_j(b_j+e_j)$（对子树的 $b$ 归纳 + 边标定义；从根到叶的最大和）。
- 归纳闭合：$R(t_{\rm root})\ge D-b(T)$。**核对通过；分叉数不进公式（用 min/max 合成），树高不直接进入（用 $b(T)$）。**
- L50 的声明（"这个证明允许先决定成功调用，再事后寻找全部见证…未把整棵树当作可传递给 $G$ 的任意高参数"）正确：$G$ 每次只在其有限输入（标签、前缀深度、低输入）上被调用；树只是 $V$ 中的组合对象。

#### 逐行核对：§3 的 (5)(6)

- (5) 第一式：由 (4) 取 $D=\min(C,D_Z)$：$R(t)\ge D-b$ 对 $t\in H_b(Z)$ ⇒ 以 $D-b$ 为共同下界（读数）。**通过。**
- (5) 第二式：取 $\xi$ 使 $B_\xi<D-b$；若 $t\in H_b(Z)\cap L_\xi$ 则 $R(t)=B_\xi<D-b$ 与 $R(t)\ge D-b$ 矛盾。**通过。**
- L59 的 $H_0$ 闭包断言：$H_0(Z)$ 的树所有边 $e_j=0$（$m_j\le k$），由 (3) 得 $\min(C,R(s_j))$；把有限多个已加入标签同时作辅助时，仍每次成功调用只用有限多个 ⇒ 对应树仍在 $b=0$ 内；并取 $\omega$ 步封闭（每个树有限）。**通�过。**（"在自然数步取并已封闭，继续普通超限迭代不增加元素"——正确：任一"有限"树的高度是有限的。）
- L61 的 "$A\in M\Rightarrow|A|^M<\sigma$"：$A\subseteq H_b(Z)$ ⇒ $\{R(t):t\in A\}\subseteq\{R\ge D-b\}$ 有下界 ⇒ $q[A]$ 不共初 ⇒ 由 `OrderedReadings` (4)（$q[A]\in M$）$|q[A]|^M<\sigma$ ⇒ $|A|^M<\sigma$。**通过。**

#### 逐行核对：**§3 式 (6) 的深挖**（见 §3.2 的专门判定）

结论：**成立（绿）**。要点：$D_f$ 的常界来自"全体 OD 偏函数（作为集合）的首代码在选图前就有统一上界 $T$"这一事实（`HitGaps.md:13`），**不是**来自把 $A$ 的序数参数预先统一；所以选图后拿到 $A$ 仍能拿到 $D_f$。详见 §3.2。

#### 逐行核对：§4

- L74 "若没有任何读数的有限下移共初，则取低于全部 $D-b$ 的同一个读数"：对读数 $D$，$\{D-b\}$ 不共初 ⇒ $\exists z\ \forall b\ D-b\ge r(z)$；取该 $r(z)$。于是 $H_{<\omega}(Z)$ 的所有读数 $\ge r(z)$。**通过。**
- "于是 $H_{<\omega}(Z)$ 仍满足 (5)(6)"：$H_b(Z)$ 共同下界至少 $r(z)$（逐 $b$）；(6) 的证明同 §3 但用共同下界 $E$（$R(f(t))\ge E$，故 $R(t)\ge\min(D_f,E)$，与 $t\to\sigma$ 的共初性矛盾）。**通过。**
- L80 反向：若 $H_{<\omega}(Z)$ 含序型 $\sigma$ 的 $\mathrm{OD}(V_h)$ 集 $A$，则 $\{D-b\}$ 必共初（否则上一条给矛盾）；于是 {D−b} 共初；对 $r(a)\le D$ 的 $a$，$\{r(a)-m\}$ 也共初（$r(a)-m\le D-m$）⇒ `WidthDeadline` §2 的 $N_G$ 存在。**"特别地存在这样的真实历史，因为 $S$ 的读数共初"**：取 $a\in S$ 使 $r(a)\le D$（$S$ 共初）。**通过。** L80 末"这个推论并未给出一条能生成上述大集的规则"诚实。
- L82 "有限表族可以预先合并…换成每个结点随意指定一条带新高序数参数的规则时，已经失去统一常界"：正确（常界 $C$ 与 $D$ 对每条规则/每棵树固定；变化参数时无统一 $C$）。**通过。**
- L84 关于 Lean 文件与"整数版"的注：仅说明，属附录性文字。

#### 判定

**PredictionClosure：0 红灯。** 式 (1)–(3) 代数、式 (4) 归纳、§3 (5)(6)（含深挖）、§4 全部通过；1 条防御性补句黄灯（W-Y7：把"$T$ 覆盖全体偏函数"的引用显式化）。

---

### 2.7　`01_主线/SharpPrediction.md`

**设置（L5）**：改用 $M$ 中双射 $q:\mu\to P$，$\mu=|P|^M$（不要求 $\mu=\sigma$）；前篇单次命中/树下界"只用固定 OD 编号及逆编号，故对这张表原样成立"；§3 起才回到 $\mu=\sigma$。规则不读 $d,e,\Phi$。

#### 精确命题与量词

- **§1（L9–22）**：在外部 $V$ 定义 $F(s)=q^{-1}(a(s))$（有定义，因 $a(s)\in P$；不要求 $F$ 是 OD）。固定 $v,\Phi(h)$ 作普通序数参数；由 `OrderedReadings` (6) 及 $q(F(s))=a(s)$：
  $$\tag{1}\{a(F(s))\}\equiv\{v,\Phi(h),\Phi(a(s))\}=\{v,\Phi(h),w^s_0\}.$$
  L18–22：从辅助行 $s$ 的 $E^s_0,E^s_1$ 可由右投影取得 $w^s_0$；有**单条 OD 规则 $G_*$**，辅助行读到下标 1 的前缀及低序号，枚举 $C(\{v,\Phi(h),w^s_0\})$（序型 $<\delta<h$），其中必有本行 $t=F(s)$ 的首秩 ⇒ 一次成功的 $k=0,m=1$ 调用。
- **L24–32**：若 $R(s)\le P_0$，则 $R(F(s))=r(a(s))=\min(P_0,R(s)-1)=R(s)-1$；于是对每个 $b<\omega$，深度 $b$ 的单支依赖树可取 $t_b=F^b(s)$，$R(t_b)=R(s)-b$；各标签互异，每条边代价恰为 1。
- **L34–38**：$C_*$ 为单次命中引理对 $G_*$ 的常界。先选 $G_*$，再取 $R(s)<\min(C_*,P_0)$ 的任意 $s$，$Z=\{s\}$；上篇 (4) 取 $D=R(s)$ ⇒ 任何用 $G_*$ 从 $\{s\}$ 取得 $F^b(s)$ 的树必 $b(T)\ge b$。结合 (2)：
  $$\tag{3}\min\{b(T):T\text{ 从 }\{s\}\text{ 取得 }F^b(s)\}=b .$$
- **§2（L42–49）**：1（存在读数其全部有限下移共初）$\iff$ 2（存在 $s$，用这条固定 $G_*$、每步最多多读一步的有限次调用，从 $\{s\}$ 所得根标签读数共初）。L47：反向对任何单条固定规则及有共同下界初始族均成立。
- **§3（L53–77）**：在 $\mu=\sigma=(\rho^+)^M$ 下，以下等价：
  - 存在读数的有限下移共初；
  - 存在实际起点 $a$ 的覆盖宽度 $\Lambda(a)=\sigma$；
  - 存在一条固定 OD 规则 + 大小 $\le\rho$ 的 HOD 初始标签集，只预测首秩、每次最多两个辅助行、最多读到下标 1，反复有限次调用可取得 $\sigma$ 中每个标签。
  L61–73 的第二分支：$g(q(\beta),q(l))=q(e_\beta(l))$（$l<\rho$），`ShortRows` §1 给
  $$\tag{4}\Phi(q(e_\beta(l)))\le_*\{b_g,\Phi(q(\beta)),\Phi(q(l))\},$$
  于是 $a(e_\beta(l))\in C^+(\{v,\Phi(h),b_g,a(\beta),a(l)\})$；"另一条固定规则只读两个辅助行的第零项"即可取得 $e_\beta(l)$ 对应目标，**边代价为零**，$b_g$ 是固定序数。
- **§4（L81–100）**：设 §3 三等价成立、$\mu=\sigma=(\rho^+)^M$。固定已合并的规则 $G$；取 $s$ 使 $R(s)$ 有限下移共初且低于"该规则常界、填充界、全部 $R(l)$($l<\rho$) 的**共同下界**"，并要求 $s>d$（尾段单调起点）。$Z=\rho\cup\{s\}$。对任意 $t<\sigma$：
  $$d_s(t)=\min\{b<\omega:R(s)-b\le R(t)\},\qquad c_s(t)=\min\{b(T):T\text{ 从 }Z\text{ 取得 }t\},$$
  $$\tag{5}d_s(t)\le c_s(t)\le d_s(t)+1 .$$
  L92–96：下界用 (4)（初值 $R(s)$）；$t\le s$ 时两者皆 0；否则置 $b=d_s(t)$，有 $R(F^{b+1}(s))=R(s)-b-1<R(t)$，由尾段单调性 $F^{b+1}(s)>t$，先用 $b+1$ 次一步调用再用一次零代价枚举。L98：若 $\mu=(h^+)^M$，§5 of WidthDeadline 自动满足假设，$\rho=h$，可只从单个标签 $s$ 出发（把表改为 $g(q(\beta),l)=q(e_\beta(l))$，$l<h$ 为低输入；零代价枚举只读一个辅助行的第零项）。L100：最小代价是"存在真实命中的依赖树"，未给判别算法。

#### 逐行核对

1. **§1 的式 (1) 与 $G_*$。**
   - `OrderedReadings` (6)：$r(A(x))=\min\{r(\Phi(h)),r(v),r(x)-1\}$（这里 $x$ 是标签）。取 $x=a(s)=q(F(s))$：$A(a(s))=a(a(s))=a(F(s))$（因 $q(F(s))=a(s)$）。得 $\{a(F(s))\}\equiv\{v,\Phi(h),\Phi(a(s))\}$，即 (1)。$\Phi(a(s))=w^s_0$（$w_0=\Phi(u_0)$、$u_0=a(s)$）。**通过。**
   - "从辅助行 $s$ 的 $E^s_0,E^s_1$ 可由右投影取得 $w^s_0$"：这是已接受上游（`RightMap` §4 的 $w_i\in C(w_n)$、`HitGaps`/`ShortRows` 的投影与引理 G 型论证）。核对：目标 $w^s_0$ 由辅助行的首超滤子 $E^s_0$（给出 $u_0=a(s)$）经 $\Phi$ 投影可得所需秩；无论用哪个先例，"固定辅助行的前缀"已足够得到 $w^s_0$，而 $G_*$ 只要求"读到下标 1 的前缀"（更富余）。**通过（对上游的引用正确）。**
   - "C({v,Φ(h),w_0^s}) 序型小于 δ<h"：`HitGaps` 型 $\operatorname{otp}C(A)<\delta$；由 (1) $a(F(s))$ 与三个参数"共同固定等价"⇒ 在该 $C(\cdot)$ 中。**核对通过：**"其中必有本行 $t=F(s)$ 的首秩"——本行目标 $a(t)=a(F(s))$，故目标 $\in$ 枚举值域；枚举由固定低序号（低输入）遍历 ⇒ 一次成功的 $k=0$ 调用（本行无前缀、辅助读到下限 1，$m=1$）。**通过。**
   - "规则可以忽略本行标签。外部说明哪个标签被命中与规则计算出该标签是两回事"：诚实的"存在式命中"（§1 的措辞是"存在一次成功调用"而非"可判定"）。**通过。**
2. **§1 的 (2) 与 (3)。**
   - $R(s)\le P_0$ ⇒ $r(a(s))=\min(P_0,R(s)-1)=R(s)-1$：`OrderedReadings` (6) 的 $R(t)-1$ 项，且 $R(s)-1<P_0$（$R(s)\le P_0$ ⇒ $R(s)-1<P_0$，整数序）。故 $R(F(s))=R(s)-1$。迭代：$R(F^b(s))=R(s)-b$ 始终 $<P_0$（$b$ 有限，$R(s)\le P_0$ 足够：$R(s)-b<P_0$）。**通过。**
   - 树的存在：$s,F(s),\dots,F^b(s)$ 链，每步 $G_*$ 一次 $k=0,m=1$ 调用，$e_j=\max(0,1-0)=1$，$b(T)=b$。**通过。**
   - (3) 的下界：$R(s)<\min(C_*,P_0)$、$Z=\{s\}$，$D=\min(C,D_Z)=\min(C_*,R(s))=R(s)$（$R(s)<C_*$）。对任何从 $\{s\}$ 取得 $F^b(s)$ 的树，$R(F^b(s))\ge R(s)-b(T)$。$R(F^b(s))=R(s)-b$ ⇒ $b(T)\ge b$。**通过。**
   - 结论：最小值 $=b$（上界由链、下界由 (4)）。**核对通过。**
3. **§2 的两向。**
   - $1\Rightarrow2$：若某读数 $B$ 的有限下移共初，取 $s$ 使 $R(s)<\min(B,P_0,C_*)$（`OrderedReadings` §3：$I$ 无最小读数 ⇒ 可取）。则 $\{R(s)-b\}$ 共初（$\le B-b$），且 $R(F^b(s))=R(s)-b$（需 $R(s)\le P_0$），$G_*$ 链可达 ⇒ 2。**通过。**
   - $2\Rightarrow1$：设 (1) 不成立（每个读数的有限下移有共同下界）。取 $E=\min(C_*,D_Z)$（$Z$ 的共同下界 $D_Z$）。由 (4) 的 $D=\min(C_*,D_Z)=E$（$C_*$ 与单点读数的较小者）得 $R(\text{root})\ge E-b(T)$；$b(T)$ 可取任意有限值（若 2 成立则根读数共初，$b(T)$ 可大）⇒ $\{E-b\}$ 有共同下界 $G$（由 1 失效）⇒ 所有根读数 $\ge G$ ⇒ 不共初，矛盾。**通过。** "对任何单条固定规则及有共同下界初始族均成立，不要求每步只多读一步"：同型（$b(T)\in\omega$ 全体）。**通过。**
4. **§3 的等价与 $b_g$。**
   - "前两项由宽度等价式 (5) 和实际首秩读数共初得到"：`WidthDeadline` (5) 给 $W(\vec a)=\sigma\iff\{r(a)-n\}$ 共初；`ActualWidths` §2 的 $W=\Lambda$。**通过。**
   - "第三项推出第一项用 §2 反向及 HOD 小于 $\sigma$ 的标签集有共同读数下界"：$Z\in M$、$|Z|^M\le\rho<\sigma$，读数不共初。**通过。**
   - $1\Rightarrow3$ 的构造两步验证：
     - (4) 来自 `ShortRows` §1 (1)：$\{\Phi(y)\}\le_{\{t\}}\{b_g\}\cup\{\Phi(x):x\in\operatorname{ran}\vec x\}$，其中 $y=g(q(\beta),q(l))$、$\vec x=(q(\beta),q(l))$。
     - $a(e_\beta(l))\in C^+(\{v,\Phi(h),b_g,a(\beta),a(l)\})$：由 `OrderedReadings` (6) 的等价族，$a(\beta),a(l)$ 与 $\{\Phi(q(\beta)),\Phi(q(l))\}$ 共同固定等价（各自 $\{a(x)\}\equiv\{\Phi(h),v,\Phi(q(x))\}$），把 $\Phi(q(e_\beta(l)))$ 的固定条件通过 (4) 合并。**通过。**
     - 规则：读两个辅助行第零项（$a(\beta),a(l)$），枚举 $C^+(\{v,\Phi(h),b_g,a(\beta),a(l)\})$ 的 $I$ 内元素；**$k=0$（不读本行）**，$m_j=0\Rightarrow e_j=0$，边代价 0。**通过。**
   - "从第一项选取 $s$ 使 (2) 的读数共初"：用 §1 的 (2)（$G_*$ 链），$Z=\rho\cup\{s\}$：先取全部 $F^b(s)$，无界（读数共初 ⇒ 若有界 $\gamma<\sigma$，则由 `OrderedReadings` (4) 不共初）。目标 $t$：取 $\beta=F^b(s)\ge t$（共尾），$t\le\beta\Rightarrow\exists l<\rho\ (e_\beta(l)=t)$（$e_\beta:\rho\to\beta+1$ 满射）。**通过。** L75 "每个单独目标只需有限次调用，未要求一棵有限树同时覆盖所有目标"：正确。
   - L77 "在本节假设下，若能独立排除这种有限生成，就会排除顶端宽度分支。反过来，构造出有限生成只会给出共初性和时限"：诚实。
5. **§4 的 (5) 与证明。**
   - $d_s(t)$ 存在（$\{R(s)-b\}$ 共初）；$c_s(t)$ 存在（§3 每个 $t$ 可取得，单目标有限树）。**通过。**
   - $d_s(t)\le c_s(t)$：树 (4) 取 $D=\min(C,D_Z)=\min(C \text{ of } G,\ D_Z)$。这里的 $G$ 是"已合并的规则"（$G_*$ + 零代价规则），其单次常界 $C$ 与 $Z$ 的共同下界 $D_Z$。$D_Z=R(s)$（$R(s)$ 低于全部 $R(l)$、且 $R(s)\le R(s)$）⇒ $D=R(s)$（$R(s)<C$）。得 $R(t)\ge R(s)-c_s(t)$ ⇒ $c_s(t)\ge d_s(t)$。**通过。**
   - "若 $t\le s$：第零项枚举分支给 $c_s(t)=0$（$e_s: \rho\to s+1$ 满射，$t\le s$）；$d_s(t)=0$ 由 $R(t)\ge R(s)$（尾段单调性 (1)，用 $s\ge d$）。**通过。**
   - $t>s$ 情形：由 $d_s(t)$ 最小性 $R(s)-(b-1)>R(t)$（$b\ge1$）与 $R(s)-b\le R(t)$，在整数读数序（离散性：$x\le y<x+1\Rightarrow y=x$）得 $R(t)=R(s)-b$，故 $R(s)-b-1<R(t)$。又 $R(F^{b+1}(s))=R(s)-b-1$（需 $R(F^{b+1}(s))\le P_0$：$R(s)\le P_0$ 充分）。若 $F^{b+1}(s)\le t$，由 (1)（$t\ge d$）$R(F^{b+1}(s))\ge R(t)$，矛盾 ⇒ $F^{b+1}(s)>t$。于是 $b+1$ 次一步调用得 $F^{b+1}(s)$，再用零代价枚举（$\beta=F^{b+1}(s)\ge t$，$e_\beta$ 满射）得 $t$：$c_s(t)\le b+1=d_s(t)+1$。**通过（但离散性未明写，W-Y8）。**
   - "若 $F^b(s)\ge t$ 则已可取到下界"：省去一步零代价，$c_s(t)\le b$。**通过。**
   - L96 "未证明每个目标都能取到下界"：诚实。
6. **§4 的 $\mu=(h^+)^M$ 特例（L98）。**
   - `WidthDeadline` §5 给 $\mu=(h^+)^M$ 时自动满足 §4 开头的假设（$R(s)$ 的有限下移共初）；$\rho=h$。$g(q(\beta),l)=q(e_\beta(l))$ 中 $l<h$ 是低输入 ⇒ `ShortRows` §1 的 (1) 的"$t$"（低输入，序列无读数）；"只读一个辅助行的第零项"即辅助标签 $\beta$ 的 $a(\beta)$（$m_j=0$）。"不需要预置 $l$ 对应的历史"：$l$ 是低输入，不是辅助标签。**通过。**
   - "先固定这条修改后的规则，再按本节开头取 $s$，式 (5) 原样成立"：因 $G$ 换成修改版，常界 $C$ 变，但 $s$ 的选取依赖它（本节开头"先固定已合并的规则 $G$，再取 $s$"），无循环。**通过。**
   - L100 的声明（最小代价指存在真实命中的依赖树；未给判别算法；未使整批超滤子从首秩唯一恢复）：诚实。

#### 判定

**SharpPrediction：0 红灯。** 2 条黄灯（W-Y8 离散性；W-Y9 取 $s$ 的存在性补句）。

---

## 3　四个焦点问题的专门判定

### 3.1　`WidthDeadline` 的量词次序（逐字引文 + 形式化）

**要证型**（与 `BoundedCuts.md:33–34` 的箱式一致）：
```
∀G∈OD ∃N_G ∀a ∀n≥N_G  第 n 步无未来命中
```
（$a$ 遍历同一对图的实际起点。）

**文中原话**（`WidthDeadline.md:45`）：
> "左侧严格小于第二个候选，因此命中要求 $D_G\le r(a')-n-1$。取 $N_G$ 使 $r(a)-N_G<D_G$ 即可。表与 $N_G$ 都不依赖 $a'$。若 $a=h$ 满足 (3)，由[首次移动位置 §1](FirstMovement.md)的共同下界关系 $r(a')\le r(h)$，便涵盖所有实际首秩。"

**形式化核对**：
1. 化简表给 $D_G$（只依赖 $G$、固定见证）；表界（`OrderedReadings` (3)）给命中 $\Rightarrow D_G\le r(a')-n-1$。
2. $a$ 取 $h$；假设 (3)：$\{r(h)-m\}$ 共初 ⇒ 存在 $N_G$ 使 $r(h)-N_G<D_G$。$N_G=n_G(D_G,h)$，**不含 $a'$**。
3. 若 $n\ge N_G$ 且 $r(a')\le r(h)$：$D_G\le r(a')-n-1\le r(h)-n-1\le r(h)-N_G-1<D_G$，矛盾。
4. 覆盖性：`FirstMovement` §1 的 $L_p(A)\le L_p(h)$ 给读数层面 $r(a')\le r(h)$（所有实际首秩 $a'$）。故 $a'$ 遍历所有实际起点。
⇒ 得 $\forall G\ \exists N_G\ \forall a'\ \forall n\ge N_G$；**$N_G$ 不依赖 $a'$，量词次序成立。**
唯一的表述隐患：§2 的陈述里同一字母 $a$ 既作上界参数又（在箱式中）作被遍历变量。建议在箱式中记 $a_0=h$ 或加一句说明。不构成证明缺口。

**$|P|^M=(h^+)^M$ 的完整链条（`WidthDeadline` §5 L85–93）**：
1. 定义与 `OrderedReadings` (4)：$h<\sigma\le\mu$（$\sigma$ 是 $M$-基数）。
2. 假设 $\mu=|P|^M=(h^+)^M$ ⇒ $\sigma=(h^+)^M$（$h$ 与 $(h^+)^M$ 之间无 $M$-基数）。
3. $\sigma=(h^+)^M$ ⇒ $\sigma$ 在 $M$ 中正则（后继基数，$M\models\mathsf{AC}$）。
4. `ActualWidths` (1)：$h<W(\vec z)\le\mu=\sigma$；$W$ 是 $M$-基数 ⇒ $W(\vec z)=\sigma$。
5. ⇒ $\operatorname{cf}^M W(\vec z)=\operatorname{cf}^M\sigma=\sigma$。
6. `WidthDeadline` §3 (4) 第一条（$x=h$，$W(\vec h)=W(\vec z)$，L49）⇒ $\{r(h)-n\}$ 共初。
7. §2 取 $a=h$（满足 (3)）+ `FirstMovement` $r(a')\le r(h)$ ⇒ $\forall G\exists N_G\forall a'\forall n\ge N_G$。
**闭合，无缺环。**

### 3.2　`PredictionClosure` §3 式 (6) 的深挖（重点，结论：**绿**）

**要证**：$A\subseteq H_b(Z)$ 且 $A\in\mathrm{OD}(V_h)$ ⇒ $\operatorname{otp}(A)<\sigma$。
**质疑点**：文中的证明（L68）对一个假定的 $A$ 用其定义构造 $f:\sigma\to A$，并宣称"此处只对一个假定的 $A$ 使用其定义，不需要把所有序数参数提前统一"。但 $f$ 的定义可能用任意高的序数参数；`OrderedReadings` §2 (3) 的常界 $D_f$ 要在选两图之前由 $T$ 打包的代码确定。若 $A$ 的序数参数出 $T$ 的覆盖范围，选图后是否还有 $D_f$？

**逐层检查**：

**(i) $T$ 的取法覆盖了什么？** `HitGaps.md:13`（原文）：
> "考虑所有 OD 的部分函数 $g:I\times h\rightharpoonup I$。它们构成一个集合。用集合满足关系为每个 $g$ 取一个首定义代码 $c_g$，编码定义所在高度、公式和有限序数参数。加入填充使 $c_g>H$，保留分量不超过代码的绝对编码。替代给出所有代码的共同严格上界 $T$。在选图前令 $T$ 也超过前篇所需的界。"

关键：被取代码的对象是**全体偏函数** $\{g:I\times h\rightharpoonup I\}$（这是 $\mathcal P(I\times h\times I)$ 的一个子集，是**集合**；"由序数定义"只是它的一个子集，仍是集合）。$g\mapsto c_g$（取首定义代码）是定义在集合上的函数；由 **替换** $\{c_g\}$ 是序数集，有上界 $T$。这里 $\{c_g\}$ 的上界与"参数多大"无关：参数 $<\omega$ 或"高"都在 $c_g$ 里被编码、而 $c_g$ 仍落在一个集合中。

**(ii) $D_f$ 需要什么？** `OrderedReadings` §2 (3) 对"固定 OD 表" $g$ 给 $b_g\in S$ 与常界 $r(b_g)+1$，其中 $b_g=\rho_h(U^e_{\pi(k,d(c_g))})$。这只需要：$c_g\le T$（使 $d(c_g)$ 在 $e$ 的定义域内、$\pi(k,d(c_g))$ 已补足），以及图 $d,e$ 已固定。选图前 $T$ 的作用就是保证对**每一个** $g$ 都成立。

**(iii) $f$ 的"读回表" $g_f$ 是谁？** $A\in\mathrm{OD}(V_h)$：$A$ 由某个固定公式 + 有限序数参数 $\vec\beta$ + 一个 $V_h$ 参数 $v$ 定义。$A$ 的递增枚举 $f:\sigma\to A$（$A\subseteq H_b(Z)\subseteq\sigma$）由同一 $\vec\beta,v$ 定义（$f(t)$ = $A$ 的第 $t$ 个元素）。"从 $q(f(t))$ 和 $v$ 读回 $q(t)$"的运算：在 $t$ 由 $f(t)$ 的 $A$-位置给出（$t=\operatorname{otp}(A\cap f(t))$，或 $t=f^{-1}(f(t))$）。这是**一个具体的 OD 偏函数** $g_f:I\times h\rightharpoonup I$（把 $v$ 的层号与位置编成 $i<h$）。即使 $\vec\beta$ 任意高，**$g_f$ 作为集合仍是那个偏函数集合的成员** ⇒ 其首代码 $c_{g_f}\le T$ ⇒ $D_f:=r(b_{g_f})+1$ 在选图后（以及在任何时刻）都存在，且**只依赖 $g_f$（即 $A$ 的定义），不依赖是否预先统一**。

**(iv) 论证的结构（不要求"选图前统一 $\vec\beta$"）**：给定 $A$（可能选图后才给）：
- 设 $\operatorname{otp}(A)=\sigma$；取 $f:\sigma\to A$ 的递增枚举（OD(V_h)）。
- 表 $g_f$ 固定 ⇒ $D_f$ 存在（不论 $\vec\beta$ 多大）；`OrderedReadings` (3)：$\forall t<σ$，$R(t)\ge\min(D_f,R(f(t)))$。
- 由 $A\subseteq H_b(Z)$ 与 (4)（$D=\min(C,D_Z)$）：$R(f(t))\ge D-b$。
- 于是 $\forall t<σ:\ R(t)\ge\min(D_f,D-b)$（固定读数）—— $\{R(t):t<σ\}$ 有共同下界。
- 但 $q[\sigma]$ 在 $M$ 中大小 $\sigma$ ⇒ 由 `OrderedReadings` (4) 其读数共初，矛盾。
**因此 $\operatorname{otp}(A)<\sigma$。**

**(v) 反例尝试（为什么失败）**：
- *尝试 1*：令 $A$ 用"极晚"的序数参数 $\vec\beta$，希望 $c_{g_f}>T$。**失败**：$T$ 是对**全体**偏函数（一个集合）的代码上界；$g_f$ 是其中一个偏函数，故 $c_{g_f}\le T$，不管 $\vec\beta$ 多大。（若 $T$ 是"对预先列出的有限个公式/有界参数"取的，则此论证会失败——但 `HitGaps` §1 明确是全体偏函数集合。）
- *尝试 2*：$D_f$ 可能在选图时未定，因为 $\vec\beta$ 未预知。**失败**：$D_f$ 由 $g_f$ 的首代码定义；首代码 $\le T$ 是选图时已保证的；$D_f$ 只需在拿到 $A$ 后（外部）取用，不需要在选图前"点名"它。
- *尝试 3*：怀疑 v∈V_h 的低输入编码要在 $T$ 之前定。**失败**：$v$ 经层号+位置 $\to i<h$ 的编码由 `ShortRows` §1/§3 的同一 $h$ 封闭程序给出（已在选图的高度要求里）。$g_f$ 的编码参数里可以含 $v$ 的编码（$h$ 内的序数），不影响 $c_{g_f}\le T$。
- *尝试 4*：$\operatorname{otp}(A)=\sigma$ 但 $A$ 不是序数集（$\operatorname{otp}$ 对任何集合有定义）。这里 $A\subseteq H_b(Z)\subseteq\sigma$，是序数集 ✓；$f:\sigma\to A$ 的递增枚举唯一存在 ✓。

**(vi) 措辞的可加强处（W-Y7）**：建议在 L68 后加一句：
> "（这里 $D_f$ 来自 `OrderedReadings` §2：$T$ 在选图前已超过**全体** OD 偏函数 $g:I\times h\rightharpoonup I$（作为集合）的首定义代码——见 `HitGaps` §1；故 $A$ 的序数参数不被预先统一也不影响 $c_{g_f}\le T$。）"

**结论：式 (6) 成立；"不需要把所有序数参数提前统一"这句话是对的。**

### 3.3　`BoundedCuts` 的最小见证与无 AC

- 见 §2.3 第 5 点。要点重述：
  - 公式可数、语言固定编号 ⇒ 用一个编号 $n<\omega$ 把"全部存在公式的最小见证"合并成**一个** OD 偏函数 $F(n,\vec a,v)$（把 $n$ 放进输入）。
  - $\mathfrak A$ 的论域是 $\sigma$ = 序数，良序；最小见证 = 序数中满足 $\exists y$ 的最小 $y$，由序数最小原理取得，**不用 AC**（也不是"从非空集选一个"，而是取唯一的最小元）。
  - (1) 是全称式 $F[X_\xi^{<\omega}\times V_h]\subseteq X_\xi$；给定 $F$ 后的 $\xi_F$ 对所有 $n,\vec a,v$ 一次封闭；无须对可数多个公式取上确界（也不需要 $\nu$ 的正则性；$\omega\subseteq X_\xi$ 由 $i_\xi\to\sigma$ 最终保证）。
  - 函数符号亦同（或把求值纳入 $F$ 的 $n$ 编号）。
- 若有人质疑"$\mathfrak A\restriction X_\xi\prec\mathfrak A$ 需要 $X_\xi$ 非空/闭合"：$X_\xi$ 无界 ⇒ 非空；函数符号闭合由 (1) 给。**通过。**

### 3.4　$|P|^{\mathrm{HOD}}=(h^+)^{\mathrm{HOD}}\Rightarrow$ 统一时限（完整链）

见 §3.1 末的 7 步；此处再点出每步用的原文位置：
- 步 1–2：`RegularCuts` 定义 / `OrderedReadings` (4)（L64）给 $h<\sigma\le\mu$；`WidthDeadline` L91–93 明写。
- 步 3：$M=\mathrm{HOD}\models\mathsf{AC}$ 的标准事实（后继基数在 $M$ 中正则）；`WidthDeadline` L69 只用 $\sigma$ 在 $M$ 内正则。
- 步 4：`ActualWidths` (1)（L38）$W(\vec z)\le\mu$、$h<W(\vec z)$；$W$ 是 $M$-基数（定义 $W$ = min 基数）。
- 步 5–6：`WidthDeadline` L49（$W(\vec h)=W(\vec z)$）+ §3 (4) 第一条（L59–63）。
- 步 7：`WidthDeadline` §2 (L45) + `FirstMovement` §1。
**无隐藏假设；"这个特例没有另用 $\alpha(h)=\mu$ 或 $\sigma=\mu$ 作为前提"（L93）核对正确：$\sigma=\mu$ 是由 $\sigma$ 的 $M$-基数性与 $h<\sigma\le(h^+)^M$ 自动逼出来的，不是额外假设。**
补充核对：`WidthDeadline` L95 的反向"在 $\mu=\sigma=(\rho^+)^M$ 下若某条规则对某个实际起点命中无穷次，必有 $W(\vec z)\le\Lambda(a)\le\rho$"——由 §2 的逆否 + (5) 的否定 + `ActualWidths` (1) 的单调性；"若每个实际起点都允许规则无穷命中，则 (5) 对所有 $x\in I$ 失败"——由 §2 的逆否 + §2 (2)，一致。**通过。**

---

## 4　逐条依赖清单（含是否用选择）

> 记号："AC?" = 是否用到外部选择（$V$ 上的 AC/DC）；"M-AC" = 仅用 $M=\mathrm{HOD}\models\mathsf{AC}$ 的内部事实（$M$ 的构造本身给出）；"ZFC 内" 等。

| 结论 | 依赖（主） | 用选择？/ 说明 |
|---|---|---|
| RegularCuts §1 (1) | `OrderedReadings` §2 (3)、§3 (4)；ShortRows §1 的 $V_h\to h$ 分层编码；$\sigma^{<\omega}$ 与 $V_h$ 均集合；替代 | 无外部 AC；用 $q$ 编码（$q\in M$ 单射） |
| RegularCuts §2 $\theta_\xi$ 正则 / 奇异 | (1)（含"$\sigma$ 作常元"的加强）；$M$ 中规范首共尾映射、$M$ 中前驱基数/$\operatorname{cf}^M$ 的 OD 性；$M\models\mathsf{AC}$ | 无外部 AC；M-AC（初始性一步） |
| RegularCuts §3 (3)(4)、结构 | (1)(2)；闭性/无界性的 $M$–$V$ 绝对性；一致 OD 的族（单一公式） | 无；不需对 $\theta$ 逐个选（一个公式） |
| RegularCuts §5 | (5) 的 $c$；`ShortRows` §6 的 $\operatorname{cf}^V\gamma=\operatorname{cf}^V\sigma$（同型论证）；$\nu$ 正则；$B_\xi$ 共初 | 递归取最小行号/最小序数 ⇒ 无 AC |
| WidthDeadline §1 (1)(2) | $\sigma=(\rho^+)^M$ 的规范满射 $e_t$；`OrderedReadings` (3)(4)；读数序全序 | 无 |
| WidthDeadline §2 | `ShortRows` §3 的化简表；`OrderedReadings` (3)；(3) 的共初性；`FirstMovement` §1 $r(a')\le r(h)$ | 无（$N_G$ 仅依赖 $G,h$） |
| WidthDeadline §3 (4) | $\operatorname{cf}^M W=\sigma$ 的 $M$ 映射 $c$；`OrderedReadings` (3)(4)；`OrderedReadings` (5) 的 $W$ | 无 |
| WidthDeadline §4 (5)、整批覆盖 | (4)；$\mu=\sigma$ 的 $p$ 双射；§1 (2) 仿射；$Y\in M$ 有界初段 | 无 |
| WidthDeadline §5 | `ActualWidths` (1)；$\alpha(h)\le W(\vec z)\le\mu$；定义 $\sigma$ | 无 |
| BoundedCuts §1 (B) 三等价、$q$-无关 | 定义；`OrderedReadings` §2（OD 双射的共同界）；`OrderedReadings` (4) | 无 |
| BoundedCuts §2 | (B)；`OrderedReadings` (4)、§1 (2)；`RegularCuts` (1) | 无 |
| BoundedCuts §3 无界真子结构 | `RegularCuts` (1) 的闭包；可数语言固定编号；$\sigma$ 的序数良序取**最小见证**（Tarski–Vaught） | **无 AC**（序数最小元，非选择） |
| BoundedCuts §4 | `WidthDeadline` §3 证明、`RegularCuts` §2 | 无；$\sigma$ 的 $M$-正则性来自 $\operatorname{cf}^M W=\sigma$ |
| ReadingLayers §1 | `OrderedReadings` (3)（两张表）、π 配对、$e$ 的 OD 单射 / 递增枚举 | 无 |
| ReadingLayers §2–§4 | (1)；`RegularCuts` §3 的"小集最终 $\subseteq X_\xi$"；一致 OD 的族；$M$ 内取并 | 无 |
| CrossRowExclusion §1 | `OrderedReadings` (6)(2)；`ShortRows` §3；B_ξ 尾段；填充常量读数 | 无 |
| CrossRowExclusion §2 | ReadingLayers §2；(1)；`OrderedReadings` (4) | 无 |
| CrossRowExclusion §3 | `ParentIntervals` §2 的孪生分支；$B_\xi$ 共初 + $\nu$ 正则；最小 $\xi$ | 无 AC（取最小） |
| CrossRowExclusion §4 | `BoundedCuts` §4 的 $t_n$；`WidthDeadline` §2 (3)；(1) 的尾界 | 无 |
| PredictionClosure §1 | `ShortRows` §3；`OrderedReadings` (3)(6)；读数序（torsor） | 无 |
| PredictionClosure §2 | (2)；(4) 的树归纳（$V$ 中有限树） | 无 |
| PredictionClosure §3 (5) | (4)；$D$ 是读数（"下界再减自然数仍是读数"）；`OrderedReadings` (4) 的否定 | 无 |
| **PredictionClosure §3 (6)** | (4)、(5)；`OrderedReadings` §2 (3) 的常界（对**每个** OD 偏表）；`HitGaps` §1 的 $T$（对全体偏函数集合的首代码上界 ⇒ 选图前已统一） | **无 AC**；关键：$T$ 覆盖全体偏函数（集合），不靠预先统一参数 |
| PredictionClosure §4 | (5)(6)、`WidthDeadline` §2 | 无 |
| SharpPrediction §1 | `OrderedReadings` (6)；`RightMap` 的投影（$w_0$）；C(·) 序型 $<\delta$；`PredictionClosure` (1)(4) | 无 |
| SharpPrediction §2 | (2)、(4) | 无 |
| SharpPrediction §3 | `WidthDeadline` (5)；`ActualWidths` $W=\Lambda$；`ShortRows` §1 (1)；`OrderedReadings` (6) | 无（$e_\beta$ 为 $M$ 中规范满射） |
| SharpPrediction §4 | §3；`WidthDeadline` (1)；§1/§2；(5) 的树 | 无；仅用 "取最小 $b$" |

---

## 5　黄灯补丁清单（9 条，全部不改变任何结论）

> 按精确到文件名 + 行号给出，附可直接粘贴的语句。

- **W-Y1（低）`RegularCuts.md:37`** —— 措辞与事实相反。原文：
  > "若 $\theta_\xi$ 为后继序数，求前驱得到 $X_\xi\cap\theta_\xi$ 中一个不小于 $i_\xi$ 的点，违反 (2)。"
  实际推得的是 $\delta=\theta_\xi-1\in X_\xi\cap\theta_\xi=i_\xi$，故 $\delta<i_\xi$，再由 $\theta_\xi=\delta+1$ 得 $i_\xi<\theta_\xi\le i_\xi$。建议改写为：
  > "若 $\theta_\xi$ 为后继序数，前驱 $\delta=\theta_\xi-1\in X_\xi$（$\theta_\xi=\sigma$ 时用常元），故 $\delta\in X_\xi\cap\theta_\xi=i_\xi$，于是 $\delta<i_\xi$；但 $\theta_\xi=\delta+1>i_\xi$，矛盾。"
- **W-Y2（低）`RegularCuts.md:37`** —— "由 $\operatorname{cf}^M\theta_\xi=\theta_\xi$ 也就得到初始性" 缺一句 $M$ 内 AC 事实。建议加：
  > "（$M=\mathrm{HOD}\models\mathsf{AC}$：$\theta$ 非 $M$-基数则 $|\theta|^M=\rho<\theta$ 有满射到 $\theta$，故 $\operatorname{cf}^M\theta\le\rho<\theta$。）"
- **W-Y3（低）`RegularCuts.md:86`** —— "可行性用 $\operatorname{cf}^V\gamma=\operatorname{cf}^V\sigma=\nu$" 缺出处。建议加：
  > "（$\operatorname{cf}^V\gamma=\operatorname{cf}^V\sigma$ 由 $M$ 中严格增共尾映射双向比较得到，同 `ShortRows` §6；见其 L123。）"
- **W-Y4（低，字面错位）`WidthDeadline.md:25`** —— "在正则基数定位中 $X_\xi=i_\xi$ 在尾段成立" 应改为 "$X_\xi\cap\theta_\xi=i_\xi$ 在尾段成立"（`RegularCuts` §2 (2)）。
- **W-Y5（低）`BoundedCuts.md:60`** —— "由首次缺失序号定位出的 $\theta_\xi<\sigma$ 为共尾多 HOD 正则基数" 缺一步。建议加：
  > "（若 $\theta_\xi=\sigma$，则由 `RegularCuts` (2) 得 $X_\xi=i_\xi$ 在 $\sigma$ 中有界，与 (B) 失败时 $X_\xi$ 无界矛盾；故 $\theta_\xi<\sigma$，共尾由 $i_\xi<\theta_\xi$ 即得。）"
- **W-Y6（低）`BoundedCuts.md:27`** —— "只有 $X_\xi=i_\xi$ 时才能直接将两者等同" 建议写明："这里'两者'指 $s_\xi=\sup X_\xi$ 与 $i_\xi$；当 $X_\xi$ 恰为初段 $i_\xi$ 时 $s_\xi=i_\xi$，一般不等同。"（属措辞，无需改逻辑。）
- **W-Y7（中，防御性）`PredictionClosure.md:68`** —— 在"存在常界 $D_f$"后补一句引用（见 §3.2 (vi)）：
  > "（$T$ 在选图前已超过全体 OD 偏函数 $g:I\times h\rightharpoonup I$（作为集合）的首定义代码——`HitGaps` §1；因此 $A$ 的序数参数不被预先统一也不影响 $c_{g_f}\le T$。）"
- **W-Y8（中）`SharpPrediction.md:94`** —— "$R(F^{b+1}(s))=R(s)-b-1<R(t)$" 用到读数序的离散性。建议在 L92 附近补：
  > "（由 $b=d_s(t)$ 的最小性得 $R(s)-(b-1)>R(t)\ge R(s)-b$，而读数序以整数差离散（$x\le y<x+1\Rightarrow y=x$），故 $R(t)=R(s)-b$。）"
- **W-Y9（低）`SharpPrediction.md:81`** —— 取 $s$ 的存在性：建议补：
  > "（若 $B$ 的有限下移共初，则 $B-m$ 的有限下移仍共初，且 $B-m$ 仍是某个 $R(s)$；取 $m$ 够大即可同时低于所述共同下界与 $P_0$。）"

> 计数说明：W-Y1/W-Y2/W-Y3 属 RegularCuts（3 条），W-Y4 属 WidthDeadline（1 条），W-Y5/W-Y6 属 BoundedCuts（2 条），W-Y7 属 PredictionClosure（1 条），W-Y8/W-Y9 属 SharpPrediction（2 条），共 **9 条**（§1.1 的逐篇表与合计均为 9 条）。

---

## 6　精确缺口或反例（本轮未发现红灯）

**未发现红灯，也没有找到反例。** 下面记录几条"对抗性尝试"及其失败原因，供后续复核：

1. **能否用 $A$ 的高序数参数击穿 §3 (6)？** 见 §3.2 (v)：$T$ 覆盖的是全体偏函数（集合），$c_{g_f}\le T$；失败。
2. **能否把 $N_G$ 依赖到 $a$（被遍历起点）？** 见 §3.1：$N_G$ 由 $a=h$ 与 $G$ 定，$r(a')\le r(h)$ 覆盖全部起点；失败。
3. **BoundedCuts 的无界分支是否需要 AC 取最小见证？** 见 §3.3：最小见证在序数良序 $\sigma$ 上取；合并全部公式用编号 $n<\omega$ 进同一个偏函数；**不用 AC**；失败。
4. **WidthDeadline §3 (4) 是否需要 $W$ 在 $M$ 中正则？** 否：第一条只用 $\operatorname{cf}^M W=\sigma$，第三条（L59）未用 $W$ 的正则性（L63 明说"这里没有要求 $W$ 在 $M$ 中正则"）；失败。
5. **ReadingLayers §1 的 $e$ 是否需为 OD 才成立？** 文中明设"固定 OD 单射 $e:\sigma\to\sigma$"；对递增枚举（大集 $A$ 的）该条件成立（A∈M，枚举 OD）；失败。
6. **SharpPrediction 的 $G_*$ 会不会依赖外部选择？** 不：$C(\cdot)$ 的枚举与低输入遍历都按固定低序号；$F(s)=q^{-1}(a(s))$ 只在外部声明，规则可忽略本行标签（"外部说明哪个标签被命中与规则计算出该标签是两回事"）；失败。
7. **BoundedCuts §3 的"可数语言的统一编码在晚行一次全部封闭"是否真的一次？** 是：把公式编号 $n$ 放进同一个 $F$ 的输入，故 (1) 的一个 $\xi_F$ 同时覆盖所有 $n$（$\omega\subseteq X_\xi$ 最终）；不需要 $\nu$ 正则性来合并可数多个 $\xi$；失败。

**除 §5 的措辞/引用级补句外，未发现实质缺口。**

---

## 7　是否建议向 Gemini 申请升级汇报给 GPT

- **不建议打断 GPT 主线的第 27 轮推进**：本批（W）对第 23–24 轮 7 篇的结论是 **0 红灯**；`PredictionClosure` §3 式 (6) 与 `WidthDeadline` 量词次序两个最被担心的点均为**绿**。
- **建议（随批转交、不单独升级）**：把 §5 的 9 条补句（尤其 W-Y4 的字面错位、W-Y7 的关键引用补句、W-Y8 的离散性、W-Y9 的存在性）作为"可引用性补丁"交给 Gemini，由 Gemini 汇总后并入下一轮开头顺手修补；这些补丁不改动任何定理表述。
- **不宣称** $\mathsf{ZF}(j)$ 被证伪或相容。本报告中所有"绿"均指"在已接受上游前提下的纸面推导无实质漏洞"。

---

## 8　自检声明

- 只写 `work/ds_W_round23_24_audit.md`；未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 任何文件。
- 未触碰第 25、26、27 轮文件（RestartRanks、TreeReplay、SeedDecoder、IntegerDelay、FiniteDelays、ExpandedDecoder、ExactRecovery、WaitingCount、JointClock、JointProjection、AuxiliaryDepth、RelativeEscape），未读未引。
- 未新建或修改 Lean 文件；未读 `work/gpt_log/`。
- 已做 skill 目录检查（无匹配项，未加载 skill）。
- 未对 $\mathsf{ZF}(j)$ 做"证伪/证相容"的越界断言。
- 行号引文均取自本轮读取的现行文件（2026-12-28 读取）；若主线在 23–24 轮有后续改动，需复核引用。
