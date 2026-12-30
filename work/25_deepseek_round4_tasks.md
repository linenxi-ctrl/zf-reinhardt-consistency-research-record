# DeepSeek 第四批侧翼任务书（U、V、W、X：第 19–24 轮纯数学独立审计）

编制日期：2026-12-28
编制角色：Gemini（副主理 / 审计防火墙）
执行角色：DeepSeek-V4.1 Flash（主代理拆分并行子代理）
任务性质：**纯数学纸面深审 + 跨轮接口核查 + 读数公理边界检验（本批完全不包含 Lean 形式化任务）**

---

## 一、背景与硬性纪律（必读）

1. **项目最新进展**：此前第一至三批侧翼任务（I、K、P、Q、R、S、T）已完成**第 1–18 轮全链审计（0 红灯）**，并确认第 18 轮及以后已彻底绕开第 8–13、15 轮的旧悬案。目前 GPT 主线已推进至第 26 轮（第 27 轮运行中），其中**第 19–24 轮（共 6 轮、20 篇核心纸面推导）**尚未经过任何独立体检。
2. **绝对禁止撞车（防碰撞红线）**：
   - **禁止触碰第 25、26、27 轮的内容与开放问题**（包括 `RestartRanks`、`TreeReplay`、`SeedDecoder`、`IntegerDelay`、`FiniteDelays`、`ExpandedDecoder`、`ExactRecovery`、`WaitingCount`、`JointClock`、`JointProjection`、`AuxiliaryDepth`、`RelativeEscape` 以及第 27 轮正在推进的任何文件）。
   - **禁止新建或修改任何 Lean 文件**（专门的 Lean 侧翼流水线已停止）。
3. **只读主线文件**：严禁修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 中的任何文件（尤其 GPT 第 27 轮正在运行，严禁碰主线文件以防写入冲突）。所有产出仅写入 `work/ds_U_…`、`work/ds_V_…`、`work/ds_W_…`、`work/ds_X_…` 与汇总 `work/26_deepseek_round4_summary.md`。
4. **反幻觉与严审底线**：
   - 本项目在无选择公理的 $\mathsf{ZF}(j)$ 中工作。任何隐式使用 $\mathsf{AC}$、$\mathsf{DC}$、未证明的良序/可数并、量词交换（$\forall\exists \leftrightarrow \exists\forall$）、或高度/域越界，均属于**红灯（Red Flag）**候选，必须精确到「文件名 + 节号 + 行号 + 逐字引文 + 漏洞机制」。
   - 每条判绿的定理必须写出“已逐项核对哪 2–3 个最易出错的环节及成立理由”，禁止空洞表扬。
   - 严禁宣称 $\mathsf{ZF}(j)$ 已被证伪或证相容；严禁读取 `work/gpt_log/`。
5. **分级标准**：
   - **红灯（Red Flag）**：实质性逻辑漏洞、隐藏 AC/DC、量词交换、域/高度越界，或无法通过微小补丁挽回的前提缺失（若波及第 25–27 轮地基，需立即上报 GPT）。
   - **黄灯（Yellow Flag）**：结论可保，但缺关键过渡句、引用失准或记号混用（需给精确补丁）。
   - **绿灯（Green）**：逐行核查无实质漏洞。

---

## 二、并行子代理任务拆分（4 个独立子代理）

请主代理并行启动 4 个子代理（**U、V、W、X**），各自独立产出报告，最后由主代理汇总至 `work/26_deepseek_round4_summary.md`。

---

### 子代理 U：第 19–20 轮逐行深审（7 篇文件）

- **输出文件**：`work/ds_U_round19_20_audit.md`
- **必读目标文件**：
  - 第 19 轮：`01_主线/GlobalCoverFailure.md`、`01_主线/MinimalEscape.md`、`01_主线/FixedIndexProduct.md`、`01_主线/ActualWidths.md`
  - 第 20 轮：`01_主线/HitGaps.md`、`01_主线/IndividualCones.md`、`01_主线/OrbitLag.md`
- **重点核查清单**：
  1. **`GlobalCoverFailure.md`**：给外图附加任意高的固定序数标记并重选底高时，核对新底高与第 18 轮的 `Γ > H(h)+ω`（注意：第 18 轮黄灯 S-Y1）是否兼容；对每个预先给定的集合参数集构造不能由这些参数和序数定义的真实轨道，核对是否无隐藏 AC。
  2. **`MinimalEscape.md`**：在 $\alpha(t)$ 内编码有限前缀构造最终避开所有 HOD 大小 $<\alpha(t)$ 集合的列，核对 $\alpha(u)=\alpha(t)$（$t\le u<\alpha(t)$）的推导是否严密，特别是“最小失败基数”与“最小失败序数”的区分是否清晰。
  3. **`FixedIndexProduct.md`**：若外部可数共尾的 HOD 正则基数有界，固定同一低下标列把奇异分支改写为逐坐标窄表检验——核对“固定同一个低下标列”是否真的无需选择，以及界的存在性推导是否无漏洞。
  4. **`ActualWidths.md`**：同一高源见证的父秩、右秩与轨道共享精确覆盖宽度 $\Lambda$（$h<\alpha(h)\le\Lambda$），且最终每步命中未来右秩的最小 HOD 索引基数恰为 $\Lambda$——逐行核对上下界两方向，排查有无漏掉间歇命中与每步命中的区分。
  5. **`HitGaps.md`**：预先为全部 OD 表 $I\times h\rightharpoonup I$ 留足高度（核对这些表在 ZF 中是否构成集合、替代给出共同高度界是否成立），以及每条 OD 规则存在任意晚、任意长的连续漏猜区间的证明。
  6. **`IndividualCones.md`**：核对加强高度下每条规则各自有完全失败上锥（底可依赖规则），从而共尾命中理想限制为 $\{\varnothing\}$ 是否与第 17 轮定义完全对齐、无量词滑坡。
  7. **`OrbitLag.md`**：核对一次间歇命中推出可相加的正步数差、无穷多次命中推出任意大步数差、以及正步数差不能形成有限循环的完整链条（特别是 §6 递归构造无限严格增长轨道列是否无选择）。

---

### 子代理 V：第 21–22 轮逐行深审（6 篇文件，含关键底座 `OrderedReadings`）

> **重要提示**：第 22 轮的 `OrderedReadings.md`（全序读数 $R(t)=r(q(t))$）是第 22–26 轮整个新体系的**绝对核心底座**，请以对抗式态度逐行严审！

- **输出文件**：`work/ds_V_round21_22_audit.md`
- **必读目标文件**：
  - 第 21 轮：`01_主线/FirstMovement.md`、`01_主线/ShortRows.md`
  - 第 22 轮：`01_主线/OrderedReadings.md`、`01_主线/SuccessIndices.md`、`01_主线/RecordClubs.md`、`01_主线/ParentIntervals.md`
- **重点核查清单**：
  1. **`FirstMovement.md`**：核对把局部补足等价改写为全部基础图上的自然数不等式、以及沿尾固定测试列一次第 $n$ 步命中迫使首次移动位置最终相差至少 $n+2$ 的精确边界（核对 $+2$ 而不是 $+1$ 是否严格，且不丢基础图条件）。
  2. **`ShortRows.md`**：
     - 选图前加入有限元组表时，核对表族的集合性与共同高度界；
     - 核对正则基数 $\omega\le\lambda<\operatorname{crit}(j)$ 与 $\lambda$ 条真实历史的构造：在 ZF 无选择下，超限递推构造 $\lambda$ 条真实历史时，每一步如何选取下一条（是否纯用最小序数/可定义选择，有无隐式 $\mathsf{DC}_\lambda$ 或 $\mathsf{AC}$）？
     - 核对每条 OD 规则只在有界多行命中、以及 §§5–6 的最小覆盖宽度 $\tau > h$ 与 $\operatorname{cf}^V\tau = \lambda$。
  3. **`OrderedReadings.md`（核心对抗点）**：
     - **致命点核查 V1（比较事件代数上的超滤子）**：文中在“可良序的比较事件代数”上递归决定超滤子以得到全序读数 $r(\cdot)$。请逐行核对：这个比较事件代数为何在 ZF 下可良序？超限递归决定超滤子时是否每步都能保持有限交非空且绝对无需选择？是否会把非主/退化事件漏掉？
     - **致命点核查 V2（共初性与宽度 $\sigma$）**：核对最小共初长度 $\nu$ 满足 $\lambda\le\nu<\operatorname{crit}(j)$、HOD 子集上“读数共初 $\iff$ HOD 大小 $\ge \sigma$”、以及填充生成的共初首秩最小覆盖宽度恰为 $\sigma$。
     - **致命点核查 V3（重编号不变性与投影等价）**：核对 $r(\Phi^k(x))=r(x)-k$、首种子投影等价 $\{a(F(s))\}\equiv\{v,\Phi(h),\Phi(a(s))\}$（后续第 24 轮 `SharpPrediction` 直接依赖！）是否无漏洞。
  4. **`SuccessIndices.md`、`RecordClubs.md`、`ParentIntervals.md`**：
     - 核对严格递增共尾标签 $i_\xi < \sigma$、成功代码最小 HOD 覆盖宽度 $h < \sigma \le \chi \le \mu$ 与 $\operatorname{cf}^V\sigma = \operatorname{cf}^V\chi = \nu$；
     - 核对 $\sigma$ 为 HOD 后继基数时标签列最终落入每个固定 HOD 闭无界集（以及极限基数时的逐行闭包与阿列夫不动点限制）；
     - 核对 `ParentIntervals.md` 中“有限下移共初”二分以及 $\mu=\sigma$ 且为 HOD 后继基数时相邻父秩间隔被每个固定 HOD 闭无界集穿过的论证。

---

### 子代理 W：第 23–24 轮逐行深审（7 篇文件，含锐性天花板 `SharpPrediction`）

- **输出文件**：`work/ds_W_round23_24_audit.md`
- **必读目标文件**：
  - 第 23 轮：`01_主线/RegularCuts.md`、`01_主线/WidthDeadline.md`、`01_主线/BoundedCuts.md`
  - 第 24 轮：`01_主线/ReadingLayers.md`、`01_主线/CrossRowExclusion.md`、`01_主线/PredictionClosure.md`、`01_主线/SharpPrediction.md`
- **重点核查清单**：
  1. **`RegularCuts.md`**：核对 $X_\xi$ 中 $i_\xi$ 之后的首个成员 $\theta_\xi$ 在充分晚行必为 HOD 正则基数、标签最终进入每个一致指定的 $C_{\theta_\xi}$ 的极限点集、以及 $\sigma$ 在 HOD 中奇异时反向避开固定短闭无界集的推导（重点查“一致指定”在 ZF 下是否需要额外定义性条件）。
  2. **`WidthDeadline.md`**：
     - 核对 $\sigma$ 为 HOD 后继基数且 $\operatorname{cf}^{\mathrm{HOD}} W(\vec z)=\sigma$ 时，推出“每条固定 OD 规则在某一步后对同一对图的**所有**实际起点都猜不中当前或未来右秩”——重点排查量词次序（$\forall G\,\exists N_G\,\forall a\,\forall n\ge N_G$，不能把 $N_G$ 偷偷依赖到 $a$！）；
     - 核对 $|P|^{\mathrm{HOD}} = (h^+)^{\mathrm{HOD}}$ 自动推出上述条件的完整链条。
  3. **`BoundedCuts.md`**：
     - 核对条件 $(\mathrm{B})$ 三条等价及其与 $q:\sigma\to P$ 编号无关的证明；
     - 核对无界分支中 $\mathfrak{A}\restriction X_\xi \prec \mathfrak{A}$ 的构造：文中说“对所有函数符号和存在公式的最小见证合并使用闭包式 (1)”，请确认最小见证是在序数良序 $\sigma$ 上取的（无 AC）且可数语言的统一编码在晚行一次全部封闭；
     - 核对 §4 中 $\sigma$ 为 $M$ 正则极限基数、$\operatorname{cf}^V\sigma=\omega$ 的推论。
  4. **`ReadingLayers.md` & `CrossRowExclusion.md`**：
     - 核对无界分支下每个固定 HOD 大集与所有充分晚等读数层无界相交、两两不交以及少于 $\sigma$ 项一致族共享尾界；
     - 核对两批标签间允许有限个辅助行各多读一步时的晚层排除。
  5. **`PredictionClosure.md`**：
     - 逐行核对单次命中引理式 (1)–(3)（特别是去掉本行输入、$C=\min(D_G,P_0)$ 与 $e_j=\max(0,m_j-k)$ 的代数放缩有无符号或 $\pm 1$ 差错）；
     - 核对任意有限依赖树归纳式 (4) $R(t_{\mathrm{root}})\ge D-b(T)$；
     - **重点核查 §3 式 (6)**：$A\subseteq H_b(Z)$ 且 $A\in\mathrm{OD}(V_h) \implies \operatorname{otp}(A)<\sigma$。文中只对一个假定的 $A$ 用其定义构造递增枚举 $f:\sigma\to A$，声称“不需要把所有序数参数提前统一”——请严审这一步：从 $q(f(t))$ 和 $v$ 读回 $q(t)$ 所得的常界 $D_f$ 是否真不需要在选两图之前就纳入高度界 $T$？如果 $A$ 用到了任意高的序数参数，选定两图后还能否保证存在常界 $D_f$？**（这是一个极可能藏着黄灯甚至红灯的关键点，务必深挖！）**
  6. **`SharpPrediction.md`**：
     - 核对 §1 中真实见证 $F(s)=q^{-1}(a(s))$、单条 OD 规则 $G_*$（$k=0,m=1$）达到最小代价恰为 $b$ 的每一步；
     - 核对 §§3–4 在 $\mu=\sigma=(\rho^+)^M$ 与 $\mu=(h^+)^M$ 下，$d_s(t)\le c_s(t)\le d_s(t)+1$ 的完整证明，确认这条“锐性天花板”见证本身无任何漏洞。

---

### 子代理 X：第 19–24 轮跨轮接口核查、最小依赖链（v4）与读数框架抽象独立性检验

- **输出文件**：`work/ds_X_round19_24_cross_check.md`
- **必读目标文件**：
  - `work/24_deepseek_round3_summary.md`（承接第 16–18 轮的黄灯清单与最小闭链 M1）
  - 第 19–24 轮 20 篇文件（重点读引言、参数表、定理声明与引用关系）
- **三项具体产出**：
  1. **高度阶梯与第 18 轮黄灯传播审计**：
     - 第 19、20、21、22 轮在选两图 $(d, e)$ 前不断加码高度要求（任意高标记、全部 OD 表 $I\times h\rightharpoonup I$、有限元组表、填充常量等）。请画出一张统一的**选图前高度依赖总表**，核查每一轮加高后的参数族是否仍在 ZF 中构成集合，以及第三批发现的 4 条高优先级黄灯（尤其 `Γ > H(h)+ω` 和 `L > σ`）在第 19–24 轮中是否被放大或需要同步拉高。
  2. **跨轮记号碰撞与最小依赖骨架（v3 → v4）**：
     - 梳理 6 轮中所有关键基数与读数记号（$\alpha(h)$、$\Lambda$、$\lambda$、$\tau$、$\nu$、$\sigma$、$\chi$、$\mu$、$R(t)$、$A(t)$、$X_\xi$、$(\mathrm{B})$、$H_b(Z)$）的精确关系与同名碰撞（例如 $\sigma$ 在第 16 轮 `ConeEscape` 中是初始序数、在第 22–24 轮中是最小覆盖宽度！检查全文有无混用）。
     - 给出通往第 24 轮核心结论（`PredictionClosure` + `SharpPrediction` + `BoundedCuts`）的**最小依赖闭链**。
  3. **抽象接口独立性检验（高价值元评估，不触碰第 25–27 轮）**：
     - 把第 22–24 轮真正用到的“全序读数 + 步降 + 预测树”抽象成一组纯组合/序论公理（例如：偏序/全序读数 $R:\sigma\to \mathcal{L}$、单步降一 $R(a(t))=R(t)-1$、HOD 小集有读数下界、无界集读数共初或存在无界真初等子结构 $X_\xi$）。
     - 检验：**能否构造一个极简的抽象玩具模型（或直接说明），同时满足第 22–24 轮提取出的全部抽象读数性质而不产生矛盾？** 如果能，精确指出“这套读数抽象漏掉了 $j:V\to V$ 的哪些原始信息”，为后续评估是否需要让 GPT 跳出读数框架提供硬证据。

---

## 三、主代理汇总要求（`work/26_deepseek_round4_summary.md`）

请主代理在 4 个子代理全部完成后，生成 `work/26_deepseek_round4_summary.md`，严格包含以下 5 节：

1. **红黄绿总览表**：按 U / V / W / X 及 20 篇目标文件逐一列出红灯数、黄灯数与一句话总评。
2. **红灯速报（如有）**：若发现任何红灯（重点汇报 V1–V3、`WidthDeadline` 量词次序、`PredictionClosure` §3 式 (6) 的任意高序数参数问题、以及高度阶梯越界），置顶列出完整证据链及对第 25–27 轮的波及评估；若为 0 条红灯，明确写出“**0 条红灯**”，并逐一汇报上述关键核查点的排查结论。
3. **高价值黄灯补丁清单**：按优先级合并去重，列出最值得修补的 8–12 条精确补丁（文件名 + 行号）。
4. **第 19–24 轮最小骨架与抽象独立性结论**：简明汇报子代理 X 的高度总表、最小闭链与读数抽象玩具模型检验结果。
5. **自检声明**：确认全程未修改任何主线文件、未碰触第 25–27 轮内容、未新建 Lean 文件、未读取 `work/gpt_log/`、未对 $\mathsf{ZF}(j)$ 做出越界断言。
