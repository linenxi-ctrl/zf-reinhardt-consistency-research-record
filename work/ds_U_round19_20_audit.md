# 第四批侧翼 U：第 19–20 轮逐行深审（7 篇）

审计对象（只读）：
- 第 19 轮：`01_主线/GlobalCoverFailure.md`、`MinimalEscape.md`、`FixedIndexProduct.md`、`ActualWidths.md`
- 第 20 轮：`01_主线/HitGaps.md`、`IndividualCones.md`、`OrbitLag.md`

纪律自检（先写）：
- 已检查本会话 `<available_skills>` 目录：只有 DSH、HOI4、Office、Godot/Blender/ComfyUI 等工程或应用类 skill；**没有与 ZF(j) 纯数学审计匹配的 skill**，故未加载任何 skill。
- 未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`；未创建或修改任何 Lean 文件；未触碰 RestartRanks、TreeReplay、SeedDecoder、IntegerDelay、FiniteDelays、ExpandedDecoder、ExactRecovery、WaitingCount、JointClock、JointProjection、AuxiliaryDepth、RelativeEscape 等第 25–27 轮内容；未读取 `work/gpt_log/`。
- 唯一写入：本文件 `work/ds_U_round19_20_audit.md`。
- 以下所有“已证”均仅指**在已接受上游条件前提下的纸面条件推导**；不宣称 ZF(j) 被证伪或证相容。$\mathsf{AC}$ 如出现，仅允许是 HOD 内部的 ZFC 定理（HOD 本身满足 AC），**不是 V 中的选择公理**；每条依赖都注明这一点。

---

## 0. 结论总览（逐篇与逐项）

| 文件 | 主要判定 | 红灯 | 黄灯（可补） | 一句话 |
|---|---|---:|---:|---|
| `GlobalCoverFailure.md` | **黄灯**（主定理绿） | 0 | 4（G-Y1、G-Y2、G-Y3 术语、G-Y4 过渡） | $b$ 任高、$h_b$ 重证、$\alpha(t)$ 均无误；缺一句“新 $h$ 之后取 $\Gamma>\max(T,H(h)+\omega)$ / $L>\sigma$”及 $s$ 集合性的展开；$\gamma>t\Rightarrow\gamma=\alpha$ 需补“取 $\gamma$ 的严格增共尾列” |
| `MinimalEscape.md` | **黄灯**（主定理绿） | 0 | 2（M-Y1 术语、M-Y2 过渡） | 前缀编码与 (2) 的 $\alpha(u)=\alpha(t)$ 正确；“最小失败基数”应写明是“最小失败序数（已知为 HOD 基数）” |
| `FixedIndexProduct.md` | **黄灯**（主定理绿） | 0 | 3（F-Y1、F-Y2、F-Y3，低） | 固定同一 $q$ 确不需选择；§4 纤维界用替代成立；§1 到 $\rho_n$ 的复用与 §4 第一支措辞可补 |
| `ActualWidths.md` | **绿灯** | 0 | 0（另附 5 条低优先文字注记 A-N1..A-N5） | 上下界、$K$ 的 $\delta$ 吸收、$\mathcal S$ 归属与 §6 精确宽度均成立；间歇命中与每步命中区分明确 |
| `HitGaps.md` | **黄灯**（主定理绿） | 0 | 5（H-Y1..H-Y5，低） | 表族成集、首代码与替代共同界正确；(1)/(3)/(5) 链条无误；固定低参数与 $W\in\mathcal W_h$ 需补一句 |
| `IndividualCones.md` | **绿灯** | 0 | 0（另附 3 条 I-N1..I-N3 加强/说明） | (1) 的提升—定理 O 反证、(3) 的首码法与第 17 轮小族定义完全对齐，无量词交换 |
| `OrbitLag.md` | **绿灯** | 0 | 0（另附 3 条 O-N1..O-N3 说明） | 一次→$n+2\in D$、无限命中→$D=\mathbb Z$、正步数不成有限环、§6 递归无选择均成立；原文未宣称按序数严格递增 |

**红灯数：0。** 未发现隐藏的 V-AC/DC、量词交换、高度/域越界或无法小修补的缺口。未找到反例。黄灯共 **14 条**（G 4、M 2、F 3、H 5）；A-N / I-N / O-N 是低优先说明，不计黄灯。

---

## 1. `GlobalCoverFailure.md`

### 1.1 精确命题与量词

固定 $\delta=\sup_n j^n(\operatorname{crit}(j))$。对序数 $b$，称 $q:V_\tau\to V_\tau$ 为“在此处的合格图”，若 $\tau$ 为极限基数、$q$ 初等、$q(\delta)=\delta$、$\operatorname{crit}(q)<\delta$（并按 L9 的行文，$b$ 为固定标记时还要求 $q(b)=b$）。$h_b$ 是满足

$$
\{q(h_b):q\text{ 为合格图}\}\quad\text{在 Ord 中无界}
\tag{G0}
$$

的最小序数（$h_b$ 的字面定义见 L11–15；其存在性由反证给出）。

核心结论与量词：

1. **L9–15（$h_b$ 存在）**：对任意界 $\beta$，存在 $b>\max(\beta,\delta)$ 使 $j(b)=b$，且上述 $h_b$ 存在；并有
   $$
   h_b>b,\qquad j(h_b)=h_b,\qquad s[h_b]\subseteq h_b,
   $$
   $h_b$ 非后继、封闭（无 $V_\xi$ 子集满射到 $h_b$、$\xi<h_b$），且 $\operatorname{cf}^V h_b>\omega$。
2. **L25–34（式 (1)）**：
   $$
   \forall\beta\ \exists h>\beta\ \exists f:\omega\to P_h\quad
   \forall Y\in\mathrm{HOD}\ 
   (|Y|^{\mathrm{HOD}}\le h\ \Longrightarrow\ \{n:f(n)\in Y\}\text{ finite}).
   $$
   取 $f(n)=z_{n+1}$（$z_0=h,z_{n+1}=\Phi(z_n)$）时 $f$ 严格递增。
3. **§3 L38–44**：若序数集 $Y$ 由有限序数和有限个 $V_h$ 参数定义，且存在用同类型参数定义的从 $h$ 到 $Y$ 的部分满射，则 $Y$ 包含于某个 $|Y'|^{\mathrm{HOD}}\le h$ 的 HOD 集。从而
   $$
   \forall X\ \exists f:\omega\to\mathrm{Ord}\quad
   \forall x\in X\ f\notin\mathrm{OD}(X,x).
   \tag{G2}
   $$
   这里量词是 $\forall X\exists f$，$f$ 可依赖 $X$，**没有**对 $X$ 统一选 $f$。
4. **§4 L49–60**：对每个无限 HOD 基数 $t$，令 $\alpha(t)$ 为“其中有一条可数列不被任何 HOD 中大小 $\le t$ 的集合覆盖”的最小序数。则 $t<\alpha(t)$、$t\le t'\Rightarrow\alpha(t)\le\alpha(t')$、$t$ 为 $j$-不动时 $\alpha(t)$ 亦然；$\alpha(t)$ 是 HOD 基数、失败列无界、$\operatorname{cf}^V\alpha(t)=\omega$；写 $\gamma(t)=\operatorname{cf}^{\mathrm{HOD}}\alpha(t)$，则
   $$
   \operatorname{cf}^V\gamma(t)=\omega,\qquad
   \gamma(t)>t\Longrightarrow\gamma(t)=\alpha(t).
   \tag{G3}
   $$
   对实际见证的 $h$ 还有 $\alpha(h)\le |P_h|^{\mathrm{HOD}}$，且 §4 末尾诚实声明：$P_h$ 上的“最终避开”不能自动转移给最小失败高度上的原列。

### 1.2 判定

**黄灯（主定理绿；红 0）。** 以下四个缺口不破坏结论，但应补成可引用文字：G-Y1（新 $h$ 之后所需的 $\Gamma$ / $L$ 界）、G-Y2（“低限制属于某集合”与 $h_b$ 封闭/cf 论证的展开）、G-Y3（“最小失败基数”术语）、G-Y4（L60 的 $\gamma>t$ 分支需取 $\gamma$ 的严格增共尾列或先严格化失败列；该段 L57–60）。

### 1.3 逐项核对（最易错环节）

**（A）$h_b$ 存在性（L11–15）：绿。**
- 最易错 1：递归 $A$ 的“每步存在”。原文以“若没有这样的点”为反设；于是对每个 $h$（特别 $h=A_\xi$）都有 $\{q(h):q\text{ 合格}\}$ 有界，故“严格超过前项及其所有有定义的合格像的最小序数”的序数集非空且由序数最小性取得。这里用的是**序数极小**，不是选择。
- 最易错 2：$j(A)=A$ 是否偷用 $j$ 作参数。$A$ 的递归只用 $b,\delta$、集合结构中的满足关系和“合格图”这一从 $b,\delta$ 一阶定义的条件；不含 $j$。$j(b)=b,j(\delta)=\delta$ 故 $j(A)=A$。取 $j$-不动极限基数 $\Gamma> \max(b,\delta,A_\delta)$ 后 $j\restriction V_\Gamma$ 是合格图（L9“任意高的 $j$ 不动极限基数上的限制都合格”），于是
  $$
  j(A_\kappa)=A_{j(\kappa)}\ge A_{\kappa+1}>j(A_\kappa),
  $$
  其中严格 $>$ 来自“$A_{\kappa+1}$ 严格超过所有合格像，包含 $j(A_\kappa)$”。$\kappa<\delta$、$j(\kappa)<\delta$，故 $A_{j(\kappa)},A_{\kappa+1}$ 都有定义。无高度越界。
- 最易错 3：$h_b>b$、$j(h_b)=h_b$。若 $h\le b$，则合格 $q$ 满足 $q(h)\le q(b)=b$，故 $\{q(h)\}$ 有界，$h$ 不满足 G0；所以 $h_b>b$。$h_b$ 由 $b,\delta$ 一阶定义为最小序数，且 $j$ 初等并固定 $b,\delta$，故 $j(h_b)=h_b$。正确。
- 最易错 4：$h_b$ 非后继（“由此也排除后继高度”L17）。只缺一句：若 $h_b=\eta+1$，则对每张合格 $q$，$q(h_b)=q(\eta)+1$，而 $\eta<h_b$ 时 $\{q(\eta)\}$ 有界（$h_b$ 最小性），故 $\{q(h_b)\}$ 有界，矛盾。

**（B）$s[h_b]\subseteq h_b$、封闭与 $\operatorname{cf}^V h_b>\omega$（L17）：绿，但原文压缩。**
- “对每个 $\xi<h_b$，所有定义在该处的合格像有共同界”是 $h_b$ 最小性的直接否定：若某个 $\xi<h_b$ 的像无界，$h_b$ 就不是第一处。要得到“低限制属于某集合”，须对每个 $\xi<h_b$ 令 $\beta_\xi$ 为 $\{q(\xi):q\text{ 合格且定义}\}$ 的最小严格上界，再用替代取 $B=\sup_{\xi<h_b}\beta_\xi$；对 $x\in V_\xi$ 有 $q(x)\in q(V_\xi)=V_{q(\xi)}\subseteq V_{\beta_\xi}\subseteq V_B$，故 $q\restriction V_{h_b}\in V_B^{V_{h_b}}$（这里 $V_B^{V_{h_b}}$ 是集合）。可选 $s$：若每个可能限制 $s$ 的 $q(h_b)$ 都有界，则用替代对限制集合取各最小界，得到所有 $q(h_b)$ 的共同界，与 G0 矛盾。**没有选择函数**。
- $s[h_b]\subseteq h_b$：若 $s(\xi)\ge h_b$（$\xi<h_b$），取延伸 $q$（$q(h_b)$ 无界，故可取 $q(h_b)>h_b$）；$q$ 固定 $b,\delta$，故 $q^2$ 仍合格，且 $q^2(\xi)\ge q(h_b)$ 随延伸无界（$q$ 递增），与 $\xi<h_b$ 的像有界矛盾。
- 封闭：若 $\xi<h_b$ 且 $f:A\twoheadrightarrow h_b$ 有 $A\subseteq V_\xi$，沿延伸 $q$ 取 $q(f)$：$q(A)\twoheadrightarrow q(h_b)$。$q(A)\subseteq q(V_\xi)=V_{s(\xi)}$ 是固定集合，而 $q(h_b)$ 无界，违反 Hartogs 界（固定集合的子集不能满射到无界序数）。正确。
- $\operatorname{cf}^V h_b=\omega$：取实际外移 $q(h_b)>h_b$（G0 给无界像，故存在 $>h_b$ 的；或取固定 $q$）。若 $\langle h_n\rangle$ 共尾于 $h_b$，则 $q(h_n)=s(h_n)<h_b$，初等性给 $q(h_b)=\sup_n q(h_n)\le h_b$，矛盾。原文一句“取一次实际外移即可由可数共尾列的搬运排除”正确，但需在文字上分别写出“取 $q$ 固定 $s$”与“$q(h_n)<h_b$”。

**（C）与第 18 轮 $\Gamma>H(h)+\omega$ 的兼容性：可兼容，但原文未写。**
`HighTableEscape.md` 的 §3 末尾（L37）用一张足够晚的 $Q_i=j^i(j\restriction V_\Gamma)$ 固定 $g,W_c,h,\delta$ 与递归，这要求 $\Gamma>H(h)+\omega$ 且 $h<\Gamma$（S-Y1/T-Y2 已指出）。第 19 轮在这里先把 $h$ 换成 $h_b$（同时 $b$ 变化），随后 §2 L21 说“这一步在选定新 $h$ 之后执行，未要求 $d$ 在自己的源中正确计算全局 HOD”；L23 又称“这些证明均不要求 $h$ 在未加标记的图族中也是首个外移高度”。因此兼容方案是：
1. 先取 $b$ 并定义 $h_b$（此时只用 $b,\delta$ 与合格函数族，不用 $\Gamma$）；
2. 对 $h=h_b$ 取 $j$-不动极限基数 $\Gamma>H(h_b)+\omega$，再取 $\Gamma$ 以上的 $Q_i$；同时选 $d,e$ 的源与 $e(h)$ 高于该 $\Gamma$ 和短表的 $T$；
3. 因果次序允许后选 $\Gamma$（$\Gamma$ 只用于证明固定性，不在 $h_b$ 的定义中）。故 **不冲突**。
`HighTableEscape` 的 §1 还需稳定一段种子区间（`ConeEscape` §2 的整表版本），并在 `ConeEscape.md` 的“L>σ”条件（Q-P6）下让 $L=e(h)$ 超过该初始序数。第 19 轮 §2 的“可稳定种子区间”没有写出这一条；可补：取 $\sigma$ 为大于 $d(T),b_0$ 的初始序数，并要求 $L>\sigma$（或取最小这样的 $\sigma\le L$，因 $L$ 为初始序数）。这是**同源老黄灯**在第 19 轮的延续，修补即可，不构成新矛盾。

**（D）§3 参数消去与 (G2)：绿。**
- $Y$ 由有限序数和有限个 $V_h$ 参数定义、有从 $h$ 的部分满射：把参数打包入某个 $V_\eta$（$\eta<h$；因 $h$ 极限，有限个参数的上秩仍 $<h$）。反射固定公式与序数参数，令参数遍历 $V_\eta$，对 $i<h$ 取第 $i$ 个输出组成行 $Y_i$。每行是 $V_\eta$ 的部分函数像，其序型 $<h$（$h$ 封闭，$V_\eta$ 子集不能满射到 $h$）；每行由序数参数定义，故 OD。$h$ 行在 HOD 中并起，HOD 大小 $\le \max(h,|h|)=h$（HOD 内 AC）。
- 允许输入 $V_h$ 时按秩层 $\eta<h$ 分层的输出集，逐层用同一封闭性证明，最后仍并 $h$ 层。无 V-AC。
- (G2) 的量词：若 $f\in\mathrm{OD}(X,x)$，则 $f$ 的值域是可数序数集，且 $f$ 的定义给出从 $\omega\subseteq h$ 的部分满射；$X,x\in V_h$（$h$ 高于 $X$ 的秩，$x\in X$），故与 §3 第一段冲突。这里 $\mathrm{OD}(X,x)$ 允许 $X,x$ 与有限序数参数；$f$ 的构造只依赖给定的 $h$ 与见证，不依赖对 $X$ 的选择。量词是 $\forall X\exists f$，正确。取式 (1) 的 $f(n)=z_{n+1}$ 时，它正是同一对图、同一高源见证产生的**真实轨道**（原递归的右秩轨道）；故对任意预先给定的 $X$ 与任意 $x\in X$，这条真实轨道都不属于 $\mathrm{OD}(X,x)$。无隐藏 AC。
- “这个结论比只对无参数 HOD 排除一张表多允许了一个任意预先给定的集合。它本身还没有导致纯 ZF 矛盾。”L44–45 的诚实边界保留，无越界。

**（E）§4 $\alpha(t)$ 与 $\gamma(t)$：其余绿，G-Y4 一处黄。**
- $\alpha(t)$ 存在：式 (1) 对 $h>t$ 给出一条 $\omega$-长序列，其所有 $t$-小集命中有限；把它看作某个序数（如 $H(h)$）中的序列即得失败。最小序数存在。
- “$\alpha(t)$ 为 HOD 基数”：若 $\alpha(t)$ 在 HOD 中不是基数，有 $\xi<\alpha(t)$ 及 HOD 双射 $b:\xi\to\alpha(t)$；把失败列沿 $b^{-1}$ 拉回 $\xi$，得到 $\xi$ 处的失败列，违反 $\alpha(t)$ 最小性。故它是 HOD 基数。
- “任何失败列都无界于它”：若有界于 $\beta<\alpha(t)$，同一列就是 $\beta$ 处的失败列，矛盾。故 $\operatorname{cf}^V\alpha(t)=\omega$。
- 取 HOD 共尾 $g:\gamma(t)\to\alpha(t)$；对失败列 $x$ 令 $y(n)=\min\{\xi<\gamma(t):x(n)<g(\xi)\}$。$y$ 无界（否则 $x$ 有界），故 $\operatorname{cf}^V\gamma(t)=\omega$；$\gamma(t)$ 是 $\operatorname{cf}^{\mathrm{HOD}}$，在 HOD 正则。
- **$\gamma(t)>t\Rightarrow\gamma(t)=\alpha(t)$（G-Y4，原文过渡缺失，结论正确）**：原文 L60 说“这些下标本身已经见证覆盖失败”。若原失败列 $x$ 不严格递增，下标列 $y$ 未必非减，故 $t$-小集 $Y\subseteq\gamma$（HOD 大小 $\le t$，由 $\gamma$ 正则而有界于 $\xi_0$）仍可能命中 $y$ 无穷，**不能直接断言 $y$ 是 $\gamma$ 处的失败列**。最直接的补法不依赖 $y$：$\gamma=\operatorname{cf}^{\mathrm{HOD}}\alpha(t)$ 在 HOD 正则，且 $\operatorname{cf}^V\gamma=\omega$（已由 $y$ 无界证得）；由 `MinimalEscape §3` 的“HOD 正则反向”，取 $\gamma$ 的严格递增共尾列 $z:\omega\to\gamma$，对每个 HOD 大小 $<\gamma$ 的 $Y$ 由 HOD 正则性 $Y$ 有界于 $\xi_0<\gamma$，$z$ 只有有限项 $\le\xi_0$，故 $z$ 是 $\gamma$ 处的最终避开列，$\gamma\in\mathcal S$。于是当 $\gamma>t$ 时 $\alpha(t)=\min(\mathcal S\setminus(t+1))\le\gamma$；又 $\gamma\le\alpha(t)$，得等号。也可先在 $\gamma>t$ 时取 $\alpha(t)$ 的严格递增共尾失败列 $e$（任何共尾列都不能被 $t$-小集覆盖），再用 $e$ 定义 $y$；此时 $y$ 非减无界，$y$ 是 $\gamma$ 处的失败列。原文没有写这两步中的任何一步；这是 $\gamma>t$ 分支的**实质过渡缺口**，但结论经上述两行修补成立（且无需假定原 $x$ 严格增）。
- 若 $\gamma(t)\le t$，原文没有声称等号；`ActualWidths` 与 `FixedIndexProduct` 的后续只用 $\gamma\le t$（由 $\alpha(t)=\min(S\setminus(t+1))$、$\gamma\in S$、$\gamma<\alpha(t)$ 在 $\alpha$ 奇异时得），不依赖 (G3) 的等号分支。
- “$\alpha(h)\le|P_h|^{\mathrm{HOD}}$”：由式 (1) 的 $f:ω→P_h$，用 HOD 双射将 $P_h$ 编号到 $\mu=|P_h|^{\mathrm{HOD}}$，得 $\mu$ 中的失败列，故 $\alpha(h)\le\mu$。原文未写出“用 HOD 双射编号”这一句，但结论正确。
- 末尾 L62 的诚实声明（原失败列不能自动变成“最终避开”）是必要的，且与下一篇前缀编码的分工一致。

### 1.4 依赖清单（含选择）

| 步骤 | 依赖 | 是否用选择 |
|---|---|---|
| $b$ 的选择与 $h_b$ 定义 | $j$ 的初等性、序数最小/上确界 | 否（单个存在；递归用替代） |
| $h_b$ 的封闭/共尾 | AdaptiveCover §2 的同一外移最小论证（重证于 L11–17） | 否（序数最小、替代） |
| 两图 $d,e$ 与 $T$ | HighTableEscape §1、ConeEscape §2/RankCones §1（稳定种子）、AdaptiveCover §2（$s$） | 否（单次存在，非对真类选列） |
| 定理 O、P、Φ、$z_n$ | RightMap §1–§5（高度余量与 $\delta$） | 否（基础图为集合；HOD 内部仅用 AC 做基数运算） |
| 高源短表逃逸 | HighTableEscape §2–§4（$Q_i$ 固定 $h$ 需 $\Gamma>H(h)+\omega$） | 否（$Q_i=j^i(j\restriction V_\Gamma)$ 由固定 $j$ 迭代；$i$ 取充分大自然数） |
| §3 参数消去 | 反射、$h$ 封闭、替代、HOD 内积 | 否（V 中无选择；HOD 内 AC 为内模型定理） |
| §4 $\alpha(t)$ | 序数最小、HOD 共尾映射、HOD 基数 | 否（HOD 内 AC） |

**未使用 V 的 AC/DC；所有“选择”均为单个存在实例化或无参数的最小序数。**

### 1.5 精确缺口/补丁

- **G-Y1（最高，同源 S-Y1/P6）**：`GlobalCoverFailure.md:21`：“选取延伸 $s$ 的两图，按[短表逃逸 §1](HighTableEscape.md)先收齐本高度从 $h$ 到 $I_h$ 的全部 OD 表的首个代码，再提高 $d$ 的源，最后提高 $L=e(h)$。这一步在选定新 $h$ 之后执行……”未写 $\Gamma>H(h)+\omega$ 与 $L>\sigma$。**补丁**：在 L23 后加：
  > 对 $h=h_b$ 取一张 $j$-不动极限基数 $\Gamma>\max\{T,\ H(h_b)+\omega\}$（$T$ 为 `HighTableEscape §1` 的短表代码上界，故 $\Gamma$ 包含 $g$；也高于 $b$ 与 §3 的反射高度）；`HighTableEscape` 的 $Q_i$ 因而固定 $g,h_b,W_c,\delta$。此外取初始序数 $\sigma>d(T),b_0$ 并要求 $L=e(h)>\sigma$，使 `ConeEscape` §2 的整表稳定适用。
  若需保留“$d$ 先选、$e$ 后选”的次序，可先取 $\sigma$，再取 $e$ 使 $L>d(T)+\omega$ 且 $L>\sigma$（$e(h)$ 的界可任意提高，见 AdaptiveCover §2）。
- **G-Y2（中）**：`GlobalCoverFailure.md:17`：“对每个 $\xi<h_b$，所有定义在该处的合格像有共同界。因此低限制都属于某个集合，可选一个 $s$ 使其延伸仍给出无界的 $q(h_b)$。”**补丁**：补上 $\beta_\xi=\sup\{q(\xi)+1:q\text{ 合格}\}$、$B=\sup_{\xi<h_b}\beta_\xi$、$q\restriction V_{h_b}\in V_B^{V_{h_b}}$，以及对限制集合用替代反证存在 $s$；并在“由此也排除后继高度”前加“若 $h_b=\eta+1$，则 $q(h_b)=q(\eta)+1$ 有界”；在“cf”处加“取 $q$ 延伸 $s$ 且 $q(h_b)>h_b$，由 $q(h_n)<h_b$ 得 $q(h_b)=\sup_n q(h_n)\le h_b$”。这些均只是把已隐含的论证显式化，无新前提。
- **G-Y3（低，术语）**：章节标题 L47 的“最小失败基数”与 L49 的“最小序数”并用。**补丁**：在 L49 后加：“注意 $\alpha(t)$ 是满足失败性质的最小**序数**；它经证明是 HOD 基数，但本文不声称它是大于 $t$ 的最小失败 HOD 基数。”与 `MinimalEscape` 的 M-Y1 合并处理。
- **G-Y4（中，补 L55–60 过渡）**：`GlobalCoverFailure.md:60` “若 $\gamma(t)>t$，这些下标本身已经见证覆盖失败，故最小性迫使等号。”**补丁**：在其前加“在 $\gamma(t)>t$ 时，$\gamma(t)$ 的任一严格递增共尾列 $z:\omega\to\gamma(t)$（由 $\operatorname{cf}^V\gamma(t)=\omega$ 取严格子列，无选择）都是 $\gamma(t)$ 处的最终避开列：对 $Y\subseteq\gamma(t)$、$|Y|^M\le t<\gamma(t)$，$Y$ 在 HOD 中大小 $<γ(t)$，由 $\gamma(t)$ 在 HOD 正则而有界于 $\xi_0$，$z$ 只有有限项 $\le\xi_0$。于是 $\gamma(t)\in\mathcal S$，$\alpha(t)\le\gamma(t)$；结合 $\gamma(t)\le\alpha(t)$ 得等号。” 或改用“先取 $\alpha(t)$ 的严格增共尾失败列 $e$”（原文的 $x$ 不保证严格增，故不能以 $x$ 的下标列 $y$ 直接当失败列）。

**反例搜索记录**：尝试令 $\Gamma$ 先于 $h_b$ 固定造成冲突（失败：可先定 $h_b$ 再取 $\Gamma$，且 $h_b$ 定义不用 $\Gamma$）；尝试让 $q$ 复合两次越出 $V_\tau$（失败：$q(h_b)<\tau$，$q^2$ 是 $V_\tau$ 合法自图）；尝试用 $\operatorname{cf}^V h_b=\omega$ 破坏封闭（失败：外移 $q(h_b)>h_b$ 与连续性矛盾）。未找到反例。

---

## 2. `MinimalEscape.md`

### 2.1 精确命题与量词

固定无限 HOD 基数 $t$，$M=\mathrm{HOD}$，$\alpha=\alpha(t)$（前篇定义）。称 $Y\in M$ 为 $t$-小集，若 $M\models|Y|\le t$。

1. **§1（L9–17）**：给定无限序数 $\beta$ 与 $f:\omega\to\beta$，若 $\operatorname{ran}f$ 不包含于任何 $t$-小集，取 $M$ 中单射 $c:\beta^{<\omega}\to\beta$，令 $x_n=c(f\restriction(n+1))$。则
   $$
   \forall Y\in M\ (Y\subseteq\beta,\ |Y|^M\le t)
   \quad\{n:x_n\in Y\}\text{ 有限}.
   \tag{M1}
   $$
   反过来，任何最终避开所有 $t$-小集的序列当然不能被某个 $t$-小集整列覆盖。因此对每个 $\beta$，“存在失败列”与“存在最终避开列”的**存在断言**等价，最小高度相同；原文强调“没有断言原来那条 $f$ 已经具有最终避开性质”（L17）。
2. **§2（L21–35）**：对 $\alpha=\alpha(t)$，
   $$
   \forall Y\in M\ (Y\subseteq\alpha,\ |Y|^M<\alpha)
   \quad\{n:x_n\in Y\}\text{ 有限}.
   \tag{M2}
   $$
   从而
   $$
   t\le u<\alpha(t)\quad(u\text{ 为无限 HOD 基数})
   \ \Longrightarrow\ \alpha(u)=\alpha(t).
   \tag{M3}
   $$
3. **§3（L41–48）**：
   $$
   \mathcal S=\{\lambda:\lambda\text{ 为无限 HOD 基数，且存在 }x:\omega\to\lambda
   \text{ 最终避开每个 }|Y|^M<\lambda\text{ 的 }Y\in M\},
   $$
   对每个无限 HOD 基数 $t$，
   $$
   \alpha(t)=\min(\mathcal S\setminus(t+1)).
   \tag{M4}
   $$
   每个 $\lambda\in\mathcal S$ 在 $V$ 中共尾度 $\omega$；对 HOD 正则的 $\lambda$，反向（$\operatorname{cf}^V\lambda=\omega\Rightarrow\lambda\in\mathcal S$）成立。
4. **§3 L50**：若 $\lambda\in\mathcal S$ 在 HOD 内奇异，$\gamma=\operatorname{cf}^M\lambda$，则 $\operatorname{cf}^V\gamma=\omega$、$\gamma$ 在 HOD 正则，且 $\gamma\in\mathcal S$；因此在 $\alpha(t)$ 奇异时 $\gamma\le t$。原文诚实声明“并非每个 HOD 奇异而外部可数共尾的基数都已证明属于 $\mathcal S$”。

### 2.2 判定

**黄灯（主定理绿；红 0）。** 真正的逻辑缺口未发现。黄灯为：**M-Y1** 术语“最小失败基数”与“最小失败序数”的区分需显写（与 S-Y8 同源）；**M-Y2** $M$ 的共尾映射取最小下标及“由 $HOD$ 正则反向”两处缺一句可核对的过渡。二者均为“结论可保、补句即可”。

### 2.3 逐项核对（最易错环节）

已核对的 2–3 个最易错环节：(i) $c$ 在 HOD 中存在的 AC 使用边界；(ii) (M2) 反证中 $\xi<\alpha(t)$ 处的 $t$-小集 $b[S]$；(iii) $\mathcal S$ 反向用 $Y$ 有界与 HOD 正则。(i)–(iii) 均在下方逐一说明为何成立。

**（A）§1 的编码：绿。**
- $c\in M$ 的存在性：$\beta$ 为无限序数，$M$ 满足 AC，$|\beta^{<\omega}|^M=|\beta|^M\le\beta$（序数 $\beta$ 本身给出良序；$|β|\leβ$），故 $M$ 中存在单射 $c:\beta^{<\omega}\to\beta$。这是 HOD 内部 AC，不是 V-AC。
- “$Y$ 命中无穷多个 $x_n\Rightarrow Z$ 覆盖 $f$ 的每一项”：$Z=\bigcup\{\operatorname{ran}(s):s\in\beta^{<\omega},c(s)\in Y\}$。因 $c$ 单射且 $|Y|^M\le t$，被选中的 $s$ 在 HOD 中至多 $t$ 个；每个 $\operatorname{ran}(s)$ 有限，故 $Z\in M$ 且 $|Z|^M\le t$（$t$ 无限）。若 $x_n=c(f\restriction(n+1))\in Y$ 的 $n$ 无穷，则对任意 $m$，取一个 $n\ge m$ 使 $f\restriction(n+1)$ 被选中，于是 $f(m)\in\operatorname{ran}(f\restriction(n+1))\subseteq Z$，覆盖整条 $f$。这与假设矛盾。
- $x_n$ 在 V 中逐项有定义：$f\restriction(n+1)$ 是 $V$ 中的集合；$c$ 是 M 中的集合函数，求值在 V 中照常。无需选择。
- “反过来”只用于 $x$ 本身：若 $\operatorname{ran}x\subseteq Y$ 且 $Y$ 是 $t$-小集，则 $Y$ 命中所有（因而无穷）$x_n$，与 (M1) 冲突。对原 $f$ 则须通过 $Z$，不直接跳出。

**（B）§2 (M2)/(M3)：绿。**
- (M2) 对 $Y$ 的 $M$-大小 $<\alpha$：由 (M1) 直接用 $t$-小集即得；注意 (M1) 给的是**有限**命中，强于排除整列覆盖。
- 反证若 $Y$ 命中无穷多个 $x_n$：取 $\xi<α$ 及 $M$ 双射 $b:\xi\to Y$。因 $\xi<\alpha=\alpha(t)$，由 $\alpha(t)$ 的最小性，序列 $k\mapsto b^{-1}(x_{n_k})$（$n_k$ 为递增的命中指标）在 $\xi$ 中必被某个 $t$-小集 $S$ 覆盖。$b[S]$ 是 $t$-小集且命中无穷多个 $x_{n_k}$，违反 (M1)。这里“$b[S]$ 是 $t$-小集”用的是 $M$ 中 $b$ 的函数像，无需 V-AC。
- (M3)：$t\le u<\alpha(t)$。单调性给 $\alpha(t)\le\alpha(u)$。反之 (M2) 中所有 $|Y|^M\le u$ 的 $Y$ 都满足 $|Y|^M<\alpha(t)$，故 $x$ 是 $u$-小集最终避开的列，于是 $\alpha(u)\le\alpha(t)$。等号成立。这里要求 $u$ 是无限 HOD 基数（定义 $\alpha(u)$ 的域）。
- “$x_n$ 最终越过每个 $\zeta<\alpha$”：$\zeta$ 是 $M$ 中的序数集，$|\zeta|^M<\alpha$（$\alpha$ 为 HOD 基数），(M2) 给有限命中。取严格递增指标子列 $n_k$ 时只需每步取最小合格自然数，无需选择。
- “若需保留前缀信息”：$x_n=c(f\restriction(n+1))$，$n_k\to\infty$ 的子列项仍能解出越来越长的 $f$ 初段；这与“原 $f$ 本身不最终避开”不冲突，因为解码前缀不等于 $x$ 的每个值都出现在最终避开的列中。

**（C）§3 $\mathcal S$ 与反向：绿。**
- $\alpha(t)\in\mathcal S$：$\alpha(t)$ 是 HOD 基数、$>\alpha$ 的 $t$ 以下；由 (M2) 其 $\omega$-序列最终避开所有 $|Y|^M<\alpha(t)$ 的 $Y$。故 $\mathcal S\setminus(t+1)\ne\varnothing$。
- 若 $\lambda\in\mathcal S$ 且 $\lambda>t$，取定义中的最终避开列 $x$；对 $t$-小集 $Y$（$|Y|^M\le t<\lambda$）命中有限，故 $x$ 不是 $t$-覆盖列，$\alpha(t)\le\lambda$。合并 $\alpha(t)\in\mathcal S$ 得 (M4)。故 $\mathcal S$ 无界。
- 每个 $\lambda\in\mathcal S$ 的列必无界（否则 $\operatorname{ran}x$ 包含于某个 $\beta<\lambda$，而 $\beta$ 是 HOD 基数且 $|\beta|^M<\lambda$，整列被小集覆盖，矛盾）；故 $\operatorname{cf}^V\lambda=\omega$。
- HOD 正则反向：若 $\operatorname{cf}^V\lambda=\omega$，取严格递增共尾 $x:\omega\to\lambda$。若 $Y\in M$、$|Y|^M<\lambda$ 命中无穷多 $x_n$，则 $Y$ 无界于 $\lambda$（$x$ 递增共尾），与 $\lambda$ 在 HOD 正则矛盾（HOD 中 $<\lambda$ 的子集有界）。故 $x$ 最终避开所有小集，$\lambda\in\mathcal S$。**补丁只需把这句“$Y$ 无界与正则矛盾”写出。**
- HOD 奇异支：$\gamma=\operatorname{cf}^M\lambda$，取 $g:\gamma\to\lambda$ 递增共尾（HOD 中）、$x$ 为 $\lambda$ 的最终避开列；令 $y(n)=\min\{\xi<\gamma:x(n)<g(\xi)\}$。$y$ 无界（否则 $x$ 有界）故 $\operatorname{cf}^V\gamma=\omega$；$\gamma$ 正则（共尾度总是正则基数），由“HOD 正则反向”得 $\gamma\in\mathcal S$。要直接用定义验证 $y$ 最终避开所有 $<\gamma$ 的 HOD 集，还需：若 $Y\subseteq\gamma$、$|Y|^M<\gamma$ 且命中 $y$ 无穷，因 $\gamma$ 正则 $Y$ 在 $\gamma$ 有界，且 $\bigcup_{\xi\in Y}g(\xi)=g(\bar\xi)<\lambda$ 是一个 $M$-大小 $<\lambda$ 的集合，覆盖 $x$ 无穷项，与 $x$ 的最终避开（$<\lambda$）矛盾。原文把这一步略去而直接用“反向”得 $\gamma\in\mathcal S$，**结论正确，但建议写明**（M-Y2）。
- 原文 L50 “这解释了为什么在 $\alpha(t)$ 奇异时必有 $\gamma\le t$”：由 $\gamma\in\mathcal S$、$\gamma<\alpha(t)$ 与 $\alpha(t)$ 是 $\mathcal S\setminus(t+1)$ 的最小元，若 $\gamma>t$ 则矛盾，故 $\gamma\le t$。正确。

### 2.4 依赖清单（含选择）

| 步骤 | 依赖 | 是否用选择 |
|---|---|---|
| $c$ 的存在与 $Z$ 的 $M$-大小 | HOD 内 AC、`GlobalCoverFailure §4` 的 $\alpha(t)$ 与 HOD 基数 | 否（HOD 内 AC） |
| (M2) 反证 | $\alpha(t)$ 最小性、$M$ 双射、$t$-小集 | 否（双射在 HOD 中给定；指标最小不需要选） |
| (M3) | 单调性、(M2) | 否 |
| $\mathcal S$ 等式、正则反向 | 序数最小、HOD 正则 | 否 |
| 奇异支投影 | HOD 共尾函数 $(g:\gamma\to\lambda)$，共尾度正则性 | 否（$g$ 在 HOD 中存在，单个取） |

### 2.5 精确缺口/补丁

- **M-Y1（中，术语/引用风险）**：`MinimalEscape.md:2`：“记 $\alpha=\alpha(t)$ 为最小的序数……”是正确的；但标题 L1“最小失败基数”及 `ActualWidths.md:60` 又使用“最小失败基数”，易被读成“大于 $t$ 的最小失败 HOD 基数”（这是**更强的、未证明的**陈述，见 S-Y8）。**补丁**：在 L2 后加：
  > 以下 $\alpha(t)$ 是满足失败性质的**最小序数**；它已由前篇证明为 HOD 基数，但本文不把它作为“最小失败 HOD 基数”使用。等式 $\alpha(t)=\min(\mathcal S\setminus(t+1))$ 是 §3 的结论 (M4)，不改变这一定义。
  并在 `ActualWidths.md:60` 的“最小失败基数”旁标注“指 $\alpha(h)$（最小失败序数，已证为 HOD 基数）”。
- **M-Y2（中，过渡句；两处）**：
  1. L28：“把命中项按自然数次序拉回 $\xi$，由 $\alpha$ 的最小性，这条可数列被某个 $t$ 小集覆盖。”补丁：写“因 $\xi<\alpha(t)$，取 $\xi$ 处不存在失败列，这是 $\alpha(t)$ 最小性的直接内容；对 $t$-小集 $S$ 覆盖该拉回列，$b[S]$ 覆盖原命中列。”
  2. L50：“由 $M$ 的共尾函数将外部可数共尾列投到 $\gamma$，得 $\operatorname{cf}^V\gamma=\omega$，且 $\gamma$ 在 HOD 内正则。因此 $\gamma\in\mathcal S$。”补丁：在“因此”前加“该投影列无界（否则原列有界）；$\gamma$ 是 HOD 正则，且 HOD 正则的 $\lambda$ 在 $\operatorname{cf}^V\lambda=\omega$ 时属于 $\mathcal S$（见上一段反向）。”若想完全不用反向，可加上述“$Y$ 有界、$\bigcup_{\xi\in Y}g(\xi)$ 覆盖 $x$ 无穷项”的直证。
- **M-N1（低优先注记，不计黄灯）**：L30“取严格递增子列”是指标 $n_k$ 严格递增（$x_n$ 本身未必递增）；建议写“取 $n_k$ 严格递增的子列”，避免误读为 $x_{n_k}$ 递增。原文“每个子列项仍可解码出原 $f$ 的一个初段”已表明是长度递增，非值递增。

**反例搜索记录**：试让 $\mathcal S$ 中 $\lambda$ 为 HOD 正则但 $\operatorname{cf}^V\lambda=\omega$ 以外的共尾度（定义已保证 $\lambda\in\mathcal S\Rightarrow\operatorname{cf}^V\lambda=\omega$，反向只在正则时声称；不成立的情形未被声称）；试从 $\alpha(t)$ 奇异直接推 $\gamma$ 是“最小失败基数”（原文只推 $\le t$ 并在 $\alpha(t)$ 正则时另有处理）。未找到反例，且未发现把“最小失败序数”偷换成“最小失败基数”的推理步骤。

---

## 3. `FixedIndexProduct.md`

### 3.1 精确命题与量词

固定记号：$M=\mathrm{HOD}$，$h$ 为按 `GlobalCoverFailure` 带标记构造取得的封闭高度，$\lambda=\alpha(h)$，$\gamma=\operatorname{cf}^M\lambda$，$x:\omega\to\lambda$ 为 `MinimalEscape` 的最终避开列（严格递增子列）。

1. **§1 (1)**：对 $A\subseteq\lambda$，以下等价：
   $$
   \begin{aligned}
   &A\text{ 有低参数枚举：存在 }v\in V_h,\ \xi<\lambda,\ 
   g:\xi\rightharpoonup\lambda\text{ 由 }v\text{ 与有限序数参数定义且 }\operatorname{ran}g\supseteq A\\
   &\Longleftrightarrow\quad
   \exists Y\in M\ (A\subseteq Y\subseteq\lambda,\ |Y|^M<\lambda).
   \end{aligned}
   \tag{F1}
   $$
2. **§2**：若 $\lambda$ 在 HOD 内正则，已有 $\operatorname{cf}^V\lambda=\omega$；以下设 $\lambda$ 在 HOD 内奇异。则 $\gamma\le h$，且 $\operatorname{cf}^V\gamma=\omega$、$\operatorname{cf}^V h>\omega$，故
   $$
   \gamma<h.
   \tag{F2}
   $$
   在 HOD 取严格递增共尾于 $\lambda$ 的后继基数列 $\langle\theta_i:i<\gamma\rangle$（首项 $>h$），取外部严格递增共尾 $q:\omega\to\gamma$（因 $\gamma<h$，$q\in V_h$），置 $\rho_n=\theta_{q(n)}$；这张表属于 $\mathrm{OD}(q)$。每个 $\rho_n$ 在 HOD 中正则，且对任意 $v\in V_h$，不存在用 $v$ 与序数参数定义的 $\xi<\rho_n\to\rho_n$ 的共尾函数。
3. **§3 (2)**：对任意严格递增共尾于 $\lambda$ 的非零 $\rho=\langle\rho_n\rangle$（$\rho_n<\lambda$），存在 $y\in\prod_n\rho_n$，使对每张 $\mathrm{OD}(V_h)$ 的候选表 $S=\langle S_n\rangle$（$S_n\subseteq\rho_n$、$\sup_n\operatorname{otp}S_n<\lambda$，统一界 $\xi<\lambda$）：
   $$
   \{n:y(n)\in S_n\}\text{ 有限}.
   \tag{F3}
   $$
   构造：$k(n)=\max\{m\le n:x_m<\rho_n\}$（无解填 $0$），$y(n)=x_{k(n)}$。反向：若 $\langle\rho_n\rangle\in\mathrm{OD}(V_h)$ 且 $y$ 满足 (F3)，则 $\lambda\in\mathcal S$；故对 $\lambda>h$、$\operatorname{cf}^M\lambda<h$、$\operatorname{cf}^V\lambda=\omega$ 的 HOD 奇异基数，得到 $\lambda\in\mathcal S$ 的等价检验。§3 还指出不能删去统一宽度界（逐行 $\operatorname{otp}S_n<\lambda$ 时 $S_n=\rho_n$ 可命中每点）。
4. **§4 二分**：令 $\mathcal R=\{\theta:\theta\text{ 为无限 HOD 正则基数且 }\operatorname{cf}^V\theta=\omega\}$。
   - 若 $\mathcal R$ 无界：任意高的 $\theta\in\mathcal R$ 有外部可数共尾列；原文称每张单一低参数、统一宽度 $<\theta$ 的可数候选表被它最终避开（证明同 §1、§3）。
   - 若 $\mathcal R$ 有界：存在**固定**的 $\gamma\in\mathcal R$ 与**固定**的 $q:\omega\to\gamma$，使任意高处有构造高度 $h$ 满足 $\lambda=\alpha(h)$ 在 HOD 内奇异、$\operatorname{cf}^M\lambda=\gamma<h$；用同一个 $q$ 得 $\rho_n$ 与 (F3)，且每个 $\operatorname{cf}^V\rho_n>\omega$。固定的是指标列 $q$，实际 $\theta_i$ 与 $y$ 随高度变化。
5. **§6 (3)**：对任意单张 $\mathrm{OD}(V_h)$ 部分函数 $G(n,\xi,r,v)<\rho_n$（$\xi<\lambda,r\in P_n=\prod_{i<n}\rho_i,v\in V_h$），存在 $y^*\in\prod\rho_n$ 同时满足 (F3) 与“对 $n\ge1$、$\xi<\rho_{n-1}$、$r\in P_n$、$v\in V_h$，$G$ 有定义时 $G(n,\xi,r,v)<y^*(n)$”。证明取 $g_n$ 为全部真实输出的后继之上确界，$y^*(n)=\pi(y(n),g_n)$；并核验 (F3)。

### 3.2 判定

**黄灯（主定理绿；红 0），黄灯 3 条（F-Y3 低优先，F-Y1/F-Y2 为过渡句）。** 核心结论（F1）、（F3）、§4 纤维界、§6 的逐坐标窄表均成立；**“固定同一 $q$”确实不需选择**；**纤维界用替代/序数最小成立**。黄灯为：
- **F-Y1** §2 L32 “只须将 (1) 的证明用于 $\rho_n$”缺 $h<\rho_n$ 与 $|\xi|^M<\rho_n$ 说明；
- **F-Y2** §4 L57 “若 $h<\theta$ 封闭”语病且该支证明未展开；
- **F-Y3** §4 L60 “可能的 $\gamma(h)$ 只构成集合”及“最小严格上界”需把 $\gamma(h)=\operatorname{cf}^{\mathrm{HOD}}\alpha(h)$ 与“构造高度类”的对象写清（结论正确）。

### 3.3 逐项核对（最易错环节）

已核对的 2–3 个最易错环节：(i) (F1) 左右方向中 $|\xi|^M<\lambda$ 与 $\delta<h$ 的吸收；(ii) $\gamma<h$ 及 $\rho_n$ 的 HOD 正则性（用 (F1)）；(iii) §4 纤维界只用替代作用在集合 $\mathcal R$、且只取一次 $q$。(i)–(iii) 的成立理由均在下方给出。

**（A）(F1) 的左右：绿。**
- 左→右：把 $v$ 打包到 $V_\eta$（$\eta<h$；若 $v\in V_\eta$ 即取该 $\eta$），反射固定公式与序数参数，让 $v$ 遍历 $V_\eta$，对 $i<\xi$ 收集输出。每行 $R_i$ 是 $V_\eta$ 的部分函数像，故 $\operatorname{otp}R_i<h$（$h$ 封闭、$V_\eta$ 子集不可满射到 $h$）；每行一致 OD（公式与序数参数固定，$i$ 为序数参数）。在 HOD 中并 $\xi$ 行，大小
  $$
  |\bigcup_i R_i|^M\le \max(h,|\xi|^M)<\lambda,
  $$
  其中 $|\xi|^M<\lambda$ 因 $\lambda$ 是 HOD 基数且 $\xi<\lambda$。**没有用 $\lambda$ 正则**，只用基数性；这个观察与原文 L18 一致。
- 右→左：取 $Y$ 的 HOD 递增枚举 $g:\xi\to\lambda$，$\xi=|Y|^M<\lambda$（取基数后双射；HOD 内 AC），定义不含 $V_h$ 参数（或取任意 $v$ 也不影响）；枚举值域包含 $A$。故 $g$ 是低参数枚举。若 $Y$ 是有限集也成立（$\xi<\omega<\lambda$）。
- “$A\in\mathrm{OD}(V_h)$ 且 $\operatorname{otp}A<\lambda$ ⇒ 左”正确：取 $A$ 的递增枚举，其域 $\operatorname{otp}A<\lambda$，定义只使用 $A$ 的低参数；$\mathrm{OD}(V_h)$ 按项目惯例是允许有限个 $V_h$ 元素作参数（见 `02_覆盖与正规理想分支/SeparatorLimits.md:60` 的定义），故与“低参数枚举”的 $v\in V_h$ 对应。原文 L20 的“若只有 $|A|^V<\lambda$”的提醒正确：V-基数小并不保证序列型小（无 AC 时可出现 $\operatorname{otp}A\ge\lambda$ 而 $|A|^V<\lambda$），不能直接用此推论。

**（B）§2 的 $\gamma<h$ 与 $\rho_n$ 的 HOD 正则性：绿。**
- $\gamma\le h$：若 $\lambda$ 在 HOD 奇异，$\gamma=\operatorname{cf}^M\lambda<\lambda$ 且由 `GlobalCoverFailure §4`（或 `MinimalEscape §3`）$\gamma\in\mathcal S$。因 $\alpha(h)=\lambda$ 是 $\mathcal S\setminus(h+1)$ 的最小元，若 $\gamma>h$ 则 $\gamma\in\mathcal S\setminus(h+1)$，于是 $\lambda\le\gamma$，与 $\gamma<\lambda$ 矛盾。故 $\gamma\le h$。又 $\operatorname{cf}^V\gamma=\omega$ 而 $\operatorname{cf}^V h>\omega$（`GlobalCoverFailure §1`），故 $\gamma\ne h$，$\gamma<h$。原文 L26–28 正确。
- $q:\omega\to\gamma$ 的外部严格递增共尾列存在（$\operatorname{cf}^V\gamma=\omega$）。因 $\gamma<h$、$h$ 为无限极限基数，$q$ 的函数图秩 $<\gamma+\omega<h$，故 $q\in V_h$。这是**一次**选择/存在实例化，不需 AC。
- HOD 中的 $\theta_i$ 列：在 HOD 内从 $>h$ 开始，逐次取严格大于给定共尾函数值与此前上确界的首个后继基数。HOD 满足 AC，$\lambda$ 为奇异基数（极限基数），每个 $i<\gamma$ 的初段有界于 $\lambda$，故后继基数可取且 $<\lambda$。这是单一 HOD 递归（$h,\lambda,\gamma$ 为序数参数），无 V-AC。$\theta_i$ 的定义是规范的（“首个后继基数”），不需选代表。
- $\rho_n=\theta_{q(n)}$ 属于 $\mathrm{OD}(q)$：$\theta_i$ 由 $h,\lambda,\gamma$ 与 HOD 的规范后继基数运算定义，$q$ 给出下标；因此 $\rho_n$ 的序列由 $q$ 与序数参数定义。原文 L32 正确。
- 每个 $\rho_n$ 在 HOD 正则：它是后继基数。且若存在 $v\in V_h$、$\xi<\rho_n$ 及以 $v$ 与有限序数参数定义的共尾 $g:\xi\to\rho_n$，将 (F1) 的证明用于 $\rho_n$（注意 $h<\rho_0\le\rho_n$，且 $|\xi|^M<\rho_n$）得 $g$ 的值域包含于 $Y\in M$、$|Y|^M<\rho_n$；HOD 正则性使 $Y$ 有界于 $\rho_n$，与 $g$ 共尾矛盾。**原文“只须将 (1) 的证明用于 $\rho_n$ 并用其 HOD 正则性”缺“$h<\rho_n$”和“$|\xi|^M<\rho_n$”两句（F-Y1）**，但推理正确。由此只能说“在允许低参数定义的范围内正则”，不能推出 V-正则；原文 L32 的谨慎声明正确。

**（C）§3 (F3)：绿。**
- 先取 \(x\) 为 `MinimalEscape` 在 $\lambda$ 上的最终避开列（可先取严格递增子列；严格递增不是证明所必需，但保证 $x_m<\lambda$ 共尾）。$\rho_n$ 严格递增共尾于 $\lambda$。
- $k(n)$ 的存在：$\{m\le n:x_m<\rho_n\}$ 有限，最大者唯一；对固定 $m$，$\rho_n$ 共尾 $\lambda$ 且 $x_m<\lambda$，故最终 $m\le n$ 且 $x_m<\rho_n$，所以 $k(n)\ge m$，$k(n)\to\infty$。$y(n)=x_{k(n)}<\rho_n$；无解处 $0<\rho_n$。无选择。
- 给定 $\mathrm{OD}(V_h)$ 表 $S$，有统一界 $\xi<\lambda$。用 $(n,i)\in\omega\times\xi$ 枚举 $S_n$ 的第 $i$ 项，$U=\bigcup_nS_n$ 有低参数枚举：定义 $S$ 的 $v$ 与有限序数参数、$n$ 与 $i$ 都是输入，$n<\omega,i<\xi$，故这是从 $V_h$-参数与序数参数定义的 $(\omega\times\xi)$-枚举。$|\omega\times\xi|^M<\lambda$（$\xi<\lambda$，$\lambda$ HOD 基数），用 (F1) 得 $U\subseteq Y\in M$、$|Y|^M<\lambda$。$x$ 最终避开 $Y$：存在 $N$ 使 $m\ge N\Rightarrow x_m\notin Y$。若 $y(n)\in S_n\subseteq U$ 对无穷 $n$，则 $x_{k(n)}\in U$ 对无穷 $n$；而 $k(n)\to\infty$，最终 $k(n)\ge N$，矛盾。故 (F3)。
- “若界为零则结论直接成立”：$\xi=0$ 时所有 $S_n=\varnothing$。正确。
- 原文 L47 的“枚举只用定义 $S$ 的同一个低参数”正确：若 $S$ 用有限个 $V_h$ 参数，打包为一个 $v$（$V_h$ 对有限元组封闭）；$\xi$ 与枚举的 $i$ 是序数参数。
- “逆向”：设 $\langle\rho_n\rangle\in\mathrm{OD}(V_h)$、$y$ 满足 (F3)。对 $Y\in M$、$Y\subseteq\lambda$、$|Y|^M<\lambda$，$S_n=Y\cap\rho_n$；$\operatorname{otp}S_n\le\operatorname{otp}Y<\lambda$（因 $Y\subseteq\lambda$、$\lambda$ HOD 基数、$|Y|^M<\lambda$），统一界 $\operatorname{otp}Y<\lambda$；$S$ 由 $Y$（OD）与 $\rho$（OD(V_h)）定义，故 $S\in\mathrm{OD}(V_h)$。由 (F3) 得 $y(n)\notin Y$ 最终（因 $y(n)<\rho_n$，$y(n)\in Y\iff y(n)\in Y\cap\rho_n$），所以 $\lambda\in\mathcal S$。这一方向不需要最小性。正确。
- “宽度限制”：逐行 $\operatorname{otp}S_n<\lambda$ 时取 $S_n=\rho_n$（在 §2 的 $\rho$ 是 OD(q)，$q\in V_h$，故 $S\in\mathrm{OD}(V_h)$）会命中全部 $y(n)$，所以统一宽度不可删。原文还提醒不要把外部任给的一列逐行 OD 表当作整体 OD(V_h) 表：正确（$\rho$ 本身若非 OD(V_h)，$S_n=\rho_n$ 不在候选类中）。这点是反幻觉的好检查。

**（D）§4 的“固定同一 $q$”与纤维界：绿（核心），措辞见 F-Y2/F-Y3。**
- 第二支：$\mathcal R$ 有界 $\Rightarrow$ 存在界 $\beta$ 使 $\mathcal R\subseteq\beta$。把构造高度 $h$ 取在 $\beta$ 以上；则 $\lambda=\alpha(h)>h>\beta$ 不能在 HOD 正则（否则由 $\operatorname{cf}^V\lambda=\omega$ 得 $\lambda\in\mathcal R$，矛盾），故 HOD 奇异；$\gamma(h)=\operatorname{cf}^M\alpha(h)\in\mathcal R$（`MinimalEscape §3` 的 singular 支）且 $\gamma(h)<\lambda$。又 $\gamma(h)\le h$（最小性）且 $\operatorname{cf}^V h>\omega$，故 $\gamma(h)<h$。$\gamma(h)\in\mathcal R\subseteq\beta$ 是集合性来源。
- 纤维：对每个 $\gamma\in\mathcal R$，令 $F_\gamma=\{h:\text{构造高度 }h>\beta,\ \gamma(h)=\gamma\}$。构造高度类无界（`GlobalCoverFailure` 的式 (1) 给任意高）。若每个 $F_\gamma$ 有界，令 $\beta_\gamma$ 为最小严格上界；$\{\beta_\gamma:\gamma\in\mathcal R\}$ 由替代（$\mathcal R$ 是集合）得到，取上确界即共同界，与构造高度无界矛盾。故存在一个 $\gamma\in\mathcal R$ 使 $F_\gamma$ 无界。**这里无需选择**：纤维是按公式定义的类，界的存在由“有界”假设给出唯一最小上界；替代作用在集合 $\mathcal R$ 上。
- 固定该 $\gamma$ 后，**只取一次** $q:\omega\to\gamma$（严格递增共尾；存在因 $\operatorname{cf}^V\gamma=\omega$）。$\theta_i$ 与 $\rho_n$ 随 $h$ 变化，$q$ 不变。故“固定同一个低下标列”不是对每个高度选一列，无需 AC/DC。
- “每个 $\rho_n>h$ 不在 $\mathcal R$”：$\rho_n$ 是 HOD 正则；若 $\operatorname{cf}^V\rho_n=\omega$，则 $\rho_n\in\mathcal R\subseteq\beta<h<\rho_n$，矛盾；故 $\operatorname{cf}^V\rho_n>\omega$。这还用于 §5 的 $\sup_{m<\omega}(y_m(n)+1)<\rho_n$：$\rho_n$ 有不可数 V-共尾度。正确。
- **F-Y2**：L57“若 $h<\theta$ 封闭”语法不通，且未说明 $\theta$ 的“封闭”是由 $\theta\in\mathcal R$ 自动还是额外假设（**不自动**：$\mathcal R$ 只要求 HOD 正则与 $\operatorname{cf}^V\theta=\omega$）。该支的证明同 §1、§3 若只靠 HOD 正则性，可以简化：取 $\theta\in\mathcal R$ 的严格递增 V-共尾列 $x$；对 $\mathrm{OD}(V_h)$ 表 $S$ 的统一宽度 $\xi<\theta$，$U=\bigcup S_n$ 有低参数枚举（域 $\omega\times\xi$），由 (F1)（用于 $\lambda=\theta$，需 $h<\theta$ 与 $|\xi|^M<\theta$）得 $U\subseteq Y\in M$、$|Y|^M\le\max(h,|\xi|^M)<\theta$；由 $\theta$ HOD 正则，$Y$ 有界于 $\theta$，故 $x$ 最终在 $Y$ 之上，最终 $x(n)\notin S_n$。这里 $U$ 未必属于 $M$（表用 $V_h$ 参数），只需 HOD 覆盖 $Y$。这条甚至不需要 $\theta$ 是 V-封闭；但若原文想用 §1 的“行序型 $<h$”论证，则需另说清 $\theta$ 的封闭性。**补丁**：将 L57 改为
  > 对任意这样的 $\theta$，若 $h<\theta$，则每张由单一低参数定义、统一宽度 $\xi<\theta$ 的 $\mathrm{OD}(V_h)$ 可数候选表 $\langle S_n\rangle$ 都被 $\theta$ 的严格递增外部共尾列最终避开：$U=\bigcup_nS_n$ 有低参数枚举（域 $\omega\times\xi$），(F1) 给出 $U\subseteq Y\in M$ 且 $|Y|^M\le\max(h,|\xi|^M)<\theta$；由 $\theta$ 在 HOD 正则，$Y$ 有界，共尾列最终超过其界。
  并把“证明同 §1、§3”改为上述直证（或补“假定 $\theta$ 在 V 中封闭”）。这段不进入 $\mathcal R$ 有界的第二支，也不影响 `ActualWidths §4` 的结论，但仍应改。
- **F-Y3**：L60“构造高度类无界而可能的 $\gamma(h)$ 只构成集合。若每一纤维有界，替代收集各自最小严格上界即得共同界。”为可引用性，应写清：这里的 $\gamma(h)$ 是 $\operatorname{cf}^M\alpha(h)$，构造高度是 `GlobalCoverFailure` 式 (1) 的 $h$（或 `ActualWidths` 的实际记录高度）；“可能的 $\gamma(h)$”包含于 $\mathcal R\subseteq\beta$，因而是集合；$F_\gamma$ 是类的有界纤维，故“最小严格上界”取最小序数（序数良序）。这不影响正确性。

**（E）§6 的 $y^*$ 与配对：绿（原证明正确）。**
- 固定 $n\ge1$：$P_n=\prod_{i<n}\rho_i$ 在 HOD 中基数为 $\rho_{n-1}$（有限个降序基数的有限积，HOD 内 AC）。$G$ 的定义参数（有限个 $V_h$ 参数）与每步 $v\in V_h$ 一并分层；对 $\xi<\rho_{n-1},r\in P_n,\eta<h$ 收集该层输出 $<\rho_n$，得到行 $R_{\xi,r,\eta}$。每行是 $V_\eta\times V_\eta$（或若干变量）的部分函数像，序型 $<h$（$h$ 封闭、$\eta<h$）；行由序数参数（$\xi$ 可编码为序数、$r$ 是有限序数元组、$\eta$ 是序数）与 $G$ 的定义参数定义，故在 HOD 中可统一并。行数 $\rho_{n-1}\cdot\rho_{n-1}\cdot h=\rho_{n-1}$（因 $h<\rho_{n-1}$、$\rho_{n-1}$ 为无限基数；有限/无限同适用），每行大小 $<h<\rho_{n-1}$，故并的 HOD 大小 $\le\rho_{n-1}<\rho_n$。$\rho_n$ 在 HOD 正则，故所有真实输出之上有严格界 $g_n<\rho_n$。定义 $g_n=\sup\{\alpha+1:\alpha\text{ 为真实输出}\}$（空取 $0$）只依赖 $G$ 的真实输出集合，不需要选反射见证；它 $<\rho_n$。
- 取 §3 的 $y$；$y^*(0)=y(0)$、$y^*(n)=\pi(y(n),g_n)$。$\pi$ 是最大坐标优先的序数配对，在 HOD 的每个无限基数上封闭且绝对（作为序数配对的初等/绝对事实），故 $y^*(n)<\rho_n$，且 $y^*(n)\ge g_n$（因而 $>G$ 输出）。$n=0$ 保持 $y(0)$，其余用配对。对 $n\ge1$，任意 $\xi<\rho_{n-1}$、$r\in P_n$、$v\in V_h$ 有定义时 $G(n,\xi,r,v)<g_n\le y^*(n)$，即 (3)。$y^*$ 随 $G$ 改变（原文 L89 明确），无选择。
- 仍核 (F3)：若 $S$ 是 $\mathrm{OD}(V_h)$ 表、统一序型界 $\xi<\lambda$，则 $U=\bigcup S_n$ 有低参数枚举（域 $\omega\times\xi$，用 (1)）；若 $y^*$ 命中 $S$ 无穷多，则左投影 $y(n)$（$y^*$ 的 $\pi$ 左投影；首项相同）命中 $U$ 无穷多（因 $y^*(n)\in S_n\Rightarrow y(n)\in$ 左投影 $S_n$），与 $y$ 对 $U$ 的最终避开矛盾。这里 $S_n$ 的元素是序数，$\pi$ 的左投影是定义在全体 Ord 上的可定义函数，取 $\pi^{-1}$ 的左侧坐标；$y^*(n)$ 的左侧坐标正是 $y(n)$（$n\ge1$；$n=0$ 原样）。故 (F3) 保住。原文 L100 的“所有 $S_n$ 中各项的左投影之并有低参数枚举”正是此意。无 V-AC。
- 配对/左投影在 HOD 中绝对、$\pi$ 在无限基数上封闭：依赖 HOD 的序数配对规范定义，无选择。原文 L98 的“它在 HOD 的每个无限基数上封闭且绝对，值不小于各坐标”已说明。

### 3.4 依赖清单（含选择）

| 步骤 | 依赖 | 是否用选择 |
|---|---|---|
| (F1) | 反射、$h$ 封闭、替代、HOD 内 AC、`MarkedBounds` 的 $\mathrm{OD}(V_h)$ 含义 | 否（V 中无 AC；HOD 内 AC） |
| $\gamma<h$、$\rho_n$ | `GlobalCoverFailure §4`、`MinimalEscape §3`、HOD 正则、`cf^V h>\omega` | 否（单次 $q$ 存在） |
| (F3) | $x$ 的最终避开、$k(n)$ 最大、$x_{k(n)}$、统一宽度 | 否（最大有限集；无选 $k(n)$ 列） |
| §4 纤维界 | 替代（作用在集合 $\mathcal R$）、序数最小严格上界、单次 $q$ | 否；**未对真类高度选见证** |
| §6 | 反射/分层、HOD 正则 $\rho_n$、序数配对 $\pi$ | 否（$g_n$ 由真实输出集定义；不选反射见证） |

### 3.5 精确缺口/补丁

见 §3.5 上文：F-Y1（L32 补 $h<\rho_n$、$|\xi|^M<\rho_n$）、F-Y2（L57 改写或加 $\theta$ 的封闭条件/直证）、F-Y3（L60 写清 $\gamma(h)$ 与纤维的集合性）。另建议在 §2 开头 L26 引 `GlobalCoverFailure §4` 的“$t<\alpha(t)$、$\gamma=\operatorname{cf}^{\mathrm{HOD}}$、$\gamma\le h$”而非仅写“由最小性”（其中 $\gamma>t\Rightarrow\gamma=\alpha(t)$ 的等号分支建议按 G-Y4 修补后再引）；在 §4 L58 引 `FixedIndexProduct §2` 与 `MinimalEscape §3` 的 $\gamma(h)\in\mathcal R$。不影响结论。

**反例搜索记录**：试图在 §4 第一支令 $\theta$ 不封闭而使用 §1 的行序型估计（失败：该支若改用 HOD 正则直证则不需要封闭；若坚持 §1，则须假设；已指出）；试图让 $q$ 依赖高度而在不同 $h$ 间选择（失败：第二支固定 $\gamma$ 后只取一个 $q$，$\theta_i$ 随 $h$ 但 $q$ 不随）；试图在纤维界用 AC（失败：替代作用在集合 $\mathcal R$，每纤维的最小上界由序数最小定义）。未找到反例。

---

## 4. `ActualWidths.md`

### 4.1 精确命题与量词

固定一份高源可用见证及其原高起点递归；记 $M=\mathrm{HOD}$、$I=I_h$、$P=P_h$、$\mu=|P|^M$。四列
$$
u_n=\rho_h(E_n),\quad w_n=\Phi(u_n),\quad
r_n=\Phi^n(u_0),\quad z_n=\Phi^n(h),
\tag{A0}
$$
$u_n,w_n,r_n\in P$，$z_n\in P$（$n\ge1$）。$W(f)=\min\{|Y|^M:Y\in M,\ \operatorname{ran}f\subseteq Y\subseteq I\}$（§1 L17–20：最小值存在；由外部对 $\mathcal P(I)$ 的分离，无需 $f\in M$）。

1. **§1 L23–31**：对 $Y\in M$、$Y\subseteq I$，$K(Y)=\bigcup_{\varnothing\ne A\in[Y]^{<\omega}}C(A)$（$C$ 按固定的 $V_{R(h)}$ 计算）。则 $K(Y)\in M$、$|K(Y)|^M\le\max(|Y|^M,\delta)$，且 $K$ 为闭包运算。
2. **§2 式 (1)**：
   $$
   h<W(\vec z)\le W(\vec r)=W(\vec u)=W(\vec w)=:\Lambda\le\mu.
   \tag{A1}
   $$
   另：联合历史 $\langle(u_n,w_n)\rangle$ 的共同宽度也是 $\Lambda$；$W(\vec z)=\Lambda$ **未**证明（L41）。
   **加强最终避开（L43）**：对 $|Y|^M<\Lambda$ 的 $Y\in M$，$Y$ 只命中有限多个 $u_n$（也有限多个 $w_n$）；对 $\vec z$ 的界换成 $W(\vec z)$。对同一 $\Phi$ 的所有起点，宽度低于 $W(\vec z)$ 的 $Y$ 有统一最终避开步数。
3. **§3 L49–60**：取 $Y\in M$ 覆盖全部 $u_n,w_n$ 且 $|Y|^M=\Lambda$，在 HOD 固定单射 $c:(Y\times Y)^{<\omega}\to\Lambda$，$x_n=c(f\restriction(n+1))$（$f=\langle(u_n,w_n)\rangle$）。则对每个 $Z\in M$、$|Z|^M<\Lambda$，$\{n:x_n\in Z\}$ 有限；对 $\vec r$ 与 $\vec z$ 同法。故
   $$
   \Lambda,\ W(\vec z)\in\mathcal S,\qquad
   \alpha(h)\le W(\vec z)\le\Lambda,\qquad
   \operatorname{cf}^V\Lambda=\operatorname{cf}^V W(\vec z)=\omega.
   \tag{A2}
   $$
   原文 L60 明确“这把最小失败基数与真实宽度严格区分开。没有把最小失败基数处任意选出的逃逸序列当作真实见证。”
4. **§4 L64–79**：假定 HOD 正则且 $\operatorname{cf}^V=\omega$ 的基数有界（$\mathcal R$ 有界）；选 $h$ 高于该界，则 $\Lambda$ 在 HOD 内奇异、$\gamma=\operatorname{cf}^M\Lambda$ 有 $\operatorname{cf}^V\gamma=\omega$ 且 $\gamma<h$。对“在此高度存在宽度共尾度 $\gamma$ 的实际记录”用 `FixedIndexProduct §4` 的集合界论证得同一 $\gamma$ 在无界多个高度适用；取一次 $q:\omega\to\gamma$ 严格递增共尾，$\rho_n=\theta_{q(n)}$（$\theta_i$ 为 HOD 中从 $h$ 以上开始、共尾于 $\Lambda$ 的后继基数列）；对真实前缀码 $x_m$ 令
   $$
   k(n)=\max\{m\le n:x_m<\rho_n\}\ \text{（无解填零）},\qquad y(n)=x_{k(n)};
   $$
   则 $y$ 最终避开统一序型界 $<\Lambda$ 的 $\mathrm{OD}(V_h)$ 表（由 `FixedIndexProduct §3`）。可再施加 `FixedIndexProduct §6` 的配对，使 $f\in\mathrm{OD}(y^*)$、$y^*\in\mathrm{OD}(f,V_h)$。原文 L79 提醒 $y^*$ 不是原右秩值，不能据此说预测器不能预测真实下一项。
5. **§5 L83–87**：对任何 $\xi<\Lambda$，任何以有限联合秩历史和 $i<\xi$ 为输入、固定序数参数定义的单值规则（允许每步额外 $V_h$ 输入、有限固定低参数），都不可能从某处起每步命中下一对 $(u_n,w_n)$。证明用固定前缀与有限步闭包；闭包 HOD 大小 $\le\max(h,|\xi|^M)<\Lambda$。
6. **§6 L91–106**：状态 $s_n=(u_0,w_0,\ldots,u_{n-1},w_{n-1},u_n)$。对任何 $\xi<\Lambda$，不存在单个 OD 规则 $G$ 使
   $$
   \exists N\ \forall n\ge N\ \exists i<\xi\ \exists v\in V_h\quad G(s_n,i,v)=w_n.
   \tag{A3}
   $$
   并可把目标放宽到任意 $w_m$（$m\ge n$）；从而对每个固定规则有无穷多个实际状态其全部输出同时漏掉整条右秩尾列。反向由 HOD 的 $\Lambda$-大小右秩覆盖表枚举，得到“最终每步命中右秩”及“最终每步命中任意未来右秩”所需的最小 HOD 索引基数**恰为 $\Lambda$**；但原文 L106 明确“这仍然没有排除间歇命中或仅一次命中”。

### 4.2 判定

**绿灯（红 0，黄 0；另附 5 条低优先文字注记，见 §4.5）。** 所有主结论、上下界方向、闭包论证、精确宽度与“间歇 vs 每步”的区分均成立。最易错的方向逐一核对如下。

### 4.3 逐项核对（最易错环节）

已核对的 2–3 个最易错环节：(i) $K$ 的 $\delta$ 吸收与 $W(r)=W(u)=W(w)$ 的两个方向；(ii) $x_n=c(f\restriction(n+1))$ 的单射性给 $Z$ 的 HOD 小覆盖；(iii) §6 的闭包基数 $\kappa^n$ 计算、下界“每步命中”与上界“$\Lambda$-表枚举”的方向，及 L106 未排除间歇/一次命中。(i)–(iii) 的成立理由均在下方给出。

**（A）$W$ 与 $K$：绿。**
- $W(f)$ 最小值存在：$\{|Y|^M:Y\in M,\operatorname{ran}f\subseteq Y\subseteq I\}$ 是序数集合（$Y$ 属于 $\mathcal P(I)$；用分离取出 $Y$，再取 $|Y|^M$；HOD 基数性由 HOD 内的基数函数定义）。有成员 $I$（$I\in M$，因 $I=[h,H(h))$ 由 $h$ 定义且 $h,H(h)$ 为序数）；故最小序数存在。即使 $f$ 在 V 中而非 M，也只用 $\mathcal P(I)$ 的分离，不需 $f\in M$ 或选 $Y$。
- $K(Y)\in M$：关系 $x\in C(A)$ 按 $V_{R(h)}$ 的满足关系定义；$h,\delta$ 是序数参数，$Y\in M$，$A$ 遍历 $[Y]^{<ω}$，故 $K(Y)$ 由 $Y$ 与序数参数一阶定义，故 $\in\mathrm{HOD}$。注意“$C$ 不在 HOD 中重算嵌入”原文 L27：$C(A)$ 是用外部 $V$ 的基础图族，但该关系仍是 OD（定义只用量化 $V_{R(h)}$ 和满足关系，$R(h)$ 由 $h$ 定义），故 $K(Y)\in M$ 仍成立；原文此注解决的是不要把 $C$ 误当 HOD 内部对象，不破坏 $K(Y)\in M$。
- $|K(Y)|^M\le\max(|Y|^M,\delta)$：对每个有限 $A$，$\operatorname{otp}C(A)<\delta$（RightMap §2 的 $\hat C$ 界；$C$ 含于 $\hat C$）。$[Y]^{<ω}$ 的 HOD 大小 $\le\max(|Y|^M,\omega)$；并集大小 $\le\max(|Y|^M,\omega,\delta)=\max(|Y|^M,\delta)$（$\delta$ 无限，包含 $\omega$）。$K$ 的闭包性由有限标记合并：若 $x_i\in C(A_i)$（$A_i\subseteq Y$ 有限），$B=\bigcup A_i$ 有限，则 $P_B(A)\subseteq P_{A_i}(A_i)$（固定 $B$ 各项的人固定 $A_i$ 各项），故 $x_i\in C(B)\subseteq K(Y)$；单调性与 $Y\subseteq K(Y)$ 明显。
- 因此当 $|Y|\ge W>h>\delta$ 时 $|K(Y)|^M=|Y|^M$（这里 $\delta<h$ 是全程的：$h>\delta$）。以下所有等号都靠这一吸收；原文 L43 已写“$\delta$ 小”但未显式写 $\delta<h<W$，属低优先注记 A-N1。

**（B）式 (A1) 的四个等号：绿。**
- $W(r)>h$：对 $|Y|^M\le h$ 的 $Y\in M$，高源逃逸（$z_n\le\Phi^n(x)$、$z_n\in C(\Phi^n(x))$ 对任意起点 $x$，`RightMap §5`）说明 $\vec r$ 也最终避开 $Y$（$r_{i+1}=\Phi(r_i)$，$z_i\in C(r_i)$），故 $W(r)>h$；同理 $W(u),W(w)>h$（用 `HighTableEscape §3` 末段）。原文 L21 已说“由高源逃逸，上述四个宽度都大于 $h$”，这里只把 $W(r)>h$ 的依据写清。
- $W(\vec r)=W(\vec u)$：若 $Y$ 覆盖 $u$（$\forall n\,u_n\in Y$），由定理 Q $\{u_n\}\equiv\{r_0,\ldots,r_n\}$：对每个 $i\le n$，固定 $u_n$ 的每张基础图固定 $r_i$，故 $r_i\in C(\{u_n\})\subseteq K(Y)$（取 $A=\{u_n\}$）；所以 $K(Y)$ 覆盖 $r$，$|K(Y)|^M=|Y|^M$（$|Y|\ge W(u)>h>\delta$）给出 $W(r)\le W(u)$。反向同理（用 $Q$ 的反方向：固定 $r_0,\ldots,r_n$ 固定 $u_n$）。故等号。
- $W(\vec u)=W(\vec w)$：若 $Y$ 覆盖 $u$，由引理 G $u_{n+1}\equiv\{u_n,w_n\}$，固定 $u_{n+1}$ 固定 $w_n$，故 $w_n\in C(\{u_{n+1}\})\subseteq K(Y)$；$K(Y)$ 覆盖 $w$，$W(w)\le W(u)$。反方向：若 $Y$ 覆盖 $w$，则 $u_0\in Y$ 加上（$u_0$ 单独添入不改变无限基数）经归纳：固定 $u_0,w_0,\ldots,w_{n-1}$ 固定 $u_n$（每步用 $u_{i+1}\equiv\{u_i,w_i\}$），故 $u_n\in C(\{u_0,w_0,\ldots,w_{n-1}\})\subseteq K(Y\cup\{u_0\})$；于是 $W(u)\le\max(W(w),1)=W(w)$（用 $\delta$ 吸收）。故等号。联合历史 $f=\langle(u_n,w_n)\rangle$ 的共同宽度同理：覆盖 $u$ 的 $Y$ 经 $K$ 同时覆盖 $w$；反之覆盖联合历史必覆盖 $u$。故 $W(f)=\Lambda$。无选择。
- $W(\vec z)\le\Lambda$：若 $Y$ 覆盖 $r$，由 RightMap §5，$z_n\in C(r_n)$（$z_0=h$ 亦被基础图固定；$z_n\le\Phi^n(u_0)=r_n$ 且 $z_n\in C(r_n)$），故 $z_n\in C(\{r_n\})\subseteq K(Y)$，$K(Y)$ 覆盖 $z$；用 $\delta$ 吸收得 $W(z)\le W(r)=\Lambda$。原文 L35 的“由右秩函数 §5，$z_n\in C(r_n)$”正确。
- $h<W(\vec z)$：由高源逃逸，任何 $|Y|^M\le h$ 的 $Y\in M$ 只命中有限多个 $z_n$（$z_n=\Phi^n(h)$，$n\ge1$；$z_0=h$ 也避开不了 $Y\ni h$ 的影响有限/尾段无关：若 $Y$ 覆盖整条 $z$，则它命中无穷多 $z_n$，与高源逃逸的最终避开矛盾；若 $Y$ 覆盖 $z$ 的所有 $n$，包含无穷多 $n\ge1$，故矛盾）。所以 $W(z)>h$。同理 $W(u),W(w)>h$ 需要 HighTableEscape §3 的末句（L51）“由 $z_i\in C(u_i)$ 和 $z_{i+1}\in C(w_i)$，同样的最终避开适用于父秩和右秩历史”；证明：若 $u_i$ 无穷多个落入 $Y$，对每个 $i$ 取 $m>i$ 的命中，$u_i\in C(u_m)$（RightMap §4），故 $z_i\in C(u_m)$（$z_i\in C(u_i)$ 且 $u_i\in C(u_m)$），于是 $z$ 全被 $K(Y)$ 覆盖，与 $W(z)>h$ 矛盾（$|K(Y)|^M\le h$）。原文 L43 的“由左投影可从任意晚项的固定性得到此前所有项的固定性”正是 $u_i\in C(u_m)$；这一点成立。
- $\Lambda\le\mu$：$P\cup\{h\}\in M$（$P$ 为序数集，可 OD 定义；$h$ 为序数）覆盖四列；$|P\cup\{h\}|^M=\max(\mu,1)=\mu$（$P$ 无限，$h$ 添入不改；原文“把 $h$ 加入 $P$ 不改变 $\mu$”）。故 $W\le\mu$。$z_n$ 的 $z_0=h\notin P$ 无碍，$n\ge1$ 的 $z_n\in P$ 由稳定种子区间/高源构造（`ConeEscape §2`），原文 L34 已说“$f(n)=z_{n+1}$”。
- 注意原文并未声称 $W(z)=\Lambda$；式 (1) 只给 $\le$。正确，且 $W(z)$ 可能更小是允许的。

**（C）§3 的 $x_n$ 与 $\mathcal S$：绿。**
- $Y\in M$ 覆盖 $u,w$ 且 $|Y|^M=\Lambda$：由 $W(u)=\Lambda$ 取覆盖 $u$ 的 $Y_0$，$K(Y_0)$ 覆盖 $w$（$w_n\in C(\{u_{n+1}\})$ 需 $u_{n+1}\in Y_0$；既然 $Y_0$ 覆盖全部 $u$，是）且 $|K(Y_0)|^M=|Y_0|^M$（$|Y_0|\ge\Lambda>h>\delta$）；故存在同时覆盖 $u,w$ 的 $Y$。$f\restriction(n+1)\in(Y\times Y)^{<ω}$，$c$ 是 HOD 单射。$x_n$ 在 V 中有定义。
- 若 $Z\in M$、$Z\subseteq\Lambda$、$|Z|^M<\Lambda$ 命中 $x$ 无穷：$c^{-1}[Z]$ 是 $M$ 中大小 $\le|Z|^M$ 的有限序列表集合（$c$ 单射）；所有 $s\in c^{-1}[Z]$ 的坐标之并 $U$ 在 $M$ 中大小 $\le|Z|^M\cdot\omega<\Lambda$（$\Lambda$ 无限 HOD 基数，$|Z|<\Lambda$），且命中 $f$ 的无穷长初段，故 $U$ 覆盖全部 $f$（对任意 $i$，取一个 $n\ge i$ 的命中，$u_i,w_i$ 在 $s=f\restriction(n+1)$ 的坐标中），与 $W(f)=\Lambda$ 矛盾。故 $x$ 最终避开 $Z$。$x:\omega\to\Lambda$（因 $c$ 的靶为 $\Lambda$），所以 $\Lambda\in\mathcal S$。
- 对 $\vec r$、$\vec z$：用各自的覆盖集与宽度 $W(r)=\Lambda$、$W(z)$ 重复上段；$\vec r$ 用单射 $c_r:(Y_r)^{<\omega}\to\Lambda$，$\vec z$ 用单射 $c_z:(Y_z)^{<\omega}\to W(z)$（不是 $\Lambda$，因为要对 $|Z|^M<W(z)$ 的小集证明最终避开，才能得 $W(z)\in\mathcal S$）。故 $W(z)\in\mathcal S$。注意 $W(z)$ 是 HOD 基数（$W$ 取 HOD 基数的最小值）；$\alpha(h)\le W(z)$ 由 $\alpha(h)=\min(\mathcal S\setminus(h+1))$ 且 $W(z)>h$。$\operatorname{cf}^V$ 的等式由 $\mathcal S$ 成员在 V 中 $\omega$-共尾（$\mathcal S$ 的定义/前篇结论）。原文 L60 的“把最小失败基数与真实宽度严格区分”成立：这里只给 $\alpha(h)\le W(z)$，没有把最小失败列当成真实逃避列。

**（D）“加强的最终避开”与“所有起点一致”：绿。**
- 对 $|Y|^M<\Lambda$，若 $Y$ 命中无穷多个 $u_n$，对每个 $i$ 取 $m>i$ 的命中 $u_m\in Y$；$u_i\in C(u_m)$（RightMap §4 的 $i<m$）故 $u_i\in C(\{u_m\})\subseteq K(Y)$，$K(Y)$ 覆盖 $u$，与 $W(u)=\Lambda$ 矛盾（$|K(Y)|^M\le\max(|Y|,δ)=|Y|<\Lambda$）。$w$ 同理用 $w_i\in C(w_m)$（RightMap §4）；$z$ 用 $z_i\in C(z_{i+1})$ 迭代（RightMap §5，$z_i\in C(z_m)$ 对 $i<m$）。
- “对同一 $\Phi$ 所有起点统一 $N$”：若不存在统一 $N$，则对每个 $i$ 有 $n_i\ge i$ 与 $x_i\in I$ 使 $\Phi^{n_i}(x_i)\in Y$；RightMap §5 的 $z_i\in C(\Phi^{n_i}(x_i))$ 对 $n_i\ge i$ 成立，故 $z_i\in K(Y)$ 全部 $i$，矛盾。这里没有对起点列作选择：对每个 $i$ 只取一个存在实例（若要写论证，需把“存在 $n,x$”作为单个否定实例；不需要选择函数；若要有序地选 $i$ 的见证，可用 $i$ 上的最小序数编码/反证）。原文说“沿用高源逃逸 §3 的下闭证明”，正确。
- 对 $\vec r$ 不能直接声称：因为 Q 只给有限前缀的共同固定关系，单个晚项 $r_n$ 不保证固定此前所有项（原文 L45）。正确。

**（E）§4 的 $R$ 有界分支、$y$ 与 OD 可恢复：绿。**
- 假设 $\mathcal R$ 有界；$\Lambda\in\mathcal S$（§3）且 $\Lambda>h$ 超过 $\mathcal R$ 的界，故 $\Lambda$ 不能 HOD 正则（否则 $\Lambda\in\mathcal R$）。因此 HOD 奇异。$\gamma=\operatorname{cf}^M\Lambda$ 是 HOD 正则，$\operatorname{cf}^V\gamma=\omega$（`MinimalEscape §3` 的奇异支，或 `GlobalCoverFailure §4` 的 $\gamma$ 论证），故 $\gamma\in\mathcal R$，于是 $\gamma< h$（$\mathcal R$ 有界且 $h$ 高于界）。原文 L64 正确；补一句“$\gamma\in\mathcal R$”更清楚。
- “在任意高的这类 $h$ 上都有满足条件的真实记录”：`GlobalCoverFailure` 的式 (1) 给任意高的构造高度，$h$ 可取高于界；`ActualWidths` 的 $\Lambda$ 由 §3 随该记录定义。真实记录的存在不要求统一选见证（每个 $h$ 一个存在实例）。
- “对‘在此高度存在宽度共尾度 $\gamma$ 的实际记录’用 `FixedIndexProduct §4` 的集合界论证”：把 $\gamma$ 的取值范围限制在 $\mathcal R$（集合）内；若每个 $\gamma$ 的“存在记录的高度”都不过某个界，则 $\mathcal R$ 个界之上取上确界仍得共同界，与“任意高都有某记录”矛盾；故某 $\gamma$ 在无界高度上出现。这是替代（集合 $\mathcal R$）而非选择。此 $\gamma$ 不必等于 $\alpha(h)$ 支的 $\gamma$（原文 L64 明说）。正确。
- 固定 $\gamma$ 后只取一次 $q$；$\rho_n=\theta_{q(n)}$，其中 $\theta_i$ 从 $h$ 以上起、HOD 中后继基数、共尾 $\Lambda$。$\rho_n$ 在 HOD 正则（后继基数），且 $\operatorname{cf}^V\rho_n>\omega$（否则 $\rho_n\in\mathcal R$ 但 $\rho_n>h>$界；$\rho_n$ 为 HOD 正则）。$\Lambda$ HOD 奇异，$\operatorname{cf}^M\Lambda\le h$？此处 $\gamma<\ h$，$\theta_i$ 长 $\gamma$、首项 $>h$ 的共尾列存在（HOD 内 $\Lambda$ 奇异，共尾度 $\gamma$，后继基数列可取）。$q$ 共尾，$k(n)\to\infty$。
- $k(n)=\max\{m\le n:x_m<\rho_n\}$ 同 §3；$y(n)=x_{k(n)}$（或 $0$）。$x_m$ 来自 §3 的真实前缀码，$x_m<\Lambda$（单射靶 $\Lambda$）。$y$ 满足统一宽度 $<\Lambda$ 的 $\mathrm{OD}(V_h)$ 表最终避开：正是 `FixedIndexProduct §3` 的证明，其中 $\lambda$ 只需是 $\mathcal S$ 成员且 $x$ 是其最终避开列（§3 的证明只用 $x$ 的最终避开的性质，不用 $\lambda=\alpha(h)$ 的具体最小性）；$\Lambda\in\mathcal S$ 且 $x$ 的最终避开由 §3 的 $c$ 证明。原文“由乘积检验 §3”可加一句“$\Lambda\in\mathcal S$，§3 的证明对 $\mathcal S$ 中任意 $\lambda$ 与相应最终避开列有效”。这是 A-N2。
- 加 §6 配对：$y^*$ 是 $\prod\rho_n$ 的配对列，$n\ge1$ 左投影 $y(n)$，$n=0$ 原样。还原 $f$：由 $y$ 的 $x_m$ 经 $c^{-1}$ 解码出 $f\restriction(m+1)$（因为 $y(n)=x_{k(n)}$ 且 $k(n)\to∞$；每个 $y(n)$ 对应某个 $m$，$c$ 单射），取并即全部 $f$。若用 $y^*$，先取左投影（首项不取），再解码。两向可定义性：$c$ 在 HOD 中有序数定义；$\Lambda$ 由 $f$ 的宽度定义（$W(f)$ 是 HOD 基数最小值）；$\theta$ 由 $h,\Lambda$ 的 HOD 规范后继基数列定义；$q\in V_h$；$G$ 的低参数 $\in V_h$。故 $f\in\mathrm{OD}(y^*)$、$y^*\in\mathrm{OD}(f,V_h)$。原文 L77 的“固定这些定义用到的有限序数元组”足够；无选择。
- L79 的限制（$y^*$ 不是实际右秩；只说明编码不可预测，不说明真实下一项不可预测）诚实且正确。

**（F）§5 闭包：绿（注意量词）。**
- 反设规则 $G$ 以固定序数参数、允许 $i<\xi$、每步 $v\in V_h$、固定有限低参数，最终（$n\ge N$）每步命中下一对 $(u_n,w_n)$。固定足够长的真实前缀（含 $u_N,w_N$ 之前的状态）。对固定历史，候选输出集合 $O=\{(u,w):G(\text{history},i,v)=(u,w),\ i<\xi,\ v\in V_h\}$ 由低参数消去（对 $v$ 与固定低参数都作为 $V_h$ 变量分层求并）有 HOD 覆盖，大小 $\le\max(h,|\xi|^M)$：这是 `FixedIndexProduct §1` 的证明，输出可以是序数或序数编码的对；固定历史作为序数参数，固定低参数作为变量一起遍历 $V_h$。$|\xi|^M<\Lambda$（$\xi<\Lambda$，$\Lambda$ HOD 基数）且 $h<\Lambda$，故 $\kappa=\max(h,|\xi|^M)<\Lambda$。
- 在 HOD 内从固定前缀对所有候选作有限步闭包：每一步每个状态有至多 $\kappa$ 个候选；长度 $n$ 的有限序列数 $\le\kappa^n$，所有有限步并 $\sum_{n<ω}\kappa^n=\kappa\cdot\omega=\kappa<\Lambda$（这里 $\kappa$ 为无限基数；$\kappa\ge h>\omega$）。闭包 HOD 覆盖所有可达坐标。若从 $N$ 起每步命中下一对，则从固定前缀开始归纳，实际 $(u_n,w_n)$ 全部在闭包中（$n\ge N$），故整条联合历史（加有限前缀）被一个 HOD 大小 $\kappa<\Lambda$ 的集合覆盖，违反 $W(f)=\Lambda$。矛盾。
- 规则若只读父秩历史、预测下一父秩，或只读右秩历史、预测下一右秩，同理；“只读”规则是上述规则的特例（输入信息更少，闭包只会更小）。原文 L85 的两句正确。量词为“不存在规则 $G$ 使 $\exists N\forall n\ge N$ 命中”，即否定“最终每步”；没有把它写成“对每个 $n$ 单独”而交换量词。

**（G）§6 当前右秩闭包、放宽未来目标、精确宽度：绿。**
- 反设 (A3)：$\exists N\forall n\ge N\ \exists i<\xi\ \exists v\in V_h$，$G(s_n,i,v)=w_n$。固定历史（$s_n$ 含到 $u_n$ 的前缀）作参数；候选 $w$ 集合的 HOD 覆盖大小 $\le\kappa$（同上；固定历史是有限联合序数）。对每个候选 $w$，下一父秩 $u_{n+1}\in J(u_n,w)$（FixedRanks 定理 J：$J(\alpha,\beta)$ 的序型 $<\delta$；这里 $w$ 是候选右秩，$u_{n+1}\in J(u_n,w)$ 对所有可能的 $u_{n+1}$ 成立；也可用引理 G 的 $u_{n+1}\in C(\{u_n,w_n\})\subseteq J$ 或 $J$ 的序型界）。$J$ 的枚举在 HOD 中，大小 $<\delta$；分支因子 $\kappa\cdot\delta=\kappa$（$\delta<h\le\kappa$）。有限步闭包大小 $\le\kappa<\Lambda$（同 §5 的 $\kappa^n$ 计算）。若 (A3) 成立，从 $N$ 起归纳所有实际 $w_n,u_{n+1}$ 被闭包覆盖（$w_N$ 是状态 $s_N$ 的输入 $u_N$ 与 $w_N$? 注意 $s_N$ 含 $u_N$ 但不含 $w_N$；$s_N$ 的“当前右秩”$w_N$ 是规则输出；先由 (A3) 得 $w_N$，再加 $J(u_N,w_N)$ 得 $u_{N+1}$，然后 $s_{N+1}$；归纳）。故闭包（加固定前缀）覆盖 $(u_n,w_n)$ 尾列，含无限多对，与 $W(f)=\Lambda$ 矛盾。故 (A3) 不成立。
- 放宽到任意未来 $w_m$（$m\ge n$）：若规则输出 $w_m$，则 $w_n\in C(w_m)$（RightMap §4：$w_n\in C(w_m)$ 对 $n<m$；$m=n$ 自反），$C(w_m)$ 序型 $<\delta$（引理 1/右秩函数 §2 的 $C$ 界），故在闭包中先加入 $C(w_m)$ 的 $<\delta$ 个候选 $w_n$，再对每个候选走 $J(u_n,w_n)$ 得 $u_{n+1}$；分支因子仍 $\kappa\cdot\delta=\kappa$。若规则每步能从某 $n$ 起命中某个未来 $w_m$，闭包覆盖整条右秩尾列，矛盾。故对每个固定规则，否定“最终每步存在未来命中”：即 $\forall N\exists n\ge N\forall i<\xi\forall v\forall m\ge n$，输出 $\ne w_m$。这正是 L104 的“无穷多个实际状态，其全部输出同时漏掉从该处开始的整条右秩尾列”。量词上：原 (A3) 是 $\exists N\forall n\exists i,v$；其否定是 $\forall N\exists n\forall i,v$，未交换 $\exists i$ 与 $\forall n$；放大目标 $w_m$ 同样是“对给定规则不存在最终每步的任意未来命中”，其否定给每个 $n$ 的所有 $i,v$ 输出都避开整个未来尾列。原文把这一步放在“放宽 (2) 的命中目标”之后，逻辑正确。
- **精确宽度**：反向取 $Y\in M$ 覆盖 $\vec w$、$|Y|^M=\Lambda$（$W(\vec w)=\Lambda$）。HOD 有双射 $b:\Lambda\to Y$（$Y$ 的 HOD 基数 $\Lambda$；HOD AC）；规则读状态 $s_n$（可读出 $u_n$ 与 $w$ 历史）并输入 $i<\Lambda$，输出 $b(i)$。对每个 $n$（充分大甚至所有）存在 $i$ 使 $b(i)=w_n$，故每步命中（索引 $\xi=\Lambda$）；对“任意未来右秩”同样枚举 $Y$ 命中某个 $w_m$（事实上 $w_n$ 已在 $Y$）。下界：若某规则索引 $\xi<\Lambda$ 最终每步命中（当前或任意未来），§5/§6 的闭包反证给出矛盾。故最小 HOD 索引基数为 $\Lambda$。这里“允许事后为这条历史选有限序数参数”：$Y$ 是 HOD 集，其枚举 $b$ 可用定义 $Y$ 的有限序数参数定义；下界对任意固定参数仍成立。诚实声明 L106“没有排除间歇命中或仅一次命中”正确：§5/§6 只排除“从某处起每一步”；一次或无穷多次间隔命中的规则不被排除（`OrbitLag` 才给出必要条件的分析）。

### 4.4 依赖清单（含选择）

| 步骤 | 依赖 | 是否用选择 |
|---|---|---|
| $W$、$K$ | `HighTableEscape §3`、`RightMap §2/§4/§5`、HOD 内 AC | 否（V 中仅 HOD 内基数运算） |
| (A1) 等式 | 定理 Q（`OrbitCover §1`）、引理 G、RightMap §4/§5、$\delta<h$ | 否 |
| §3 $x_n$、$\Lambda\in\mathcal S$ | 单射 $c$ 在 HOD 中存在（HOD AC）、HOD 基数、$W$ | 否（$c$ 为单个 HOD 选择） |
| §4 $\mathcal R$ 有界支 | `FixedIndexProduct §4` 的替代/纤维、`MinimalEscape §3`、单次 $q$ | 否 |
| §5、§6 闭包 | 低参数消去（`FixedIndexProduct §1`）、定理 J、有限步闭包、序数基数 | 否 |
| 精确宽度上界 | HOD 对 $Y$ 的枚举（HOD AC） | 否（HOD 内 AC） |

### 4.5 低优先文字注记（不影响绿）

- **A-N1**：L38/L43 的等号 $W(r)=W(u)=W(w)$ 与 $W(z)\le W(r)$ 用 $K$ 时需显式写 $\delta<h<W$，故 $|K(Y)|^M=\max(|Y|,\delta)=|Y|$。补一句“因 $\delta<h\le W$，$K$ 的 $\delta$-开销不增大宽度”。
- **A-N2**：L70“由乘积检验 §3”应加“$\Lambda\in\mathcal S$，`FixedIndexProduct §3` 的证明只用该 $\lambda$ 的最终避开列与 $\mathrm{OD}(V_h)$ 统一宽度表，故对 $\lambda=\Lambda$ 同样成立；它不要求 $\lambda=\alpha(h)$”。这防止读者以为 §3 只给 $\alpha(h)$。
- **A-N3**：L57–58 只写 $\alpha(h)\le W(z)\le\Lambda$；建议并写 $h<\alpha(h)$（来自 `GlobalCoverFailure §4` 的 $t<\alpha(t)$），以对应任务书的 $h<\alpha(h)\le\Lambda$。
- **A-N4**：L106 的“最小 HOD 索引基数”中的“索引基数”若指“序数 $\xi$ 的 HOD 基数”，请写明下界是对所有 $\xi<\Lambda$（包括非基数 $\xi$）排除，故最小值作为 HOD 基数恰为 $\Lambda$；原文语义已足够，补一词更精确。
- **A-N5（低，与 H-Y1 同源）**：§5 L83 “甚至允许规则本身另带有限个固定低参数”若指 $V_h$ 元素，则不能作为序数代码参数进入 OD 规则；处理方式同 H-Y1：把它与每步 $v\in V_h$ 一同作为 $V_h$ 低位变量并入低参数消去（或与规则读数一同遍历），固定序数参数则留在 OD 代码中。这只扩大候选集，不改变 §5 的否定结论；建议在 §5 前加一句与 `HitGaps §1` 相同的术语说明。

**反例搜索记录**：试把 $W(z)$ 强行等号化（文件明确只给 $\le$，$W(z)$ 更小不矛盾）；试在 §5 令规则输出多个候选而非单值（单值已是最强；多值会更大闭包但同样被 $\kappa$ 吸收）；试把“每步命中”与“间歇命中”混同（§5/§6 的假设是 $\exists N\forall n$，§6 L106 明确没有排除间歇/一次）。未找到反例。

---

## 5. `HitGaps.md`

### 5.1 精确命题与量词

**高度与表族（§1 L9–15）**：$H=H(h)$、$I=[h,H)$、$R=R(h)$。考虑所有 OD 部分函数
$$
g:I\times h\rightharpoonup I
\tag{H0}
$$
的集合（OD 按项目约定为 HOD/序数可定义，代码仅编码定义高度、公式与有限序数参数）。对每个 $g$ 取首定义代码 $c_g$（最小序数），加填充使 $c_g>H$ 且各分量不超过代码；替代给出共同严格上界 $T$，并令 $T$ 超过前篇所需界。随后按 `AdaptiveCover` 选 $s$（有无界延伸），取 $d$ 源 $>T+\omega$、$d(h)=k>h$，取 $e$ 使 $L=e(h)>d(T)+\omega$，保留 $b_0=π(k,d(z))>H(k)$（$H<z<T$）并稳定高于 $d(T),b_0$ 的初始序数以内的种子（`ConeEscape §2`）。
**式 (1)（L17–23）**：给定一般预测器（读取 $(E_0,\ldots,E_n)$、步数、任意 $v\in V_h$，可带有限固定低参数/读取由其统一可定义的父秩、此前右秩等），若它在时刻 $n$ 命中某个 $w_m$（$m\ge n$），则存在 $i<h$ 使
$$
g(u_n,i)=w_n.
\tag{H1}
$$
这里 $g$ 是 §1 表族中的一张（所有原规则化简后的表都在预先收齐的表族内；只用单向蕴涵，允许放宽表多命中）。
**§2 提升引理（L39–49）**：固定表 $g$，$c=c_g$，令
$$
W=\{X\subseteq h:d(c)\in e(X)\},\quad b=\rho_h(W).
\tag{H2}
$$
则 $W$ 含全部尾段、$b\in I$，稳定种子时 $b\in P$。若 $g(x,i)=y$，则
$$
\Phi(y)\sqsubseteq\{b,\Phi(x)\},
\tag{H3}
$$
其中 $x\sqsubseteq A$ 指 $x\in C^+(A)$（允许有限低标记）；$x\sqsubseteq y$ 为单点。$p$ 固定 $b,\Phi(x),i$ 时，秩保护与引理 G 的元组形式给出 $p(W)=W,p(D_x)=D_x,p(J)=J,p(D_y)=D_y$，从而固定 $\Phi(y)$。
**§3–§4**：$u_{n+1}\equiv\{u_n,w_n\}$、$w_{n+1}\equiv\{w_n,\Phi(w_n)\}$，由 (H3) 得
$$
w_{n+1+j}\sqsubseteq\{u_{n+1+j},\Phi^j(b)\}\quad(j\ge0).
\tag{H4}
$$
对 $t\in I$，$B_t=\{m:w_m\sqsubseteq\{u_m,t\}\}$ 不含尾段；有限个 $B_t$ 的并也不含尾段；对任意 $k\ge1,N$ 得
$$
\boxed{\ \forall k\ge1\ \forall N\ \exists a\ge N\ 
\forall n\in[a,a+k)\ \forall v\in V_h\ \forall m\ge n\ 
G(\vec E\restriction(n+1),v)\ne w_m.\ }
\tag{H5}
$$
**§5 (6)**：对给定 $G$，在时刻 $n$ 用低序号指定 $i\le n$，重放 $G$ 在前缀 $i$ 的全部输出，所得规则在任意晚的任意长区间上满足
$$
\{G(\vec E\restriction(i+1),v):i\le n,\ v\in V_h,\ G\downarrow\}
\cap\{w_m:m\ge n\}=\varnothing.
\tag{H6}
$$
对给定的可数规则列（逐条固定为 OD，无需统一 OD 定义），外部递归取不交的任意晚区间（第 $k$ 个长 $k+1$，同时处理前 $k+1$ 个规则）成立；每步合并规则后取最小合格起点，无需 AC。适用范围：若索引宽度 $\xi<\Lambda$ 且 $|\xi|^{\mathrm{HOD}}\le h$，可先作 HOD 编号仍有 (H6)；若 $h<|\xi|^{\mathrm{HOD}}<\Lambda$，只能得上一轮的无穷多次漏猜（L116 诚实限制）。

### 5.2 判定

**黄灯（主定理绿；红 0），5 条低优先。** 表族成集、首定义代码与替代共同界、式 (H1) 的单向归约、提升引理 (H3)、有限步后移/有限并 \(B_t\) 不含尾段与 (H5)、§5 的可数规则列递归都成立；未发现隐藏 AC/DC、量词交换或高度越界。需补文字：**H-Y1** 固定低参数与 OD 表代码的兼容说明；**H-Y2** $W\in\mathcal W_h$、$b\in I$、$b\in P$ 的依据；**H-Y3** $B_t$ 的 HOD 大小估计与 $\delta<h$ 的显式化；**H-Y4** $T$ 与 $z$ 的存在/次序及 $L>\sigma$ 的显式化；**H-Y5** 未来命中枚举 $C$ 的引用展开。

### 5.3 逐项核对（最易错环节）

已核对的 2–3 个最易错环节：(i) 表族 $I\times h\rightharpoonup I$ 成集、首代码按序数最小、替代给 $T$；(ii) (H1) 的“未来命中 $w_m\Rightarrow$ 当前命中 $w_n$”只用单向蕴涵与定理 K；(iii) $B_t$ 的 $C^+$ 集合 HOD 大小 $\le h$ 与 (H5) 的 $A+j\subseteq B_{\Phi^{j-1}(b)}$ 索引对齐。另加固定低参数的 H-Y1 边界。成立理由均在下方给出。

**（A）OD 表族是集合、首代码、替代共界（§1 L9–13）：绿。**
- “所有 OD 部分函数 $g:I\times h\rightharpoonup I$ 构成集合”：OD 函数即属于 HOD 的函数（其传递闭包由序数、有穷元组组成，故 OD 与 HOD 在这些函数上等价）；HOD 是 ZF 可定义类，$I\times h\times I$ 是集合，$P(I\times h\times I)\cap\mathrm{HOD}$ 由分离是集合。这里不是“存在真类多个定义”的集合论承诺；只取函数的集合（每个函数在 $\mathcal P(I\times h\times I)$ 内）。
- 首定义代码 $c_g$：OD 定义可用（高度 $\zeta$、公式 $m$、有限序数参数 $\vec a$）的序数代码；每个 $g$ 至少有一个定义，所有代码是序数集合的非空子集，故最小存在。填充：把代码取到 $>H$ 且保留各分量 $\le$ 代码的绝对编码（常用 padding）；$c_g$ 仍是 $g$ 的一个定义代码。对每个 $g$ 取一个 $c_g$ 是**序数最小**，不是选择；$g$ 的范围是集合，由替代得到 $\{c_g\}$ 是集合，$T$ 为其上确界 $+1$ 即可。**替代共同界成立**，无 AC。
- “所有原规则的化简都在先前已经收齐的表集合内”：每个原规则（OD，含有限固定低参数/固定估计）经 `FixedRanks` 定理 K 对“所有同末秩超滤子前缀及低参数”求并，得到一个 OD 规则；再用低序号打包 $n,i$，其图是一张 OD 函数 $I\times h\to I$，即 §1 表族成员。因为表族是在选 $d,e$ 之前收齐的，且定义不依赖 $d,e$ 或 $h$ 的见证（只依赖 $h,\delta$ 与 $I$ 的序数参数），其代码 $<T$；之后选 $d,e$ 使 $d(c_g)<L$ 等，故 (H3) 的 $c=c_g$ 对所有原规则可用。关键是没有把 $T$ 选在 $d,e$ 之后；原文 L13“在选图前令 $T$ 也超过前篇所需的界”正确。
- **H-Y1（中）**：L17 “可加入有限个固定低参数”若指 $V_h$ 元素，则直接把它放进表定义会使 $g$ 依赖 V_h 参数，无法用只编码有限序数参数的代码 $c_g$ 表示（H2 的 $d(c_g)$ 需要序数代码）。正确理解：定理 K 的“对所有同末秩前缀及低参数求并”中，**低参数/低输入变量遍历 $V_h$**；固定低参数也被吸收进这个变量（可把固定参数与变化的 $v$ 配对为 $V_h$ 中一个参数，或对全体 $V_h$ 参数求并）。这样得到的 $g$ 仍 OD，并**超覆盖**原固定参数规则（只多命中，符合 (H1) 单向）。补丁：在 L17 后加：“这里的固定低参数不写进表 $g$ 的定义；它们与每步 $v$ 一同作为 $V_h$ 低位变量并入定理 K 的求并，故 $g$ 仍为 OD，代码 $c_g$ 为序数。”若作者原意是低序数参数，则无需此补丁；但应统一术语。
- 若原规则带**固定低序数参数**（不是 $V_h$ 元素）：它们在 OD 代码的有限序数参数中，完全允许；无问题。

**（B）$h$ 的选择与 (H1)：绿。**
- $b_0$ 与 $H(k)$：选 $z$ 使 $H<z<T$ 需 $T>H+1$；$c_g>H$ 且 $T$ 为所有代码的严格上界，故 $T>H+1$ 可确保（取 $z=H+1$ 若 $T>H+2$；一般选 $T$ 时留出该空间；原文 L15 的“例如可先取 $b_0=\pi(k,d(z)),\ H<z<T$”就是此选法）。$b_0=\pi(k,d(z))>H(k)$：$z>H$ 给 $d(z)>d(H)=H(k)$（$H$ 为 $h,\delta$ 的函数，$d$ 初等）；$b_0>\pi$ 的右坐标 $d(z)$（由 $\pi$ 最大坐标先行的定义）故 $b_0>H(k)$。$b_0\in P$ 由稳定种子区间包含 $b_0$ 的安排（稳定到高于 $b_0$ 的初始序数）得到。
- (H1)：原规则读取 $(E_0,\ldots,E_n)$；若命中 $w_m$（$m\ge n$），由 RightMap §4 $w_n\in C(w_m)$（$n\le m$）；对输出 $w_m$ 枚举 $C(w_m)$ 的候选（序型 $<\delta$），把命中“未来 $w_m$”变为“当前 $w_n$”。随后 `FixedRanks` 定理 K 将所有同 $u$ 的前缀及 $V_h$ 输入合并成 $g(n,u_n,i)$；再编码 $(n,i)\in\omega\times h$（存在序数配对 $<h$，因 $h$ 为无限基数）。若命中输出 $w_m$ 有多个候选，枚举其 $C$ 并可能额外命中，允许；只需单向。**若原规则有固定 $V_h$ 参数**，按 H-Y1 把所有固定参数并入 $V_h$ 变量求并；$g$ 仍是 OD 表（超覆盖），代码在表族内。正确。
- T 的“也超过前篇所需的界”：`HighTableEscape §1` 需要 $T>R(h)+\omega$ 等；在本篇的 $T$ 取上界时取最大值即可。由于 $T$ 是替代得到的确定性序数，令 $T'=\max(T,\text{旧界}+1)$ 仍为序数；选 $d$ 的源 $>T'+\omega$、$e(h)>d(T')+\omega$。原文 L15 未点名旧界，但“前篇所需的界”指 `HighTableEscape` 的 $T$ 与 $R(h)+\omega$；补丁（H-Y4）：写成 $T'=\max\{\sup_g c_g+1,\ T_{\text{高源}},\ R(h)+\omega\}+1$，并令 $d,e$ 超过 $T'$。无实质缺口。

**（C）§2 的 $W$ 与 $b$：绿，缺两行（H-Y2）。**
- $W\in\mathcal W_h$：用 $[g]\mapsto e(g)(d(c))$ 把 $h^h/W$ 保序嵌入 $L=e(h)$（商良序），因为 $d(c)<L$（$c<T<d(T)<L$）。故 $W$ 是 $\mathcal W_h$ 成员，$\rho_h(W)$ 有定义。
- “$W$ 含全部尾段”：$X=h\setminus\beta$（$\beta<h$）。$e(X)=e(h)\setminus e(\beta)=L\setminus e(\beta)$（初等性保差集）；$e(\beta)<h$（$e\restriction V_h=d\restriction V_h=s$，$s[h]\subseteq h$）；而 $d(c)>H(k)>h$（$c>H$ 且 $d(H)=H(k)$），故 $d(c)\in L\setminus e(\beta)=e(X)$。因此所有尾段 $X$ 属于 $W$。于是 $W$ 含尾段，$\rho_h(W)\ge h$（主超滤子秩下界；RankCones L23），且 $\rho_h(W)<H(h)$，故 $b\in I=[h,H)$。
- $b\in P$：$W=U^e_{d(c)}$（种子 $d(c)$）；稳定区间到高于 $d(T)$ 的初始序数 $\sigma$ 且 $L>\sigma$（或 $\sigma\le L$ 取最小）时 $d(c)<d(T)<\sigma$，故 $U^e_{d(c)}\in\mathcal W^\infty$，$b\in P$。原文 L15 的“稳定高于 $d(T),b_0$ 的初始序数以内”已包含 $d(c)$，但需与 $e$ 的 $L$ 条件合写（H-Y4；同 G-Y1/P6）。
- $b$ 只取一次（对固定 $g$）；依赖 $c_g$ 而非 $d,e$ 的定义参数？$W$ 用 $e$，$b$ 依赖两图；但在固定图后固定 $g$ 的 $b$，证明 (1) 对所有 $t$。正确。

**（D）提升引理 (H3)：绿。**
- $f_i:h^2\to h$ 构造：给定 $(a,t)$，按 $a$ 解码“集合结构中定义”的唯一对象；若为部分函数且其在 $t$ 处有 $i$ 项输出 $<h$，则输出该值，否则填 $0$。$f_i$ 由 $h,i$ 与固定语法定义，$f_i\in V_R$（$R$ 留足满足关系）；它不依赖 $d,e,g$ 为参数。对 $c=c_g$ 与 $x$，在 $(d(c),d(x))$ 处计算：
  $$
  e(f_i)(d(c),d(x))=d(g)(d(x),d(i))=d(y).
  $$
  这里用 $e(i)=d(i)$（$i<h$ 时 $e\restriction V_h=d\restriction V_h$）、$d(y)<H(k)<L$、$d(c)<L$，以及在 $e$ 的源中正确计算满足关系（源高度余量）；$d(g)$ 是 $g$ 沿 $d$ 的像，解码唯一性由初等性保持。
- 令 $J$ 为沿 $e$ 用种子 $(d(c),d(x))$ 在 $h^2$ 上导出的联合超滤子；其边缘 $W,D_x$，$ (f_i)_*J=D_y$（由上式）。若 $p$ 是基础图（固定 $h,\delta$ 与有限低标记 $B$，临界点 $<\delta$）且固定 $b=\rho_h(W),\Phi(x)=\rho_h(D_x),i$，则：
  - 秩保护给 $p(W)=W$、$p(D_x)=D_x$（比较秩保护；$p$ 固定秩）；
  - 引理 G 的元组形式给 $p(J)=J$（$p$ 同时固定两边缘；这里用 **Marginal 的有限元组形式**，原二元版见 `03_辅助/Marginal.md:9–28`，多元由有限并坐标的同一对角论证重复；无选择）。
  - $p$ 固定 $i,h$ 及语法，故 $p(f_i)=f_i$；于是 $p(D_y)=p((f_i)_*J)=(f_i)_*p(J)=D_y$，故 $p(\Phi(y))=\Phi(y)$（$\Phi(y)=\rho_h(D_y)$，$p$ 固定 $h,D_y$）。这证明 (H3)。
- 没有把“同边缘的任意两张联合超滤子相等”：只用 $p(J)=J$（来自 $p$ 固定 $W,D_x$ 与 G 的元组形式）和 $p(f_i)=f_i$；也没有要求 $p$ 固定 $d,e,g,c$（$c=c_g$ 仅用于定义 $f_i$ 与 $W$，但 $p$ 只需固定 $b$ 即可由秩保护得 $W$ 固定；$p$ 不固定 $g$ 也没关系，因 $f_i$ 只由 $h,i$ 与语法定义，$p$ 固定 $h,i$）。正确。
- 需注意 $p$ 固定 $i$：$i<h$ 是低序数，可加入低标记；或“基础图”的定义允许有限低标记 $B\ni i$；原文 L49 “若基础图 $p$ 固定 $b,\Phi(x),i$”已显式列出。无问题。
- **H-Y2**：L37 “因 $d(c)>H(k)$，$W$ 含全部尾段，故 $b\in I$”应补“$W\in\mathcal W_h$（$d(c)<L$）”；否则 $b=\rho_h(W)$ 无定义。另补 $d(c)<d(T)<\sigma$ 使 $b\in P$。补丁如上述。

**（E）§3–§4 的 (H4) 与 (H5)：绿。**
- 由 $u_{n+1}\equiv\{u_n,w_n\}$、$w_{n+1}\equiv\{w_n,\Phi(w_n)\}$：这两式分别来自引理 G（$u_{n+1}\equiv\{u_n,w_n\}$）与定理 P（对 $u_{n+1}\equiv\{u_n,w_n\}$ 施加 $\Phi$ 得 $w_{n+1}\equiv\{w_n,\Phi(w_n)\}$）。$u_{n+1}$ 与 $\{u_n,w_n\}$ 的等价在每组有限低标记下成立（低标记合并）。
- 由 (H3) 取 $g(u_n,i)=w_n$（(H1) 右成立）：$\Phi(w_n)\sqsubseteq\{b,\Phi(u_n)\}=\{b,w_n\}$；$w_{n+1}\equiv\{w_n,\Phi(w_n)\}$ 给 $w_{n+1}\sqsubseteq\{b,w_n\}$；又 $w_n\sqsubseteq u_{n+1}$（因 $u_{n+1}\equiv\{u_n,w_n\}$），故 $w_{n+1}\sqsubseteq\{b,u_{n+1}\}$。这是 (H4) 的 $j=0$。归纳：设 $w_m\sqsubseteq\{u_m,\Phi^j(b)\}$？更直接地，若 $w_m\sqsubseteq\{u_m,t\}$，则
  $$
  \Phi(w_m)\sqsubseteq\{\Phi(u_m),\Phi(t)\}=\{w_m,\Phi(t)\}
  $$
  （用 (2) 的 $x\sqsubseteq A\Rightarrow\Phi(x)\sqsubseteq\Phi[A]$），且 $w_{m+1}\equiv\{w_m,\Phi(w_m)\}$，故 $w_{m+1}\sqsubseteq\{w_m,\Phi(t)\}\sqsubseteq\{u_{m+1},\Phi(t)\}$（因 $w_m\sqsubseteq u_{m+1}$）。得 (H4) 对 $t=\Phi^j(b)$，$j$ 增。没有假定 $\Phi$ 与 $g$ 交换；只在每步用定理 P 的 $x\sqsubseteq A$ 与 $u_{n+1}\equiv\{u_n,w_n\}$。正确。
- $B_t$ 不含尾段：若 $\forall m\ge N\ m\in B_t$，即 $w_m\sqsubseteq\{u_m,t\}$；由 $u_{m+1}\equiv\{u_m,w_m\}$ 与 $w_m\sqsubseteq\{u_m,t\}$ 得 $u_{m+1}\sqsubseteq\{u_{m+1},?\}$？需用 $u_{m+1}\equiv\{u_m,w_m\}$：固定 $\{u_m,t\}$ 的图固定 $u_m,t$，故固定 $w_m$（因 $w_m\sqsubseteq\{u_m,t\}$），故固定 $\{u_m,w_m\}$，故固定 $u_{m+1}$（由等价）；归纳 $u_m\sqsubseteq\{u_N,t\}$ 对所有 $m\ge N$。于是所有 $u_m$（$m\ge N$）属于
  $$
  Y=\{x\in I:x\sqsubseteq\{u_N,t\}\}=C^+(\{u_N,t\})\cap I.
  $$
  **H-Y3**：$Y\in M$、$|Y|^M\le h$ 的证明：$u_N,t\in I$ 是序数（#HOD 对象）；$C^+(\{u_N,t\})=\bigcup_{B\in[h]^{<\omega}}\widehat C_B(\{u_N,t\})$（或相应的 $\widehat C_B$ 记法）；每个 $\widehat C_B$ 序型 $<\delta<h$；$|[h]^{<\omega}|=h$（$h$ 无限基数），故 $|Y|^M\le h\cdot\delta=h$；$Y$ 由 $u_N,t,h,\delta$ 定义，故 $Y\in M$。原文 L86 写“对每个有限低标记集先有长度小于 $\delta$ 的枚举，再按 $h$ 编码有限标记和位置即可”，正确，但需说明 $h$ 个有限标记（以及 $\delta<h$）的乘；补 H-Y3。这样 $Y$ 是 HOD 大小 $\le h$ 的集合，命中无穷多个 $u_m$（$m\ge N$），与 `HighTableEscape §3` 的父秩最终避开（L51；由 $z_i\in C(u_i)$）矛盾。备选：若 $u_N,t\in P$ 且仅一般高度，可用 `NoMarkedBound`（L86 已注明）。正确。
- 有限个 $B_t$ 的并：若 $m\in B_{t_i}$ 对所有 $i=1..k$？并集尾段意味着每个 $m$ 至少在某个 $B_t$ 中，但在证明尾段时，只需对每个 $m$ 统一有限组 $B_{t_i}$，仍可保留全部附加秩 $\{t_1,\ldots,t_k\}$；归纳得到 $u_m\sqsubseteq\{u_N,t_1,\ldots,t_k\}$，对应的 $C^+$ 集合仍是 HOD 大小 $\le h$（有限个 $t_i$ 可打包），故不含尾段。原文 L88 的“保留全部有限附加秩”正确。
- (H5)：设 $A$ 为原规则（允许未来命中 $w_m$）的时刻集，$n\in A$ 给 (H4) 对 $j\ge0$：$w_{n+1+j}\sqsubseteq\{u_{n+1+j},\Phi^j(b)\}$，即 $n+1+j\in B_{\Phi^j(b)}$。于是对 $j=1..k$，$A+j\subseteq B_{\Phi^{j-1}(b)}$，故
  $$
  \bigcup_{j=1}^k(A+j)\subseteq\bigcup_{i=0}^{k-1}B_{\Phi^i(b)}.
  $$
  右边有限并不含尾段，故对任意 $N$ 可取 $m\ge N+k$ 不在左边；于是 $m-j\notin A$ 对 $j=1..k$（若 $m-j=n\in A$，则 $m=n+j\in A+j$ 矛盾）。令 $a=m-k\ge N$，则 $[a,a+k)\cap A=\varnothing$，即 (H5)（原规则对任意 $v$，$m\ge n$ 的输出均不等于 $w_m$；部分函数未定义视为无命中）。±1 核对：$A+j$ 从 $j=1$ 对应 $B_{\Phi^{0}(b)}=B_b$，因 $A+1\subseteq B_b$；$A+j$ 对应 $\Phi^{j-1}(b)$。原文 L90 写“$\bigcup_{j=1}^k(A+j)\subseteq\bigcup_{j=0}^{k-1}B_{\Phi^j(b)}$”，与这里一致。正确。
- 该结论强于“无穷多次漏猜”：它给任意晚、任意长连续区间；不推出命中密度零（原文 L102 的自省正确）。

**（F）§5 (H6) 与可数规则列：绿。**
- 给定 $G$，定义 $H$ 在时刻 $n$ 读 $\vec E\restriction(n+1)$、$i\le n$ 与 $v$，输出 $G(\vec E\restriction(i+1),v)$（带低标签 $i$）。$H$ 是 OD 规则（$i,n$ 为序数输入/状态；$G$ 的定义参数固定；$i\le n$ 可检验）。将 (H5) 应用于 $H$：任意 $k,N$ 有 $[a,a+k)$ 使 $H$ 在 $n$ 的输出不命中 $w_m$（$m\ge n$），即对所有 $n\in[a,a+k)$、$i\le n$、$v$，$G(E\restriction(i+1),v)\ne w_m$（$m\ge n$）。这正是 (H6) 的“全部更早输出与未来尾列不交”。正确。
- 若 $G$ 只读秩历史（而非超滤子前缀），可从完整前缀恢复早先的秩输入（$u_i,w_i$ 是前缀的函数）；$H$ 仍可定义。原文 L112 正确。
- 可数规则列：给定 $G_0,G_1,\ldots$（每条 OD，但无统一 OD 定义亦可）。对每个 $k$，将 $G_0,\ldots,G_k$ 用有限低输入标签合并为一条 OD 规则 $H_k$（有限参数来自各 $G_j$ 的有限序数参数；$j\le k$ 是有限标签）。对 $H_k$ 用 (H5) 取区间 $[a_k,a_k+k+1)$ 晚于上一区间（因 (H5) 对任意 $N$，先取 $N>$ 上一区间终点；区间长度 $k+1$，再要求不交）。取最小合格起点 $a_k$（自然数最小）→ 递归在 $\omega$ 上定义，不需要 AC。这样每个 $G_j$ 在所有 $k\ge j$ 的选中区间上满足 (H6)，且区间两两不交。原文 L114 的“这里按给定列在外部作递归，没有把任意可数个高序数参数合成一条 OD 规则”正确。
- 适用范围：若索引宽度 $\xi<\Lambda$ 且 $|\xi|^{\mathrm{HOD}}\le h$，可先在 HOD 将 $\xi$ 编号入 $h$（HOD AC）再套用 (H6)；若 $|\xi|^{\mathrm{HOD}}>h$，$e(i)=d(i)$ 的保持不够，原文只承诺上一轮的无穷多次漏猜。诚实。

### 5.4 依赖清单（含选择）

| 步骤 | 依赖 | 是否用选择 |
|---|---|---|
| 表族成集/首代码/T | HOD 可定义、HOD∩函数集、序数最小、替代 | 否（V 中无选择；$T$ 来自替代） |
| $d,e$、稳定种子、$b_0$ | `HighTableEscape §1`、`AdaptiveCover §2`、`ConeEscape §2`（$L>\sigma$） | 否（单次存在） |
| (H1) | `FixedRanks §4` 定理 K、RightMap §4、低序数打包 | 否（打包用序数配对；低参数求并不选择） |
| (H3) | 引理 G 的元组形式、定理 P、秩保护、$f_i$ 构造 | 否（$f_i$ 由 $h,i$ 定义；$p(J)=J$ 单图） |
| (H4)/(H5) | 定理 P、引理 G、$u_{n+1}\equiv\{u_n,w_n\}$、$B_t$ 的 $C^+$ 大小 | 否 |
| §5 可数规则列 | 有限规则合并、自然数最小起点、$\omega$-递归 | 否（无 DC/AC） |

### 5.5 精确缺口/补丁

- **H-Y1**（中）：`HitGaps.md:17` “可加入有限个固定低参数”。**补丁**：加一句“固定低参数若在 $V_h$，不进入表 $g$ 的定义；它与每步 $v$ 一起作为 $V_h$ 低位变量并入定理 K 的求并，故 $g$ 仍是 OD，有首定义代码 $c_g$；这一步只扩大输出，符合单向 (H1)。” 若“低参数”本指有限序数参数，则在 §1 开头定义“低参数=有限序数参数（非 $V_h$ 元素）”，以免与 `FixedIndexProduct §1` 的“低参数枚举（$v\in V_h$）”混名。
- **H-Y2**（中）：`HitGaps.md:37` “因 $d(c)>H(k)$，$W$ 含全部尾段，故 $b\in I$”。**补丁**：前加“$W\in\mathcal W_h$（$d(c)<L=e(h)$，求值嵌入给商良序）”；后加“且由 $d(c)>h$ 及 $e(\beta)<h$（$\beta<h$），$e(h\setminus\beta)=L\setminus e(\beta)\ni d(c)$，故尾段确属 $W$，$\rho_h(W)\ge h$；又 $\rho_h(W)<H$，得 $b\in I$。”并在“稳定种子时 $b\in P$”处加“$d(c)<d(T)<\sigma\le L$，故 $U^e_{d(c)}$ 在已稳定的整表内”。
- **H-Y3**（中）：`HitGaps.md:86` “右侧所有可能值构成 HOD 中大小至多 $h$ 的集合。对每个有限低标记集先有长度小于 $\delta$ 的枚举，再按 $h$ 编码有限标记和位置即可。”**补丁**：补“$\delta<h$（全程 $h>\delta$）；$|[h]^{<\omega}|=h$；每个 $\widehat C_B$ 的序型 $<\delta$，故并的 HOD 大小 $\le h\cdot\delta=h$；该集由 $u_N,t,h,\delta$ 定义，故属于 HOD”；并强调“$h$ 为 HOD 基数（V 基数的 HOD 基数性）”，使 $h\cdot\delta=h$ 在 HOD 内成立。
- **H-Y4**（低）：`HitGaps.md:13–15` 的 $T$ 与 $z$：**补丁**：写“$T'= \max\{\sup_g c_g+1,\ T_{\text{HighTableEscape}},\ R(h)+\omega,\ H+2\}+1$；选 $z=H+1$（$H<H+1<T'$）；$d$ 的源 $>T'+\omega$，$e(h)>d(T')+\omega$；稳定初始序数 $\sigma>\max(d(T'),b_0)$ 并令 $L=e(h)\ge\sigma$（若 $\sigma$ 取大于 $\max$ 的最小初始序数，因 $L$ 为初始序数且 $>\max$ 有 $\sigma\le L$）。”这不是新数学，只是把隐含条件写全，与 G-Y1/P6 合并。
- **H-Y5**（低）：`HitGaps.md:17` “对每个输出值再枚举其 $C$，可将一次未来命中变为一次当前命中”中的 $C$ 是 $V_{R(h)}$ 的 $C$（含有限低标记的 $C^+$）；补一句“$w_n\in C(w_m)$ 对 $m\ge n$ 由 RightMap §4；$C(\{w_m\})$ 序型 $<\delta$，枚举用有限低标记编码 $i<h$”。原文引用已足够，可作可引用性补丁。

**反例搜索记录**：试在选图后更改表族/代码（失败：$T$ 与表族在选图前固定；原规则化简不依赖图）；试把固定 $V_h$ 参数直接放进 OD 代码（确实不能，但可由 H-Y1 的“并入 $V_h$ 变量求并”绕过，故非红灯）；试让 $B_t$ 的并含尾段（失败：有限附加秩保留在同一个 $C^+$ 集，$u_m$ 全在其中，与高源逃逸矛盾）；试在可数规则列中同时选所有规则的参数（失败：逐条 OD，有限合并每步只合并有限条，最小自然数起点）。未找到反例。

---

## 6. `IndividualCones.md`

### 6.1 精确命题与量词

固定满足 `HitGaps` 加强高度与 `P` 上有限共同上界的一对图及其 $\Phi:I\to P$（不再改变见证）。沿用 `ConeEscape §8` 的
$$
\mathcal A_t=\{A\in V_R:\exists B\in[h]^{<\omega}\ \forall p\in\mathcal P_B(\{t\})\ p(A)=A\},
$$
$t\in I$，$p$ 为 $V_R$ 上临界点 $<\delta$ 的初等自图。

1. **§1 L11–15**：对任何 OD 部分函数 $G(t,A,v)$（$t\in I,A\in V_R,v\in V_h$），存在单张 OD 部分函数 $g:I\times h\rightharpoonup I$，使
   $$
   \forall t\in I\qquad \operatorname{ran}g(t,\cdot)=L_G(t)
   :=\{G(t,A,v)\in I:A\in\mathcal A_t,\ v\in V_h,\ G(t,A,v)\downarrow\}.
   \tag{IC1}
   $$
   证明：对固定 $t,A$ 把 $V_h$ 输入分层（层高 $\eta<h$、层内递增序号），得到等值域的 $G'(t,A,i)$（$i<h$）；对 $t,i,B$ 收集 $A\in\mathcal A_t$ 被 $B$ 保护的输出 $Y_{t,i,B}$；用反射与充分晚 $Q_j$ 得 $\operatorname{otp}Y_{t,i,B}<\operatorname{crit}(Q_j)<\delta$；再用 $h$ 编码 $B,i$ 与位置。允许同时读 $x\sqsubseteq t$（$x\le_*t$）时，因 $C^+(t)$ 可单射到 $h$，可把 $x$ 的低序号加入输入，且 $\mathcal A_x\subseteq\mathcal A_t$。
2. **§2 (1)**：令 $b=b_g\in P$ 为 `HitGaps §2` 对表 $g$ 的附加秩，则
   $$
   \forall t\in I\quad b\sqsubseteq t\ \Longrightarrow\ \Phi(t)\notin L_G(t).
   \tag{IC2}
   $$
   证明：若 $\Phi(t)=G(t,A,v)$，由 (IC1) $\Phi(t)=g(t,i)$（某 $i<h$）。`HitGaps` (H3) 给 $\Phi^2(t)\sqsubseteq\{b,\Phi(t)\}$；又 $b\sqsubseteq t$，取 $A_0=\{t,\Phi(t)\}$，则 $\Phi[A_0]\subseteq C^+(A_0)$；有限合并标记得 $\Phi[A_0]\subseteq C_B(A_0)$，违反定理 O 的“$\Phi[A]\not\subseteq C_B(A)$”有限形式。对任意事先固定的 $a\in P$，用乘积引理取 $P$ 中同时支配 $a,b$ 的底，仍有 (IC2)。若规则读 $x\sqsubseteq t$，用 §1 最后一段的扩大表。
3. **§3 (2)**：固定 $a\in P$、$D=P\cap\uparrow a$。设 $\mathcal X'$ 是任意一个全由加强高源记录组成的子族（可为非 OD）；则按 `CofinalPrediction §1` 的小族定义，
   $$
   \mathcal J\restriction\mathcal X'=\{\varnothing\}.
   \tag{IC3}
   $$
   证明：任一 OD 规则 $G$（即 $L_G(t)$ 形式）对每一条记录 $r\in\mathcal X'$，取 (IC2) 的 $b_g$，再在 $P$ 中取 $a$ 与 $b_g$ 的共同上界 $x$（乘积引理），$x\in D$；对任何 $t\in D$ 且 $x\le_*t$，有 $b_g\le_*t$，故 $\Phi_r(t)\notin L_G(t)$。因此 $\mathcal X'$ 的每个非空子集都不小；$\mathcal J\restriction\mathcal X'=\{\varnothing\}$。
4. **§4 (3)**：对固定 OD 检验 $T(t,A,r)$ 与 OD 的加强高源记录族 $\mathcal B$，令
   $$
   S(t,A)=\{\Phi_r(t):r\in\mathcal B,\ T(t,A,r)\}.
   $$
   对每个 $r\in\mathcal B$，存在 $b\in P$ 使
   $$
   b\sqsubseteq t,\ A\in\mathcal A_t,\ T(t,A,r)
   \quad\Longrightarrow\quad
   \operatorname{otp}S(t,A)\ge (h^+)^{\mathrm{HOD}},
   \tag{IC4}
   $$
   且此时更精确地不存在由 $A$ 和有限序数参数定义的 $V_h$ 到 $S(t,A)$ 的部分满射。
   证明：若某些 $(t,A)$ 可覆盖，按 `Branching §1` 读首个有效代码，以 $v$ 为输入得单条 OD 规则 $G(t,A,v)$；对给定 $r$ 用 (IC2) 取 $b$，则在 $b\sqsubseteq t$ 且 $T(t,A,r)$ 的格上，若可覆盖就有 $\Phi_r(t)\in S(t,A)\subseteq L_G(t)$，与 (IC2) 矛盾。若某格 $\operatorname{otp}<(h^+)^{\mathrm{HOD}}$，则用 HOD 的 $h$ 满射到其序型，再用 $A,t$ 的递增枚举，得一个由 $A$、有限序数参数定义的部分满射 $V_h\to S(t,A)$，矛盾。

### 6.2 判定

**绿灯（红0，黄0；另附 3 条加强/说明 I-N1..I-N3）。** (IC1) 的统一编码、(IC2) 的提升—定理 O 反证、(IC3) 与第 17 轮小族定义的量词对齐、(IC4) 的首码法与“小序型即覆盖”反证均成立；未发现量词滑坡、隐藏 AC/DC 或高度越界。

### 6.3 逐项核对（最易错环节）

已核对的 2–3 个最易错环节：(i) (IC1) 的分层只对 $V_h$ 输入秩、不要求 $A$ 可良序；(ii) (IC2) 用 (H3) 与定理 O 的有限集合形式 $A=\{t,\Phi(t)\}$ 反证，不假定 $t\sqsubseteq\Phi(t)$；(iii) (IC3) 的量词是 $\forall G\exists b\exists x\forall t$（锥底依赖规则），正好是否定第 17 轮“小族”定义的量词；(iv) (IC4) 的首码法与“$\operatorname{otp}<(h^+)^M$ ⇒ 覆盖”的反证。理由均在下方给出。

**（A）(IC1) 的统一编码：绿。**
- 先按 $v$ 的秩 $\eta<h$ 分层，并在每层对输出按序数递增序号重排，得到 $G'(t,A,i)$，$i<h$（层高 $\eta$ + 层内序号都 $<h$，因 $h$ 为无限基数；每层输出集序型 $<h$，因为它是 $V_\eta$ 的部分函数像且 $h$ 封闭，$V_\eta$ 子集不能满射 $h$）。**这一步不要求 $A$ 可良序**：只对固定 $A$ 的 $V_h$ 输入分层，$A$ 只作 $G$ 的参数进入定义，不要求 $A$ 有枚举。原文 L17 正确。
- $Y_{t,i,B}$ 的 $\operatorname{otp}<\delta$：反射取 $V_{\tau}$ 正确计算 $G'$、$\mathcal P_B$ 保护条件与该行枚举；取充分晚 $Q_j$ 固定 $\tau$、$G'$ 的定义参数（$G$ 的 OD 参数）、$R,t,\delta,h,i,B$。$Q_j\restriction V_R\in\mathcal P_B(\{t\})$：$Q_j$ 固定 $t,h,\delta,B$，且 $\operatorname{crit}(Q_j)<\delta$（充分晚），故它固定每个 $A\in\mathcal A_t$（$B$ 保护的），从而固定该行所有输出；$Q_j$ 固定 $Y_{t,i,B}$ 这个集合（定义参数固定）并逐点固定其元素。若 $\theta=\operatorname{otp}Y_{t,i,B}\ge\operatorname{crit}(Q_j)$，$Q_j$ 固定 $Y$ 与 $\theta$，其递增枚举 $f$ 也固定（$f$ 由 $Y$ 定义）；$\theta>\operatorname{crit}$ 时 $f(\operatorname{crit})=Q_j(f(\operatorname{crit}))=f(Q_j(\operatorname{crit}))$ 矛盾（$Q_j(\operatorname{crit})>\operatorname{crit}$）；$\theta=\operatorname{crit}$ 时 $Q_j(\operatorname{crit})=\operatorname{crit}$ 与 $\operatorname{crit}$ 被移动矛盾。故 $\operatorname{otp}Y<\operatorname{crit}(Q_j)<\delta$。
- 统一 $g$ 的定义只用各 $Y_{t,i,B}$ 的序数枚举（$Y$ 的定义只依赖 $G,t,i,B$ 与 $h,\delta$，不含 $Q_j$；$Q_j$ 只是逐行证明 ORD 的工具）。$B$ 遍历 $[h]^{<\omega}$、$i<h$、位置 $<\delta<h$；用 $h$ 的序数配对编码 $(B,i,\text{pos})$ 为 $j<h$，定义 $g(t,j)$ 为该位置输出。**不要求不同行用同一张 $Q_j$**；$g$ 不依赖 $Q_j$；无选择。原文 L23 “可对不同的行使用不同的图，统一表的定义只用输出集的序数枚举”正确。
- 读 $x\sqsubseteq t$：$C^+(t)$ 注入 $h$（`SeedClosure §1` 的 $C^+(t)\hookrightarrow h$，用 $t,h,\delta$ 定义单射）；用 $x$ 在 $C^+(t)$ 中的低序号，与 $A\in\mathcal A_x\subseteq\mathcal A_t$ 一起编码；$x\sqsubseteq t\Rightarrow\mathcal A_x\subseteq\mathcal A_t$（由 $x$ 被 $t$ 的基础图固定；$x$ 的低标记并入 $B$）。故扩大表仍满足 (IC1)。正确。

**（B）(IC2) 的反证：绿。**
- 若 $\Phi(t)=G(t,A,v)$ 且 $A\in\mathcal A_t$，由 (IC1) 的等式 $\operatorname{ran}g(t,\cdot)=L_G(t)$，存在 $i<h$ 使 $g(t,i)=\Phi(t)$。设 $\Phi(t)=y$。`HitGaps` (H3) 给 $\Phi(y)\sqsubseteq\{b,y\}$（这里 $g(t,i)=y$ 是 (H3) 的条件 $g(x,i)=y$ 取 $x=t$）。
- 由 $b\sqsubseteq t$：$b\in C^+(t)$ 意味着存在有限低标记 $B_0$ 使所有 $p\in\mathcal P_{B_0}(\{t\})$ 固定 $b$。又 $\Phi(y)\sqsubseteq\{b,y\}$：存在 $B_1$ 使所有 $p\in\mathcal P_{B_1}(\{b,y\})$ 固定 $\Phi(y)$。取 $B=B_0\cup B_1$；对任意 $p\in\mathcal P_B(\{t,y\})$，$p$ 固定 $t$ 与 $B_0$，故固定 $b$（$b\sqsubseteq t$）；又固定 $b,y,B_1$，故固定 $\Phi(y)$。又 $\mathcal P_B(\{t,y\})\subseteq\mathcal P_B(\{t\})$? 固定 $t,y,B$ 的图当然固定 $t,B$，故 $p\in\mathcal P_{B_0}(\{t\})$ 若 $B_0\subseteq B$；且 $p$ 也固定 $y$（输入包含）。因此 $\Phi(y)\in C_B(\{t,y\})$，而 $y=\Phi(t)\in\{t,y\}\subseteq C_B(\{t,y\})$。故
  $$
  \Phi[\{t,y\}]\subseteq C_B(\{t,y\}).
  $$
  这与 `RightMap §2` 的直接推论“不可能有 $\Phi[A]\subseteq C_B(A)$”（定理 O 的有限集合形式）矛盾，$A=\{t,y\}$ 是 $I$ 的有限子集、$B$ 有限低标记。正确。
- 没有假定 $t\sqsubseteq\Phi(t)$：$A=\{t,\Phi(t)\}$ 同时含两者，$C_B(A)$ 的定义固定 $A$ 中各项；“$t$ 被 $A$ 固定”是自反的（$A$ 含 $t$），不需要 $t\sqsubseteq\Phi(t)$。原文 L40 的声明正确。
- 对任意事先固定的 $a\in P$：取 $P$ 中同时支配 $a,b$ 的 $b'$（`RankCones §2` 的乘积上界；$P$ 对有限共同上界封闭，且可选严格大于两底）。$b\sqsubseteq b'$（共同上界的定义），故 $b'\sqsubseteq t\Rightarrow b\sqsubseteq t$；(IC2) 对 $b'$ 仍成立。无 AC（乘积引理单个构造）。
- 读 $x\sqsubseteq t$ 的扩大表：§1 最后一段把 $x$ 的低序号纳入输入；对 $A\in\mathcal A_x$，$A\in\mathcal A_t$，故 $L_G(t)$ 的 $x$-读取部分仍由同一表覆盖；反证同上。正确。

**（C）(IC3) 与第 17 轮定义对齐：绿（无量词滑坡）。**
- `CofinalPrediction.md §1` 的小族定义（L28–33）是：
  $$
  B\text{ 小}\iff
  \exists G\ \forall b\in B\ \forall x\in D\ \exists t\in D\
  (x\le_*t\ \land\ f_b(t)\in L_G(t)),
  $$
  其中 $D=\{t\in P:a\le_*t\}$、$f_b=\Phi_b\restriction D$、$L_G(t)$ 正是 §1 的 $L_G(t)$（$G(t,A,v),A\in\mathcal A_t,v\in V_h$）。其否定是
  $$
  \forall G\ \exists b\in B\ \exists x\in D\
  \forall t\in D\ (x\le_*t\Rightarrow f_b(t)\notin L_G(t)).
  \tag{IC3'}
  $$
- 对任意 OD 规则 $G$ 与任意一条记录 $r\in\mathcal X'$，取 (IC2) 的 $b_g$（$b_g\in P$），再用乘积引理取 $x\in P$ 同时支配 $a,b_g$；$x\in D$。若 $t\in D$ 且 $x\le_*t$，则 $b_g\le_*t$，故由 (IC2) $\Phi_r(t)=f_r(t)\notin L_G(t)$。这正是 (IC3') 中取 $b=r,x$。对每个 $G$ 都存在这样的 $r,x$（$r$ 可在 $G$ 之后任取；定义允许），故 $B=\mathcal X'$ 非小（若 $\mathcal X'$ 非空；空族只有空集是小）。任何非空子族含某条记录，同样不小。故 $\mathcal J\restriction\mathcal X'=\{\varnothing\}$。
- **量词次序核对**：(IC2) 的 $b_g$ 依赖 $G$（和记录），这是 (IC3') 中 $\forall G\exists b$ 所允许的；没有把它先于 $G$ 固定。若把锥底先于规则固定，原文 L47 明确结论不成立（事后常值规则可猜中锥底上的值）。因此不存在 $\forall G\exists x$ 被换成 $\exists x\forall G$ 的滑坡。$\mathcal X'$ 可为非 OD 子族，证法只用单个记录存在，不用选择（若 $\mathcal X'$ 非空，从集合中取一个元素是逻辑实例化；不需要选择函数）。
- “若仍要求首秩恰为旧的 $a$，需另行保证高源格非空。若重新在加强高度下选择首秩，非空性来自原来的两图构造。式 (2) 不把不含任何高源记录的旧格当成有见证。”L57 的边界说明正确：没有把旧高度全部记录（可能无高源见证）声称同样退化。
- 与 `CofinalPrediction` 的 $a$：该文 §1 的 $a$ 是 `ConeEscape §§8–9` 的固定真实底；本节对任意 $a\in P$ 证明（含该特殊 $a$），故 $J$ 在两种读法下都对齐。无问题。

**（D）(IC4) 的首码法与“小序型即覆盖”：绿。**
- 设 $T,B$ 已固定（OD）。对“存在由 $A$ 与有限序数参数定义的 $V_h$ 部分满射到 $S(t,A)$”的 $(t,A)$，用反射/`Branching §1` 取首个有效定义代码（按序数最小；代码包括高度、公式、有限序数参数）。令 $G(t,A,v)$ 按该代码输出对应值；若不存在则无定义（或填一个固定值，使 $G$ 部分）。$G$ 是 OD 部分函数（$t,A$ 是输入，代码由 $t,A$ 的序数参数/集合满足关系定义）；没有为每个 $(t,A)$ 选一个见证，因为用的是**首个**代码（序数最小）。定义 $G$ 需要 $S(t,A)$ 的定义：$S(t,A)=\{\Phi_r(t):r\in\mathcal B,T(t,A,r)\}$，$\mathcal B$ 为 OD 记录族，$T$ 为 OD；故 $S$ 由 $t,A$ 与固定序数参数定义，其部分满射的可定义性是一阶可表达的（量词遍历 $V_h$、序数参数；反射到足够高的 $V_\Theta$）。`Branching §1` 的首码法适用于此；无选择。
- 对 (IC2) 取 $b=b_G$（依赖 $G$，即依赖作为输入的 $T,B$；不依赖个别的 $r$）。对任何 $r\in\mathcal B$、任何 $t,A$ 满足 $b\sqsubseteq t$、$A\in\mathcal A_t$、$T(t,A,r)$：若该格可覆盖，则 $\Phi_r(t)\in S(t,A)\subseteq L_G(t)$（$G$ 按该格的首码枚举 $S(t,A)$；$L_G(t)$ 包含 $G(t,A,v)$ 对 $v$ 的全部值），与 (IC2)（对 $\Phi_r$ 的见证）矛盾。故该格不可覆盖。这证明了“更精确的不可覆盖性”。
- 若某格 $\operatorname{otp}S(t,A)<(h^+)^{\mathrm{HOD}}$：$S(t,A)$ 是序数集，$S$ 由 $t,A$（及固定参数）有序数定义，故其递增枚举 $\operatorname{en}_S$ 由 $t,A$ 与序数参数定义；在 HOD 中因 $\operatorname{otp}<(h^+)^M$ 且 $h$ 为 HOD 基数，存在满射 $h\twoheadrightarrow\operatorname{otp}$（HOD AC；$\operatorname{otp}$ 的 HOD 基数 $\le h$）。复合得由 $A,t$ 与有限序数参数定义的 $V_h$ 部分满射到 $S(t,A)$（$h\subseteq V_h$ 作为序数集；把 $h$ 的元素送入 $V_h$ 的包含映射是集合映射）。这与“不可覆盖”矛盾。故 $\operatorname{otp}S(t,A)\ge(h^+)^{\mathrm{HOD}}$。注意这里只说 $\operatorname{otp}$ 下界；若 $S(t,A)$ 不是 HOD 元素（$A$ 可能非 HOD），HOD 里不能直接说 $|S|$，但“存在 HOD 满射 $h\to\operatorname{otp}$ + 由 $A,t$ 定义的递增枚举”已足以产生所需的低参数满射；论证成立。原文 L75 正确。
- “对每一个 $r\in\mathcal B$，有一个 $b$”：上述 $G$ 其实只用 $T,\mathcal B$ 定，故同一个 $b=b_G$ 对所有 $r$ 都可用；原文只声称逐个 $r$ 有，是弱陈述，当然成立（**可加强**，非缺陷）。$b\in P$ 由加强高度和稳定种子保证（`HitGaps §2` 的 $b\in P$；注意这里的 $G$ 是 $T,B$ 造的 OD 规则，仍有表 $g$ 与 $b_g$）。
- “固定任何一条高源记录，对足够高的每个 $t$，保留该记录中所有被 $t$ 支配的有限超滤子样本……”：$A$ 编码前缀与右超滤子，要求其秩与查询输入在 $C^+(t)$；由秩保护与有限标记合并得 $A\in\mathcal A_t$；同一公式的 $T$ 使锥底 $b$ 不随样本变；给定样本后可与锥底取共同上界。所得答案是“其他同样本见证在 $t$ 处的值”，不是 $t$ 处下一实际父秩。诚实的限制。无选择。
- “仍缺的方向”：共尾命中不能区分不同非空子族、单条路径是否间歇无穷命中、统一单次命中；一个失败锥不一定与可数路径相交。诚实且正确。

### 6.4 依赖清单（含选择）

| 步骤 | 依赖 | 是否用选择 |
|---|---|---|
| (IC1) | 反射、$h$ 封闭、`SeedClosure §1`（$C^+\hookrightarrow h$）、$V_R$ 初等图、充分晚 $Q_j$ | 否（$Q_j$ 可逐行不同，不选列；序数最小码） |
| (IC2) | `HitGaps §2` (H3)、定理 O 的有限集合形式、`RankCones §2` 乘积引理 | 否（$b_g$ 单点；共同上界单次存在） |
| (IC3) | (IC2)、`CofinalPrediction §1` 小族定义、$D$ 共同上界 | 否（记录单次取；无选函数） |
| (IC4) | `Branching §1` 首码、$T,B$ OD、HOD 的 $h$ 满射、$S$ 的 OD 定义 | 否（首码=序数最小；HOD 内 AC） |

### 6.5 精确缺口/补丁（无黄灯；三条建议）

- **I-N1（加强，可选）**：(IC4) 的证明只用 $T,B$ 构造 $G$，故 $b=b_G$ **不依赖 $r$**。可把 L66 的“对每一个 $r\in\mathcal B$，有一个 $b$”加强为“存在单个 $b$（只依赖 $T,\mathcal B$），对所有 $r$ 同时成立”。这是加强不是修补，不改变结论。
- **I-N2（说明）**：L75 的“若某格序型小于 HOD 后继基数，则可先在 HOD 用 $h$ 枚举其序型”，请写明“$S(t,A)$ 虽未必是 HOD 元素（$A$ 可能非 HOD），但其递增枚举由 $A,t$ 与序数参数定义；HOD 的满射只作用于序型，不作用于 $S$ 的元素集”。原文推理正确但易被误读为 $S\in HOD$。
- I-N3（低）：L9 的“图为 $V_R$ 上临界点小于 $\delta$ 的初等自图”与 `ConeEscape §8` 的 $\mathcal P_B$ 记号的 $A\in V_R$ 边界一致；无问题。

**反例搜索记录**：试在 (IC1) 中把 $A$ 的良序性带入分层（失败：分层只对 $v\in V_h$ 的秩，$A$ 只作参数；不需要 $A$ 可良序）；试把 (IC2) 的锥底先于 $G$ 固定（失败：原文明确不这样用；事后常值规则反例在 L47 被指出）；试把 (IC4) 的“更精确不可覆盖”直接偷换为“$S\notin HOD$”（原文只谈可定义满射，较弱的正确形式；未越界）。未找到反例。

---

## 7. `OrbitLag.md`

### 7.1 精确命题与量词

固定 `HitGaps §1` 的同一对图与 $\Phi:I\to P$。对非空有限 $A,B\subset I$，$A\le_*B$ 表示 $A$ 各项属于 $C^+(B)$；$T_n(A)=\bigcup_{i=0}^n\Phi^i[A]$；原递归取 $A=\{u_0\}$，由定理 Q $T_n(A)$ 与 $u_n$ 互相控制（每组低标记下）。

1. **§2（L19–31）**：对整数 $k$，
   $$
   A\trianglelefteq_k B\iff
   \exists\text{ 有限 }F\subset I\ \exists N<\omega\ 
   \forall n\ge N\quad T_{n+k}(A)\le_*T_n(B)\cup F,
   \tag{O1}
   $$
   约定 $N$ 使 $n+k\ge0$；$F,N$ 可依赖 $k$，不得依赖 $n$。$D(A,B)=\{k\in\mathbb Z:A\trianglelefteq_kB\}$。则
   - $D(A,B)$ 向下封闭，可能为空、有最大元或 $\mathbb Z$；
   - $D(A,B)+D(B,C)\subseteq D(A,C)$；
   - $D(A,A)=\{k:k\le0\}$。由此任意有限闭环（$A_0,\ldots,A_m=A_0$）上各边可用步数之和 $\le0$；若 $D(A,B)=\mathbb Z$，则 $D(B,A)=\varnothing$。
   - 校准：$B=\Phi^j[A]$（$j\ge0$）时 $j\in D(A,B)$、$-j\in D(B,A)$，且 $D(A,B)$ 的最大元恰为 $j$。
2. **§3**：若 $T_{m+1}(A)\le_*T_m(A)\cup B$（即 (O1) 的局部条件，记 (2)），则
   $$
   \forall j\ge0\quad T_{m+1+j}(A)\le_*T_m(A)\cup T_j(B)
   \tag{O2}
   $$
   且 $m+1\in D(A,B)$（取 $F=T_m(A)$）。对原递归，若 $w_m\le_*\{u_m\}\cup B$，则 (2) 成立（因 $u_{m+1}\equiv\{u_m,w_m\}$）。对任意 OD 规则 $G$，设 $b$ 为提升引理给出的附加秩（$B=\{b\}$），则原时刻 $n$ 命中某个 $w_i$（$i\ge n$）蕴含在 $m=n+1$ 满足 (2)，故
   $$
   n\text{ 命中}\ \Longrightarrow\ n+2\in D(\{u_0\},\{b\}).
   \tag{O3}
   $$
   若存在 $r\ge0$ 与有限 $F$ 使充分大 $m$ 上 $T_m(b)\le_*T_{m+r}(u_0)\cup F$，则 $-r\in D(\{b\},\{u_0\})$，每次命中必须 $n+2\le r$；特别 $b\le_*u_r$ 时此结论成立（$F=\varnothing$）。
3. **§4**：若固定 $G$ 在同一真实历史上命中无穷多次，则
   $$
   D(\{u_0\},\{b\})=\mathbb Z,\qquad
   D(\{b\},\{u_0\})=\varnothing.
   \tag{O4}
   $$
   特别地 $\forall i,m<\omega\ \Phi^i(b)\not\le_*u_m$。若有一次命中，$W(\langle\Phi^j(b)\rangle)\ge\Lambda$（$\Lambda$ 为原历史共同宽度；只能得非严格关系）。
4. **§5**：对这条真实记录，以下等价：
   - 存在允许读取超滤子前缀和低输入的 OD 规则，命中无穷多个未来右秩测试；
   - 存在 $b\in P$，使
     $$
     T_{m+1}(u_0)\le_*T_m(u_0)\cup\{b\}
     \tag{O5}
     $$
     在无穷多个 $m$ 成立。
   反向用定理 Q 与投影等价得 $w_m\in C^+(\{u_m,b\})$，并在这些位置用 $b$ 作固定参数（$C^+$ 可由 $u_m,b$ 与一个低序号统一枚举）构造 OD 规则。仅知 (O4) 不足以推无穷命中（L80）。
5. **§6**：取 §5 前向中的实际代码 $c$，令
   $$
   b'=\rho_h(U^e_{\pi(k,d(c))}).
   \tag{O6}
   $$
   则 $b'$ 是同一对图按高起点公式以 $c$ 作新标记的实际首秩，且 $b\le_*b'$（右投影为 $W$）；$b'\in S$（$S$ 为全部 $H<c<T$ 的首种子 $\pi(k,d(c))$ 所得首秩集合）。固定最初稳定种子区间超过 $k,d(T)$ 与原首种子，并取 $e$ 使 $L$ 超过该区间。于是 §5 的 $b$ 可限制为真实首秩。
   **二分**：以下至少一项成立：
   1. 存在 $a\in S$，使从该首秩产生的原递归对每条 OD 规则都只发生有限多次未来命中；
   2. 存在 $S$ 中的无穷列 $a_0,a_1,\ldots$，使对每个 $i<j$，
      $$
      D(a_i,a_j)=\mathbb Z,\qquad D(a_j,a_i)=\varnothing,
      \tag{O7}
      $$
      且每个相邻对满足 §5 的无穷多次局部条件。
   若第一项失败，从 $S$ 的最小首秩开始，每次取使 §5 局部条件成立的最小 $b'\in S$；该检验只由 $\Phi$ 与两个首秩决定，在集合 $S$ 上普通递归；对每个选中首秩取产生它的最小合格标记恢复实际递归；不需依赖选择。原文未声称两分支互斥；L105 称“有限循环已经由 §2 排除；无穷严格增长不能由排除循环直接推出不可能”。

### 7.2 判定

**绿灯（红0，黄0；另附 3 条说明 O-N1..O-N3）。** 一次命中给可相加正步数差（$n+2$）、无穷多命中给任意步数差（$D=\mathbb Z$）、正步数差不成有限环、§5 等价、§6 递归无选择全部成立。**任务书所述“无限严格增长”需校准：原文只给 $S$ 中两两不同的无穷列（$i<j$ 时 $D(a_i,a_j)=\mathbb Z$ 与 $D(a_j,a_i)=\varnothing$），没有宣称按序数严格递增；该更强结论未证也不为二分所需。** 递归取最小元在序数集合 $S$ 上，确无选择。

### 7.3 逐项核对（最易错环节）

已核对的 2–3 个最易错环节：(i) $D(A,A)$ 无正元 ⇒ 任意有限闭环各边步数之和 $\le0$；(ii) (O2) 的归纳与 (O3) 的 $+2$ 的来源（未来命中→当前命中、$w_{n+1}$→$u_{n+2}$）；(iii) §6 的 $B_{a_i}$ 非空、$a_{i+1}=\min B_{a_i}$ 两两不同（用 $D(a_i,a_i)$ 无正元与已有的 $D(a_i,a_j)=\varnothing$），以及递归只用序数最小、无选择。理由均在下方给出。

**（A）$D$ 的三条性质：绿。**
- 向下封闭：若 $k\in D(A,B)$，见证 $N,F$；$k'\le k$。对 $n\ge N$（且 $n+k'\ge0$），$T_{n+k'}(A)\le_*T_{n+k}(A)$（因为 $T_m(A)$ 随 $m$ 单调，$n+k'\le n+k$），故 $T_{n+k'}(A)\le_*T_n(B)\cup F$。所以 $k'\in D(A,B)$。向下封闭的整数集非空时有最大元（有上界）或无上界（则 $=\mathbb Z$）；空集另计。正确。
- 加法：$k\in D(A,B)$ 用 $(N_1,F_1)$；$l\in D(B,C)$ 用 $(N_2,F_2)$。对 $n\ge\max(N_2,N_1)$（且 $n+l\ge N_1$，通过增大 $N$），
  $$
  T_{n+k+l}(A)\le_*T_{n+l}(B)\cup F_1
  \le_*T_n(C)\cup F_2\cup F_1
  $$
  （先用 $k$ 在 $n+l$ 的实例，再用 $l$）。故 $k+l\in D(A,C)$。正确。
- $D(A,A)$：$k\le0$ 时 $T_{n+k}(A)\le_*T_n(A)$（单调），取 $F=\varnothing,N$ 足够大，故 $k\in D(A,A)$。若某正 $k\in D(A,A)$，由向下封闭 $1\in D(A,A)$；于是存在 $N,F$ 使 $\forall n\ge N\ T_{n+1}(A)\le_*T_n(A)\cup F$。归纳：$T_{N+m}(A)\le_*T_N(A)\cup F$ 对每个 $m$（$T_{N+m}\le_*T_{N+m-1}\cup F\le_*\cdots$；并集相容、传递）。固定有限集 $T_N(A)\cup F$ 控制整条尾段，违反 §1“有限集无法控制整条轨道”（L15）。故无正 $k$，$D(A,A)=\{k\le0\}$。正确。
- 有限闭环：$k_i\in D(A_i,A_{i+1})$（$A_m=A_0$）推出 $\sum k_i\in D(A_0,A_0)$，故 $\sum k_i\le0$。若 $D(A,B)=\mathbb Z$，取任意 $l\in D(B,A)$；因 $D(A,B)$ 含任意大 $k$，取 $k$ 使 $k+l>0$，则 $k+l\in D(A,A)$ 正，矛盾；故 $D(B,A)=\varnothing$。正确，且只用加法与 $D(A,A)$。
- 校准：$B=\Phi^j[A]$，$j\ge1$：$T_{n+j}(A)=T_n(B)\cup T_{j-1}(A)$（$n\ge0$；$j=0$ 时 $T_n(A)=T_n(B)$，$j=0$）。故 $j\in D(A,B)$（$F=T_{j-1}(A)$）；又 $T_n(A)=T_{n-j}(B)\cup T_{j-1}(A)$ 对 $n\ge j$，故 $-j\in D(B,A)$（$F=T_{j-1}(A)$）。$D(A,B)$ 不含 $j+1$：若 $j+1\in D(A,B)$，则 $j+1+(-j)=1\in D(B,B)$（用加法 $D(B,A)+D(A,B)\subseteq D(B,B)$），与 $D(B,B)=\{k\le0\}$ 矛盾；向下封闭给最大元 $j$。正确。注意这里 $T_n(B)$ 与 $B=\Phi^j[A]$ 的下标约定：$T_n(B)=\bigcup_{i=0}^n\Phi^i[B]$；上式的 $T_n(B)$ 在 $n$ 下成立。无 ±1 差错。

**（B）§3 (O2)/(O3)：绿。**
- (O2) 归纳：$j=0$ 是 (2) $T_{m+1}(A)\le_*T_m(A)\cup B=T_m(A)\cup T_0(B)$（$T_0(B)=B$）。若 $T_{m+1+j}(A)\le_*T_m(A)\cup T_j(B)$，则
  $$
  T_{m+2+j}(A)=T_{m+1+j}(A)\cup\Phi^{m+2+j}[A]
  \subseteq T_{m+1+j}(A)\cup\Phi[T_{m+1+j}(A)]
  $$
  （$m+1+j\in$ 下标，故下一迭代项在 $\Phi[T_{m+1+j}]$ 中）。由 (2) 单调/定理 P 的 $\Phi$ 保 $\le_*$：
  $$
  \Phi[T_{m+1+j}(A)]\le_*\Phi[T_m(A)\cup T_j(B)]
  \subseteq T_{m+1}(A)\cup T_{j+1}(B)
  $$
  （$\Phi[T_m(A)]\subseteq T_{m+1}(A)$；$\Phi[T_j(B)]\subseteq T_{j+1}(B)$）。再用 (2) 将 $T_{m+1}(A)$ 归入 $T_m(A)\cup B\subseteq T_m(A)\cup T_{j+1}(B)$，得 $T_{m+2+j}(A)\le_*T_m(A)\cup T_{j+1}(B)$。故 (O2) 对所有 $j$。正确；这里 $T_{m+1+j}$ 的下标增量核对无误。
- (O2)⇒$m+1\in D(A,B)$：对每个 $j\ge0$，令 $n=j$：$T_{n+(m+1)}(A)=T_{m+1+j}(A)\le_*T_m(A)\cup T_j(B)$。取 $N=0$、$F=T_m(A)$（有限：$A$ 有限、$T_m(A)$ 有限；$m$ 固定）；即得 $T_{n+m+1}(A)\le_*T_n(B)\cup F$，$m+1\in D(A,B)$。正确。
- 原递归的 (2)：$w_m\le_*\{u_m\}\cup B$ 且 $u_{m+1}\equiv\{u_m,w_m\}$；$u_{m+1}\le_*\{u_m,w_m\}\le_*\{u_m\}\cup B\le_*T_m(A)\cup B$（$u_m\le_*T_m(A)$ 由 Q 的互相控制），又 $T_{m+1}(A)\le_*u_{m+1}$（Q）故 $T_{m+1}(A)\le_*T_m(A)\cup B$。原文 L46 的“因为 $u_{m+1}$ 与 $\{u_m,w_m\}$ 等价”即此。正确。
- (O3)：原时刻 $n$ 命中 $w_i$（$i\ge n$）：由 `HitGaps` (H1)，存在 $i'<h$ 使 $g(u_n,i')=w_n$。由 (H3) 得 $\Phi(w_n)\sqsubseteq\{b,\Phi(u_n)\}=\{b,w_n\}$，即 $w_{n+1}\le_*\{b,w_n\}$。由于 $w_n\le_*u_{n+1}$（$u_{n+1}\equiv\{u_n,w_n\}$），故 $w_{n+1}\le_*\{b,u_{n+1}\}$；$u_{n+2}\equiv\{u_{n+1},w_{n+1}\}$，故
  $$
  T_{n+2}(A)\le_*u_{n+2}\le_*\{u_{n+1},b\}\le_*T_{n+1}(A)\cup\{b\}.
  $$
  这就是 (2) 在 $m=n+1$ 的实例（$A=\{u_0\},B=\{b\}$）。由 §3 得 $m+1=n+2\in D(A,B)$。$+2$ 的两个来源：先由“未来 $w_i$”命中化为当前 $w_n$（`HitGaps` (H1)，把 $w_i$ 的 $C$ 枚举到 $w_n$），再由 $w_{n+1}\le_*\{b,w_n\}$ 与 $u_{n+2}$ 合成（$w_n$ 到 $u_{n+1}$ 的等价、$u_{n+2}$ 到 $\{u_{n+1},w_{n+1}\}$）。原文 L50 的“两步”正确，无少计/多计一步。
- 上界推论：若 $T_m(b)\le_*T_{m+r}(u_0)\cup F$ 最终，按定义 $-r\in D(\{b\},\{u_0\})$（取 $n=m+r$：$T_n(b)=T_{m+r}(b)\le_*T_n(u_0)\cup F$ 的形式；注意 $m$ 任取，重写 $n$ 即可）。若命中 $n$，则 $n+2\in D(u_0,b)$；加法给 $(n+2)+(-r)\in D(u_0,u_0)$，故 $n+2-r\le0$，$n+2\le r$。若 $b\le_*u_r$：$u_r\le_*T_r(u_0)$（Q），$b\le_*T_r(u_0)$；对 $\Phi^i$ 得 $\Phi^i(b)\le_*\Phi^i[T_r(u_0)]\subseteq T_{r+i}(u_0)$，并 $T_m(b)\le_*T_{m+r}(u_0)$（$F=\varnothing$）。故 $-r\in D(b,u_0)$（用 $n=m+r$ 的 $T_n(b)$? 这里 $T_m(b)\le_*T_{m+r}(u_0)$ 即 $T_{n-r}(b)\le_*T_n(u_0)$，$-r\in D(b,u_0)$）。正确。

**（C）§4 无穷命中与宽度：绿。**
- 无穷多命中时刻 $n_0<n_1<\cdots$：每个给 $n_i+2\in D(u_0,b)$；$D(u_0,b)$ 向下封闭且含无界正数，故 $=\mathbb Z$；由 §2 得 $D(b,u_0)=\varnothing$。正确。
- $\forall i,m\ \Phi^i(b)\not\le_*u_m$：若 $\Phi^i(b)\le_*u_m$，则对每个 $j\ge0$，$\Phi^{i+j}(b)\le_*\Phi^j(u_m)\le_*T_{m+j}(u_0)$（$u_m\le_*T_m(u_0)$，Q）。对 $N\ge i$，$T_N(b)$ 是有限个 $\Phi^j(b)$ 的并：$j<i$ 的部分并入 $F=T_{i}(b)$（有限），$j\ge i$ 的部分用上式，故 $T_N(b)\le_*T_{N+m-i}(u_0)\cup F$（对 $N\ge i$）。这给 $-(m-i)\in D(b,u_0)$（或重写 $n=N+m-i$ 时 $T_n(b)\le_*T_{n+m-i?}$ 形式——注意符号：$T_N(b)\le_*T_{N+m-i}(u_0)$ 正是 $T_{n-(m-i)}(b)\le_*T_n(u_0)$ 取 $n=N+m-i$，故 $-(m-i)\in D(b,u_0)$）。与 $D(b,u_0)=\varnothing$ 矛盾（无论 $m-i$ 正负）。故无这样的 $i,m$。原文“有限个先前的 $b$ 轨道值并入 $F$，此后的值用 $\Phi$ 递推，即可得到一个反向步数”正确。
- 宽度：一次命中 $n$ 给 $n+2\in D(u_0,b)$，见证某有限 $F$（按 §3 取 $F=T_{n+1}(u_0)$）与 $N$，使 $\forall m\ge N$ $T_{m+n+2}(u_0)\le_*T_m(b)\cup F$。若 $Y\in M$ 覆盖整条 $b$ 轨道（$T_m(b)\subseteq Y$? $T_m(b)=\bigcup_{j\le m}\Phi^j(b)$ 的每项在 $Y$ 中，故 $T_m(b)\subseteq Y$），则 $C^+(Y\cup F)$ 覆盖 $T_{m+n+2}(u_0)$ 对所有 $m\ge N$（双 $\le_*$ 的“在 $C^+$ 中”），再加有限前缀 $T_{N+n+1}(u_0)$（固定有限）即覆盖整条 $u$ 轨道。$C^+(Y\cup F)$ 的 HOD 大小 $\le\max(|Y|^M,h)$（$Y\in M$；$F$ 有限；$C^+$ 大小估计见 H-Y3；$\delta<h$）；故 $\Lambda=W(u)\le\max(|Y|^M,h)$。$Y$ 覆盖 $b$ 轨道时 $|Y|^M\ge W(b)>h$（$b\in P$，高源逃逸给 $W(b)>h$），故 $\Lambda\le|Y|^M$。取 $Y$ 最小得 $\Lambda\le W(b)$，即 $W(b)\ge\Lambda$。原文 L71 的“只能推出非严格宽度关系”正确（没有声称 $W(b)>\Lambda$；事实上 $W(b)$ 可等于或大于 $\Lambda$）。这里只需 $Y$ 为 $b$ 轨道的覆盖集，$|Y|^M$ 为 $\ge W(b)$；没有把 $\Lambda$ 直接改成严格增长。无 AC。
- 若 $b\le_*u_r$ 的情形见 §3 推论的 $F=\varnothing$；正确。
- “两条轨道都由高源见证产生，宽度严格超过 $h$”：$b\in P$，$b$ 的轨道在高源见证的 $\Phi$ 下，通常 `HighTableEscape §3`（对任意起点 $x\in I$ 的 $\Phi^n(x)$）给 $W(b)>h$；原文这一句正确。$u$ 轨道 $W(u)=\Lambda>h$。

**（D）§5 等价：绿。**
- 前向：若有允许读取超滤子前缀/低输入的 OD 规则 $G$ 命中无穷多个“未来右秩测试”，即存在无穷多个 $n$ 使 $G$ 在时刻 $n$ 输出某个 $w_m$（$m\ge n$）。对每个这样的 $n$，`HitGaps` (H1) 给 $g(u_n,i)=w_n$，再 `HitGaps` (H3) 与 §3 的推演（(O3) 前）给 $T_{n+2}(u_0)\le_*T_{n+1}(u_0)\cup\{b\}$，即 (O5) 在 $m=n+1$ 成立。无穷多个 $n$ 给无穷多个 $m$。故第二项。注意这里 $b$ 是规则 $G$ 的表 $g$ 的附加秩，固定；$b\in P$ 由稳定（加强高度）。正确。
- 反向：若 (O5) 对无穷多个 $m$ 成立，设 $b\in P$。由 $T_{m+1}(u_0)\le_*T_m(u_0)\cup\{b\}$ 得 $r_{m+1}=\Phi^{m+1}(u_0)\le_*T_m(u_0)\cup\{b\}$。因 $T_m(u_0)\equiv u_m$（Q），有 $r_{m+1}\in C^+(\{u_m,b\})$；又 $r_i\in T_m\le_*u_m$（$i\le m$，Q），故 $\{r_1,\ldots,r_{m+1}\}\le_*\{u_m,b\}$；定理 Q 的 $w_m\equiv\{r_1,\ldots,r_{m+1}\}$ 给 $w_m\in C^+(\{u_m,b\})$。所以 $w_m$ 属于由 $u_m,b$ 与一个低序号统一枚举的 $C^+$ 集合（$C^+$ 的枚举见 `SeedClosure §1` / HitGaps H-Y3 的有限集版本；$C^+(\{u_m,b\})$ 的 HOD 大小 $\le h$，有规范 $h$-枚举，$u_m,b$ 与低序数参数定义）。定义规则：在时刻 $m$，读取 $u_m$（由超滤子前缀可读）与低输入 $j<h$，若 $j$ 在规范枚举中则输出对应 $C^+$ 元素（或输出整个候选；允许“一组”输出时直接列出）。该规则 OD，固定参数 $b$（$b$ 为序数，可作固定序数参数），在所有这些 $m$ 命中当前 $w_m$。它读取超滤子前缀与低输入，符合第一项。无选择：枚举由 $u_m,b,h,\delta$ 的定义给出，$b$ 是固定序数参数。正确。
- “仅知 (5) 未证明足以推出无穷命中”：$D(u_0,b)=\mathbb Z$ 与 $D(b,u_0)=\varnothing$ 是无穷命中的必要条件（§4），没有说它给 (O5) 的无穷多个局部条件；原文限制正确。

**（E）§6 的 $b'$、$S$ 与递归：绿（含“严格增长”校准）。**
- $b'=\rho_h(U^e_{\pi(k,d(c))})$：$c=c_g$（规则表代码）满足 $H<c<T$（§1 填充），$k=d(h)<L$，$d(c)<d(T)<L$；$L$ 为初始序数（$e(h)$），$\pi(k,d(c))<L$；$U^e_{\pi(k,d(c))}$ 是 $h$ 上超滤子（求值），$b'=\rho_h(E_0)$（以 $c$ 作标记的高起点首秩）；$b'$ 属于 `AdaptiveCover §4` 的高起点递归首秩（实际首秩）。
- $b\le_*b'$：$E_0=U^e_{\pi(k,d(c))}$ 的右投影（把 $\pi$ 的右坐标函数 $r$ 施于 $E_0$）是 $U^e_{d(c)}=W$；$b=\rho_h(W)$。由右投影的秩保护：固定 $b'=\rho_h(E_0)$ 的基础图固定 $E_0$，从而固定 $r_*E_0=W$，从而固定 $b$。故 $b\in C^+(b')$（在每组低标记下；$b'$ 是单点），即 $b\le_*b'$。原文 L90 的“右投影正是 $W$”即此；无额外假设。
- 稳定种子：最初稳定 $\sigma$ 为大于 $k,d(T)$ 与原首种子的初始序数；$\sigma$ 对有限配对封闭（初始无限基数），故包括 $b_0=\pi(k,d(c))$ 及全部 $H<c<T$ 的新首种子；取 $e$ 时使 $L>\sigma$（或 $\sigma\le L$，$L$ 为初始序数），使 $U^e_\xi$（$\xi<\sigma$）全定义并稳定。这样所有 $b'\in S$ 在 $\mathcal W^\infty$ 中（$P$）。原文 L90 “须在最初稳定种子时选一个超过 $k,d(T)$ 及原首种子的无限初始序数……取 $e$ 时令 $L$ 超过这整个区间即可”正确；这是对 `ConeEscape §2` P6 的显式修复，无选择（$\sigma$ 单个初始序数；$L$ 由 $e$ 选择一次）。
- $S$ 是集合：$c$ 遍历 $(H,T)$ 的序数集合（$[H,T)$ 是集合），每个 $c$ 给一个 $b'$ 序数；$S$ 为这些序数的集合（重复可合并），由替代是集合。`S` 的最小元存在（序数集）。$\Phi$ 在整个 $S$ 相同（同一对图 $d,e$）。
- 二分递归：若第一项失败，则对每个 $a\in S$，存在 OD 规则 $G_a$ 在“从 $a$ 开始的递归”上命中无穷多次。严格说，“从 $a$ 开始的递归”可先用每个 $a$ 的最小标记 $c_a$（$H<c<T$，$\rho_h(U^e_{\pi(k,d(c_a))})=a$）恢复一份实际递归；$c_a$ 由 $a$ 与固定 $d,e$ 最小序数定义，$a\mapsto c_a$ 是集合上的函数（无需 AC）。对 $G_a$：§5 前向给 $b_a\in P$ 与无穷多个 $m$ 的局部条件 (O5)；§6 的 $b'$ 构造给 $b'_a\in S$ 且 $b_a\le_*b'_a$，故局部条件对 $b'_a$ 仍成立（$b_a\in C^+(b'_a)$，$T_{m+1}\le_*T_m\cup\{b_a\}\le_*T_m\cup\{b'_a\}$）。因此集合
  $$
  B_a=\{b'\in S: (O5)\text{ 对 }b'\text{ 与从 }a\text{ 开始的 }\Phi\text{-迭代 }T_m(a)\text{ 成立无穷多次}\}
  $$
  非空；$B_a$ 由 $\Phi,a,b'$ 定义（$T_m(a)$ 只迭代 $\Phi$ 从 $a$ 出发，不依赖标记），是 $S$ 的子集。取 $b'=\min B_a$（序数最小，无需选择）；记 $a_{i+1}=b'$。递归 $a_0=\min S$、$a_{i+1}=\min B_{a_i}$ 在 $\omega$ 上定义，无 AC/DC。
- $a_i$ 两两不同且 $D(a_i,a_{i+1})=\mathbb Z$、$D(a_{i+1},a_i)=\varnothing$：局部条件无穷多次 ⇒ $D(a_i,a_{i+1})$ 含无界正数（由 §3 每个局部条件给 $m+1\in D$，无穷多 $m$ 给无界），向下封闭 ⇒ $\mathbb Z$；由 §2 $D(a_{i+1},a_i)=\varnothing$。若 $a_{i+1}$ 为以前某项 $a_j$（$j\le i$）：
  - $j=i$：$D(a_i,a_i)=\mathbb Z$ 与 $D(a_i,a_i)=\{k\le0\}$ 矛盾；
  - $j<i$：由归纳已有 $D(a_j,a_i)=\mathbb Z$、$D(a_i,a_j)=\varnothing$（若 $a_{i+1}=a_j$，则 $a_i\to a_j$ 的 $D$ 为 $\mathbb Z$，与已有 $D(a_i,a_j)=\varnothing$ 矛盾）；故无重复。因此 $\omega$-列确实无穷、且 $i<j$ 时 $D(a_i,a_j)=\mathbb Z$（加法：$D(a_i,a_{i+1})+\cdots+D(a_{j-1},a_j)=\mathbb Z$；或用归纳 $D(a_i,a_{i+1})=\mathbb Z$ 与 $D(a_{i+1},a_j)=\mathbb Z$ 相加），$D(a_j,a_i)=\varnothing$（若 $D(a_j,a_i)$ 非空 $l$，取 $k\in D(a_i,a_j)=\mathbb Z$ 使 $k+l>0$，则 $k+l\in D(a_j,a_j)$ 正，矛盾）。**相邻对的局部条件**由 $a_{i+1}\in B_{a_i}$ 得。故第二项。
- **“严格增长”校准**：原文 L103 只定义 $a_{i+1}=\min B_{a_i}$，并未要求 $a_{i+1}>a_i$（序数大小）。上述论证只给两两不同与 $D$-不对称。若取 $a_0=\min S$，则 $a_1>a_0$（不同且 $\ge\min$）；但以后 $a_{i+1}$ 可能小于 $a_i$ 的未用 $S$ 元素，原文未排除。因此任务书若把“无穷严格增长轨道列”理解为“按序数严格递增”，这**不是**原文结论；二分（O7）也不需要它。原文 L105 说“无穷严格增长不能由排除循环直接推出不可能”——若“严格增长”指 $D$ 关系的严格升链，则确实不能只靠排除有限环；若指序数递增，则更强且未证。建议把该句限定为“$D$-严格升链（$D(a_i,a_j)=\mathbb Z$, $D(a_j,a_i)=\varnothing$）”。
- “对每个选中的首秩，可取产生它的最小合格标记以恢复一份实际递归”：$c_a=\min\{c\in(H,T):\rho_h(U^e_{\pi(k,d(c))})=a\}$；$(H,T)$ 是集合、序数良序，最小存在；不需要 AC。$S$ 中每个 $a$ 都由某 $c$ 产生（定义），故非空。正确。
- “有限循环已经由 §2 排除”：正步数闭环不可能（$D(A,A)$ 无正元）；“无穷严格增长不能由排除循环直接推出不可能”：若按 $D$ 的升链，§2 只排除有限环，不排除无限升链（事实上第二项就是无限升链）；正确。
- “这里没有声称两个分支互斥”：第一项（存在 $a$ 所有规则有限命中）与第二项（无穷 $D$-升链）可否同时？原文不判；无问题。

### 7.4 依赖清单（含选择）

| 步骤 | 依赖 | 是否用选择 |
|---|---|---|
| $D$ 性质 | $T_m$ 单调、$A\le_*B$ 预序、定理 P、引理 G、定理 Q | 否（整数最小界，否不是选择） |
| (O2)/(O3) | `HitGaps` (H1)(H3)、$u_{n+1}\equiv\{u_n,w_n\}$、$u_n\equiv T_n$ | 否 |
| §4 无穷命中/宽度 | $D$ 加法、$C^+$ 大小、$b\in P$ 的高源逃逸 | 否（$W$ 取 HOD 基数最小） |
| §5 等价 | `HitGaps §2`、$C^+$ 规范枚举（`SeedClosure §1`）、定理 Q | 否（$b$ 单个）；枚举手写 |
| §6 $b'$、$S$、递归 | $e$ 的种子稳定、$L>\sigma$、$P$ 的乘积闭包、$S$ 为序数集、最小元 | 否（$c_a$ 最小序数；$a_{i+1}=\min B$） |

### 7.5 精确缺口/补丁（无黄灯；三条说明）

- **O-N1（低，补一句）**：L80 “反向由定理 Q 和投影等价读出 $w_m\in C^+(\{u_m,b\})$”可展开为上面 §7.3(D) 的 3 行：$T_{m+1}\le_*T_m\cup\{b\}\Rightarrow r_{m+1}\le_*T_m\cup\{b\}\Rightarrow r_i\le_*u_m\cup\{b\}$（$i\le m$）$\Rightarrow$（由 Q 的 $w_m\equiv\{r_1,\ldots,r_{m+1}\}$）$w_m\in C^+(\{u_m,b\})$。不影响结论。
- **O-N2（术语校准，重要）**：`OrbitLag.md:97–103` 的无穷列是“$S$ 中的无穷列 + $D(a_i,a_j)=\mathbb Z$, $D(a_j,a_i)=\varnothing$”，**不**声称按序数严格递增。任务书/摘要若写“无限严格增长轨道列”，应改为“$D$-严格升链”或“两两不同的 $D$-升链”；否则会把未证结论加进报告。原文 L105 的“无穷严格增长”若指 $D$-升链，则与上下文一致；若指序数增长，则应改词（例如“无穷 $D$-升链”）。
- O-N3（低）：L100–103 的 $D(a_i,a_{i+1})=\mathbb Z$ 由局部条件无穷多次 + §3 的“$m+1\in D$”给；文内可引 §3 的编号（O2）与 §2 的向下封闭，避免读者以为 $D=\mathbb Z$ 是从无限命中直接读出的。原文已写“§4 及步数相加”，补上“局部条件⇒无界正步数”一句即可。

**反例搜索记录**：试让 $a_{i+1}\in B_{a_i}$ 重复旧项（失败：$D(a_i,a_i)$ 无正元 / 已有 $D(a_i,a_j)=\varnothing$ 矛盾）；试从 $D(a_i,a_j)=\mathbb Z$ 反推实际命中（失败：原文 L80 明确“仅知 (5) 未证明足以推出无穷命中”，需要局部 (O5)）；试把“一次命中”的 $+2$ 算成 $+1$（失败：$w_{n+1}$ 的合成需要 $w_n\to u_{n+1}$ 与 $u_{n+2}$ 两步，$+2$ 精确）；试在 §6 用选择函数给每个 $a$ 选规则（失败：只需对每个 $a$ 取最小标记、对 $a$ 的最小 $B_a$，全部序数最小）。未找到反例。

---

## 8. 任务书 §二.U 七项核查逐条结论

| # | 任务书核查项 | 结论 | 依据（本报告） |
|---|---|---|---|
| 1 | `GlobalCoverFailure.md`：新底高与 $\Gamma>H(h)+\omega$ 兼容；任意给定集合参数构造真实轨道无隐藏 AC | **黄灯（兼容、无 AC；缺过渡句）** | §1.3(C)、§1.5 G-Y1/G-Y2/G-Y4；先定 $h_b$ 后取 $\Gamma>\max(T,H(h_b)+\omega)$ 兼容；$f$ 的构造 §3 是 $\forall X\exists f$，无选择；$\gamma>t$ 分支须补严格增共尾列 |
| 2 | `MinimalEscape.md`：$\alpha(u)=\alpha(t)$ 的推导；最小失败基数 vs 最小失败序数 | **黄灯（推导绿；“最小失败基数”名称需校准）** | §2.3(B)(C)、§2.5 M-Y1/M-Y2；$\alpha=\alpha(t)$ 是“最小的序数”，已证为 HOD 基数；未声称“最小失败 HOD 基数” |
| 3 | `FixedIndexProduct.md`：固定同一低下标列无需选择；界的存在性 | **黄灯（低；核心绿）** | §3.3(D)、§3.5 F-Y1/F-Y2/F-Y3；$q$ 固定一次、$\theta_i$ 随高度；纤维用替代作用在集合 $\mathcal R$ |
| 4 | `ActualWidths.md`：精确覆盖宽度 $\Lambda$、每步命中最小 HOD 索引基数 $\Lambda$；间歇/每步 | **绿灯** | §4.3(A)–(G)；式 (A1) 方向与 $K$ 的 $\delta$ 吸收；§6 下界与上界；L106 未排除间歇/一次 |
| 5 | `HitGaps.md`：OD 表 $I\times h\rightharpoonup I$ 成集/替代共界；任意晚任意长连续漏猜区间 | **黄灯（低；主定理绿）** | §5.3(A)(B)(E)、§5.5 H-Y1..H-Y5；表族=HOD∩函数集，首代码+替代给 $T$；(H5) 的 $+1$ 索引与 $B_{\Phi^j(b)}$ 对齐 |
| 6 | `IndividualCones.md`：加强高度下每条规则完全失败上锥；共尾命中理想 $\{\varnothing\}$ 与第 17 轮对齐 | **绿灯** | §6.3(C)；$\forall G\exists b\exists x\forall t$ 正是否定小族的正确量词，锥底可依赖 $G$；无滑坡 |
| 7 | `OrbitLag.md`：一次→可加正步数差、无穷→任意步数差、正步数不成有限环、§6 递归无选择 | **绿灯（校准“严格增长”措辞）** | §7.3(A)(B)(C)(E)；$n+2\in D$；$D=\mathbb Z$；$D(A,A)\le0$；$a_{i+1}=\min B_{a_i}$ 在序数集合上；原文只给 $D$-升链，非序数递增 |

---

## 9. 是否建议向 Gemini 申请升级汇报给 GPT

- **红灯 0，不构成需要打断 GPT 第 27 轮的紧急问题；不建议以此批问题申请“升级汇报”。**
- 但建议 Gemini 把以下 **可引用性补丁** 作为下一轮顺手修补转给 GPT（不作为停止条件）：
  1. **G-Y1 / P6（最高）**：`GlobalCoverFailure.md:21–23` 补“对 $h=h_b$ 取 $j$-不动 $\Gamma>\max\{T,H(h_b)+\omega\}$（$T$ 为短表代码上界，故 $g\in V_\Gamma$；也高于 $b$ 与反射高度）；取初始序数 $\sigma>d(T),b_0$ 且 $L=e(h)>\sigma$（或 $\sigma\le L$）”。这是第 18 轮 S-Y1 与 Q-P6 在第 19 轮的传播，不改结论。
  2. **G-Y2**：`GlobalCoverFailure.md:17` 把 $s$ 的存在与 $h_b$ 的封闭/cf 推导写成显式几行（替代、$q(\eta)+1$、$q(h_n)$）。
  3. **H-Y1**：`HitGaps.md:17` 固定低参数需明确“并入 $V_h$ 低输入变量求并，不进 $g$ 的 OD 代码”；否则与 §1 表族定义表面冲突。
  4. **H-Y2/H-Y3/H-Y4**：`HitGaps.md:37/86/15` 的三句过渡（$W\in\mathcal W_h$ 与 $b\in P$；$Y$ 的 HOD 大小 $h\delta=h$；$T'$ 与 $\sigma$ 的显式取值）。
  5. **G-Y4**：`GlobalCoverFailure.md:60` 的 $\gamma>t\Rightarrow\gamma=\alpha$ 补“$\gamma$ 是 HOD 正则且 $\operatorname{cf}^V\gamma=\omega$，由 `MinimalEscape §3` 的正则反向得 $\gamma\in\mathcal S$；于是 $\alpha\le\gamma$，结合 $\gamma\le\alpha$ 得等号”。（不能直接用原失败列 $x$ 的最小下标记 $y$，因 $x$ 可能不严格增。）
  6. **F-Y1/F-Y2/F-Y3**：`FixedIndexProduct.md:32/57/60` 的三处（$\rho_n$ 的 $h<ρ_n$ 与 $|\xi|^M<ρ_n$；L57 的“若 $h<θ$ 封闭”改写/直证；γ(h) 与纤维的集合性）。
  7. **M-Y1**：`MinimalEscape.md:2` 的“最小失败基数”注解（与 `ActualWidths.md:60` 一致），避免把“最小失败序数”误读为“最小失败 HOD 基数”。
  8. **O-N2**：`OrbitLag.md:97–103` 的“无穷严格增长”若被摘要引用，改为“$D$-严格升链（两两不同）”；或由 GPT 另证序数递增版本（本报告不声称）。
- 任何上述补丁都不改变已证结论；无任何红灯需要上报。

---

## 10. 自检声明

- 本报告只读主线文件，只在 `work/ds_U_round19_20_audit.md` 写入。
- 未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`；未碰触第 25–27 轮文件（RestartRanks、TreeReplay、SeedDecoder、IntegerDelay、FiniteDelays、ExpandedDecoder、ExactRecovery、WaitingCount、JointClock、JointProjection、AuxiliaryDepth、RelativeEscape 等）；未新建/修改 Lean 文件。
- 未读取 `work/gpt_log/`；未运行任何外部命令改文件。
- 所有“已证/已核对”均为条件纸面推论；不宣称 ZF(j) 被证伪或证相容。
- 可用 skill 目录已检查，无匹配；未加载 skill（不适用）。
- 任务板：已 `team_task_get task-26` 并以最新 `expected_revision` 执行 `claim`；完成本报告后以 `complete` 结案（见任务板记录）。
- 本报告中的红/黄/绿着色：**红 0；黄灯 14 条（G-Y1、G-Y2、G-Y3、G-Y4；M-Y1、M-Y2；F-Y1、F-Y2、F-Y3；H-Y1..H-Y5）。**其中 G-Y3、F-Y3、H-Y5 属低优先措辞，G-Y1/G-Y4 为必须补的界/过渡，其余为可引用性补句，不改变任何已证结论。`ActualWidths`、`IndividualCones`、`OrbitLag` 无黄灯；A-N1..A-N5、I-N1..I-N3、O-N1..O-N3 是低优先文字注记，不计黄灯。绿灯主定理 7 篇全部有实质结论；未与任何主线文件冲突。
- 未找到针对任何目标命题的反例；所有反例搜索路径列于各篇末尾。
