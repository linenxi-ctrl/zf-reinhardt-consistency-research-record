# 子任务 I：上游基础防线体检报告
## （AdaptiveCover §2 ／ FixedRanks、RightMap、OrbitCover ／ BO 上游链 BH→BO）

日期：2026-12-27  
执行：ds-i-foundation（DeepSeek 侧翼 I）  
范围：只读审计；**未修改** `01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`README.md`、`STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`。唯一写入本文件 `work/ds_I_upstream_foundation_audit.md`。  
方法：逐行阅读 `work/18_deepseek_side_tasks.md`、`01_主线/AdaptiveCover.md`、`01_主线/FixedRanks.md`、`01_主线/RightMap.md`、`01_主线/OrbitCover.md`、`02_覆盖与正规理想分支/FixedTests.md`、`UniversalTrace.md`、`SeparatorLimits.md`、`work/13_weak_normal_BP_audit.md`，并对照上游 `D:\SHU\large-cardinal-research\berkeley\No-Berkeley.md` 的引理 2、引理 3 和比较秩定义，另核对了 `03_辅助/Marginal.md`、`Branching.md`、`01_主线/Fibre.md`、`TestChain.md`、`LimitOrder.md`、`work/17_gpt_independent_cw_alpha.md` 中与依赖链直接相关的句子。  
Skill 检查：本会话 `available_skills` 目录里没有与 ZF 集合论／Reinhardt 证明审计匹配的 skill（均为 HOI4、Office、游戏、Blender 等任务），因此未加载 skill；也未使用任何 MCP 工具，仅用 read/grep 直接核对。
引用行号均为 2026-12-27 当前文件行号。

---

## 0. 红灯预警（§2 要求的醒目位置）

> **【红灯预警：无新增实质漏洞。】**  
> 本次三块审计（AdaptiveCover §2 的 $h$ 存在性归谬；FixedRanks / RightMap / OrbitCover 的量词次序、保序性、反射余量与共同见证；BH→BI→BJ→BK→BL→BM→BN→BO 的每一跳在 ZF 下的成立性）**没有发现必须立刻报 Gemini 再由 Gemini 预警 GPT 的上游地基实质漏洞**。  
> 未发现反例。发现的是若干处“写清即可”的表述/引理引用小补丁（见 §4），以及确认了几处本来就会成立、但容易被误读为选择的步骤。

**正常汇报建议：** 不必以“红灯”请求打断 GPT 主线；建议在侧任务汇总里以“常规审计通过 + 小补丁清单”上报（见 §5）。  
**边界声明：** 本报告不证明 $\mathsf{ZF}(j)$ 不一致，也不证明其一致；不涉及也不解决 $(CW_\alpha)$、第八轮无界分支、第九轮可分割分支、$\mathcal B_*$ 分离等本轮之外未决项。**不重报**第十三轮已被撤回的“高度固定性缺口”。

---

## 1. 结论（已证／条件成立／已否／未决）

### 1.1 AdaptiveCover §2 的 $h$ 存在性归谬 —— **已证（无条件于本报告外未决项）**

把“极限基数”“合格图”“全部可能像”“无界”都按纯集合语言一阶公式写出（§2），则：

- 归谬假设“不存在使合格图 $q(h)$ 无界的 $h$”下构造的 $\delta+1$ 长严格递增序列 $H$，**确实只由 $\delta$ 纯一阶定义**（递归规则只用序数最小／上确界和集合结构满足关系）。因此由 $j$ 的初等性与 $j(\delta)=\delta$ 得 $j(H)=H$，进而 $j(H_\kappa)=H_{j(\kappa)}\ge H_{\kappa+1}$ 与 $H_{\kappa+1}$ 的“严格超过全部可能像”矛盾。**$h$ 存在且唯一；$h>\delta$。**
- **$h$ 是极限序数且封闭**（无 $\xi<h$ 的 $V_\xi$ 子集满射到 $h$）成立；对 $\xi<h$，$\Theta(V_\xi)<h$ 成立。
- 全程没有使用选择公理；每处“取界”“取限制”都能用序数上确界、分离、序数良序最小值完成（§3.1 逐条）。
- 发现的只是**表述补丁**（写出 $\tau>h$ 的量化；“取界”改写为 $\sup$；“$S$ 是集合”的理由；“排除 $h$ 为后继”补一句；$\Theta$ 等号排除补“编码属于 $V_{\xi+m}$”）。**没有“已否”或“实质缺口”。**

**结论栏：已证。** 若暂不接受第十四轮定理 T 的一般形式，则归谬本身仍成立（该归谬不动用 $Q_i$ 的尾固定性），只是 $h$ 之后的第 3–6 节才用到 T。

### 1.2 FixedRanks / RightMap / OrbitCover —— **逐条：无误或需小补丁；无实质缺口**

在下列前提已接受的条件下逐行审计，结论为：

**前提（不是本次重报的缺口）：** (i) 第十四轮尾列最终固定引理（定理 T）及其有限批尾交推论；(ii) 上游 No-Berkeley 引理 2、引理 3 与比较秩保护；(iii) 第三轮已得的两图 $d,e$ 及封闭高度 $h$（§1.1）；(iv) 各文档自己声明的、属于本轮之外的未决接口（$(CW_\alpha)$ 等）。

- `FixedRanks` 引理 1、定理 I、定理 J、定理 K、§6 的 $\Theta(X_\alpha)<\delta$：**无误**（若干行需补“反射余量/序数最小存在”一句）。
- `RightMap` 定理 O、定理 P、§4 (1)、§5 轨道：**无误**。定理 P 的“$\Phi$ 只在共同固定对上保序”的提醒、定理 O 的严格界都成立，且证明没有暗用共同见证。
- `OrbitCover` 定理 Q、定理 R、定理 S、§4 推论、定理 T、§6 判据：**无误**（规范良序/最小代码的用法均不依赖选择公理）。
- 找到的待补点见 §4 的 P9–P24；性质全部是“**需小补丁（表述/引理引用）**”，没有一条是“实质缺口”。

**结论栏：在 1.1 及 T 的前提下，条件成立；就属于本任务范围的部分，逐条裁为“无误 / 需小补丁”，无一“实质缺口”。**

### 1.3 BO 上游链（BH → BI → BJ → BK → BL → BM → BN → BO）—— **每一跳在无选择 ZF 下成立**

- BH（引理，FixedTests）①②③：**无误**。
- BI（定理，FixedTests）：**无误**。用 BI 的标记顺序取“首个有效标记组”是类良序上的最小值，不是选择公理；对 $C_b$ 逐点固定的假设由 FixedTests §2 验证（依赖 T）。
- BJ（引理，UniversalTrace）：**无误**。HOD 归纳、共尾列 $f$ 的存在（定义即存在，单个实例化）、递减非空族交为空时“首次退出层数”有界于 $\Theta(W_{z'})$、以及不把 $f$ 放进 HOD 的做法都对。**没有选择**。
- BK（定理，UniversalTrace）：**无误**（在其测度原子情形及 AR/BC 等前文前提下）。
- BL（引理，SeparatorLimits §1）：**无误**。表由 BI 的 ${<}h$ 层列给出（“序型 $<h$ 违反封闭性”用的是 $h$ 封闭），$cf^V\delta=\omega$ 与 $D$ 可数完备给共同 $\gamma$，$g_*D\in\mathcal W_h$ 由拉回保序嵌入给出（因为 $D\in\mathcal W_h$）。**没有选择**。
- BM（引理，SeparatorLimits §2）：**无误，但有一处“可定义选取”必须点明**：对每个 $\xi<h$ 取“**首个**标记组 $b_\xi$”。这是按 BI 的标记顺序在序数编码中取最小，**不是选择公理**（每个 $\xi$ 各自用公式确定一个最小序数；$h$ 是集合，Replacement 给出整列）。如果这里只说“取一个标记组”，那就真的需要 AC；当前文本的“首个”正是避免它的那一句。建议把“按 BI 的标记顺序”显式写出（§4 的 P19）。
- BN（定理，SeparatorLimits §3）：**无误**。“反向包含”（$\mathcal P(h)\cap\mathrm{OD}(V_h)\subseteq\mathcal B_*$）“直接来自 BH”需补一句：把 $V_h$ 参数吸收进变量 $v$，得到**只带序数参数**的关系 $R_0=\{(v,\xi):\varphi(\xi,v,\vec\alpha)\}$ 属 $\mathrm{OD}$，由 BH(1) 得 FixPar，再取截面 $R_0[t]$（§4 的 P22）。
- BO（定理，SeparatorLimits §4）：**无误**。$\operatorname{cf}^V h=h$ 与 $\operatorname{cf}^V h<h$ 两个情形都不使用选择：前者用“若全有界则 $t\mapsto\sup S_t$ 的值域在 $h$ 无界，进而 $V_\eta$ 的子集满射到 $h$ 违背封闭性”；后者构造 $H_j\subset V_\eta$、$t=\langle H_j:j<\nu\rangle$ 并说明 $\max(\eta,\nu)+\omega<h$（$h$ 封闭 ⇒ $\xi+\omega<h$）。
- BP（推论，§5）的**前提边界**：现在正文（L116）已明写“这里的 $\mathcal W_h$ 采用 No-Berkeley §3 的定义，特别要求 $h^h/D$ 对父超滤子 $D$ 良序”，且写出“若 $\mathcal W_h$ 被解释为所有超滤子，则本段的存在性必须另加 $h^h/D$ 良序假设”。**`work/13_weak_normal_BP_audit.md` 要求的修补已落实**；BP 的条件性语句（“任一这样的 $N$”）成立，不需要重报。

**结论栏：整条链在 ZF（无选择）下，以已接受的上游为条件，成立。** 其中 BM 的 D-极限粘合**确实依赖“可定义挑选”（逐 $\xi$ 取最小标记组），但它不依赖选择公理**；其可定义性来源是 BI 的标记良序，而不是任何新的选择原则。

---

## 2. 精确命题与量词

### 2.1 AdaptiveCover §2：$h$ 的存在性与基本性质（重写成可检查的量词形式）

**定义（合格图，一阶化）。** 对 $\delta$，称 $q$ 为 $\delta$-合格图，当且仅当
$$
\exists \tau\ \Big[\ \tau\ \text{是无限初始序数且是极限序数}
\ \wedge\ q:V_\tau\to V_\tau\ \text{初等}
\ \wedge\ q(\delta)=\delta\ \wedge\ \operatorname{crit}(q)<\delta\ \Big],
$$
其中“$q$ 初等”是指
$$
\forall n\in\omega\ \forall \bar a\in V_\tau^{<\omega}\ 
\big[\mathrm{Sat}(V_\tau,\ulcorner \varphi_n\urcorner,\bar a)
\leftrightarrow
\mathrm{Sat}(V_\tau,\ulcorner\varphi_n\urcorner,q(\bar a))\big]
$$
（$\mathrm{Sat}$ 是集合 $V_\tau$ 的满足关系，已由集合论中的递归定义得到；$q(\bar a)$ 逐坐标作用）。$\operatorname{crit}(q)$ 是“最小被移动序数”的一阶缩写；$\tau$ 是“无限初始序数＋极限序数”是一阶的（基数一阶定义为不存在到更小序数的双射）。这些都不需要 AC。

**无界性谓词。** 令
$$
P(h)\ \equiv\ \forall\beta<\mathrm{Ord}\ \exists\tau\ \exists q\
[\ \tau>h\wedge \tau>\beta\ \wedge\ (\tau,q)\ \delta\text{-合格}\ \wedge\ \beta<q(h)\ ].
$$
这里“$\tau>h$”必须写出，否则 $q(h)$ 无定义（$h$ 需要是 $V_\tau$ 的元素）。

**命题 2.1.1（h 的存在）。** 存在序数 $h$ 使 $P(h)$，且取最小者仍记为 $h$，则 $h>\delta$。  
（本文的任务正是核验给出的归谬，不把它当已接受定理；归谬如下。）

**归谬的精确内容。** 假设 $\neg P(h)$ 对所有 $h$ 成立。则对每个 $h\ge\delta+1$，集合
$$
B(h)\ :=\ \min\Big\{\beta:\forall\tau>h\,\forall q\,
\big[(\tau,q)\ \delta\text{-合格}\Rightarrow q(h)<\beta\big]\Big\}
$$
有定义（非空、有最小元；所有 $q(h)$ 都属于同一个序数 $\beta$，由分离得到集合），且 $B(h)>h$（合格图在序数上满足 $q(h)\ge h$）。于是定义
$$
H_0=\delta+1,\qquad H_{\xi+1}=B(H_\xi),\qquad
H_\lambda=\sup_{\xi<\lambda}H_\xi\quad(\lambda\le\delta\ \text{极限}).
$$
这是长度 $\delta+1$ 的超限递归，规则只用 $\delta$ 与纯集合语言；ZF 的超限递归定理 + 替代给出唯一集合 $H$（一个函数型集合）。$H$ 严格递增。
**关键：** $H$ 满足一个带参数 $\delta$ 的一阶公式且唯一，故 $j(H)=H$；$j(\delta)=\delta$ 由 $\delta=\sup_n j^n(\kappa)$ 的初等性。取 $\tau$ 为充分高的 $j$-不动极限基数（构造见 AdaptiveCover L28：反复取严格高于当前像的首个无限初始序数再取可数上确界），$q:=j\restriction V_\tau$ 是合格图，且
$$
j(H_\kappa)=H_{j(\kappa)}\ge H_{\kappa+1},
$$
（前者是同 $j(H)=H$ 与 $j$ 对函数取值的相容，后者是 $\kappa<j(\kappa)$ 与 $H$ 严增），另一方面 $H_{\kappa+1}=B(H_\kappa)>q(H_\kappa)=j(H_\kappa)$，矛盾。故 $P$ 非空；令 $h=\min\{h:P(h)\}$。$h>\delta$：若 $h\le\delta$，对任意合格 $q$ 有 $q(h)\le q(\delta)=\delta$（$h<\delta$ 时 $q(h)<q(\delta)=\delta$；$h=\delta$ 时等号），故 $P(h)$ 假。**证毕。**

**命题 2.1.2（h 极限）。** 若 $h=\eta+1$，则对任意合格 $q$（源 $>h$）有 $q(h)=q(\eta)+1$；而 $\eta<h$ 时 $\{q(\eta):q\ \text{合格}\}$ 有界（$h$ 的最小性），故 $\{q(h)\}$ 有界，与 $P(h)$ 矛盾。故 $h$ 是极限序数。

**命题 2.1.3（有界层的限制是集合）。** 令
$$
S=\{\,q\restriction V_h\ :\ q\ \delta\text{-合格},\ 源(q)>h\,\}.
$$
由 $h$ 的最小性：
$$
\theta:=\sup_{a<h}\ \sup\{\,q(a)+1:\ q\ \delta\text{-合格},\ 源(q)>a\,\}<\mathrm{Ord}\ \text{有界};
\qquad\text{（直接取上确界，无需选择）}
$$
且对任意 $x\in V_h$，$q(x)$ 的秩为 $q(\operatorname{rank}(x))<\theta$。故 $q\restriction V_h\subseteq V_h\times V_\theta$，即 $S\subseteq{}^{V_h}V_\theta$ 是集合。

**命题 2.1.4（共同限制 $s$ 的存在且 $s(a)<h$）。**
$$
\exists s\in S\quad \{q(h):q\ \delta\text{-合格},\ q\restriction V_h=s\}\ \text{无界}.
$$
证明：$S$ 是集合；若各 $s$ 类的像皆有界，则该集合（$S$ 的并）也有界，与 $P(h)$ 矛盾。取这样的 $s$。对 $a<h$：若 $s(a)=q(a)\ge h$，取 $q$ 使 $q\restriction V_h=s$，源 $\tau>\max(h,s(a))$；则 $q^2$ 是合格图（初等、crit 不变、固定 $\delta$），$q^2(a)\ge q(h)$ 沿该 $s$ 类无界，与 $a<h$ 时 $\{q(a)\}$ 有界矛盾。故 $s(a)<h$ 对所有 $a<h$。

**命题 2.1.5（h 封闭）。** 不存在 $\xi<h$、$X\subseteq V_\xi$ 与满射 $f:X\twoheadrightarrow h$。  
证明：若存在，取命题 2.1.4 的 $s$。对任一 $q$（合格，$q\restriction V_h=s$，源足够高），$X\in V_h$（$X\subseteq V_\xi$，$\xi<h$，$h$ 极限），故 $q(X)=s[X]=:X'$，且由初等性 $q(f):X'\to q(h)$ 是满射。$X'\subseteq V_{s(\xi)}$（用 $s(\xi)<h$ 与初等性）是**固定**集合，而 $q(h)$ 沿该 $s$ 类无界。于是 $X'$ 满射到任意大序数（对 $\beta$ 取 $q(h)>\beta$ 并截断），特别满射到 $\mathrm{Hartogs}(X')+1$，矛盾。故 $h$ 封闭。

**命题 2.1.6（刚性界）。** 对 $\xi<h$，$\Theta(V_\xi)<h$。  
证明：若 $\Theta(V_\xi)\ge h$，令 $C$ 为“$V_\xi$ 子集上的预良序编码”的集合。$C\subseteq V_{\xi+m}$ 对某个固定有限 $m$ 成立（编码是把关系加上参数后的有界秩集合）。映射 $c\mapsto \mathrm{otp}(c)$ 的像包含所有 $\alpha<\Theta(V_\xi)$（按 $\Theta$ 的定义），从而包含 $h$；于是 $V_{\xi+m}$ 的子集满射到 $h$，与命题 2.1.5（$\xi+m<h$，因 $h$ 极限）矛盾。取像只对**全部编码的集合**取像，不需为每个 $\alpha$ 选代表，故不用选择。

### 2.2 FixedRanks / RightMap / OrbitCover 的精确量词（只列受审的关键句）

以下均固定：$h>\delta$ 封闭，$H=H(h)=\operatorname{ran}\rho_h$，$R(s)=\max\{s,H(s)\}+\omega\cdot4$，$I_h=[h,H(h))$，$\delta=\sup_n j^n(\kappa)$。

- **引理 1（FixedRanks L22–28）.** 对有限 $A\subset H$、固定参数（$\gamma,B,a,R$），$\mathcal P(A)$ 为“$V_R$ 上固定 $\delta,h,a,B,A$、$\gamma<\operatorname{crit}<\delta$ 的初等自图”之集，$C(A)=\{\xi<H:\forall p\in\mathcal P(A)\,p(\xi)=\xi\}$。则
  $$
  q:V_{R+\omega}\to V_{R+\omega}\ \text{初等},\quad q(R)=R,\quad q\restriction V_R\in\mathcal P(A)
  \ \Longrightarrow\ \operatorname{otp} C(A)<\operatorname{crit}(q).
  $$
  特别对每个有限 $A$，$\operatorname{otp} C(A)<\delta$。
- **定理 I（L47–51）.** 对每个 $n<\omega$、每组有限低标记 $B$ 与 $\gamma<\delta$：
  $$
  \mu_{n+1}<c_n\le\theta_n<\mu_{n+2}<\delta,\qquad
  c_n=\min(H\setminus C_n),
  $$
  其中 $\mu_m=\min\{\operatorname{crit}(t):t\in Z_m\}$，$Z_m$ 为“$V_h$ 自图、固定 $\delta,B$、$\operatorname{crit}\in(\gamma,\delta)$、$F_t\in E_i\ (i<m)$”之集，$C_n=C(\{u_n\})$，$c_n=\min\{\operatorname{crit}(p):p\in\mathcal P(\{u_n\})\}$，$\theta_n=\operatorname{otp} C_n$。
- **定理 J（L81）.** 对 $\alpha,\beta,\eta<H$：
  $$
  \operatorname{otp}J(\alpha,\beta)<\delta,\quad
  \operatorname{otp}M(\eta)<\delta,\quad
  \operatorname{otp}T(\alpha,\beta)<\delta .
  $$
- **定理 K（L101–105）.** 对序数可定义的部分函数 $G$（输入 $\mathcal V_n\times V_h$），存在序数可定义部分函数 $g(n,\alpha,i)$（$i<h$）使
  $$
  \operatorname{ran}_{i<h}g(n,\alpha,i)
  =\bigcup_{v\in\mathcal V_n,\ u(v)=\alpha}\operatorname{ran}_{x\in V_h}G(v,x).
  $$
- **§6（L142）.** $\Theta(X_\alpha)<\delta$，$X_\alpha=\{D\in\mathcal W_h:\rho_h(D)=\alpha\}$，$\Theta$ 取“不能由该族子集满射到的最小序数”。
- **定理 O（RightMap L44–47）.** 对非空有限 $A\subset I_h$、有限 $B\subset h$：
  $$
  \theta_B(A)<c_B(\Phi[A]),\qquad
  c_B(A)=\min_{p\in\mathcal P_B(A)}\operatorname{crit}(p),
  $$
  $\theta_B(A)=\operatorname{otp}\widehat C_B(A)$（$\widehat C$ 允许 $y<H(h)$），$\Phi(x)=\rho_h(D_x)$，$D_x=\{A\subseteq h:d(x)\in e(A)\}$。
- **定理 P（L69–74）.** 同参数下
  $$
  y\in C_B(A)\Longrightarrow \Phi(y)\in C_B(\Phi[A]);
  $$
  且 $A=\{x\},\ y<x\Rightarrow \Phi(y)<\Phi(x)$（**仅对共同固定对**；未声称 $\Phi$ 在 $I_h$ 上单调）。
- **§4 (1)（L93–97）.** 对真实序列与 $i<n$：
  $$
  D_{u_i}\lhd D_{u_n},\quad w_i<w_n,\quad w_i\in C(w_n),\quad
  \theta_B(u_n)<c_B(w_n)\le c_B(u_{n+1}).
  $$
- **OrbitCover 定理 Q（L19–25）.** 对真实序列，$\{u_n\}\equiv\{r_0,\ldots,r_n\}$、$\{w_n\}\equiv\{r_1,\ldots,r_{n+1}\}$。
- **定理 R（L48）.** 四行可读状态↔预测目标之间的转换保持每个见证在每个原先命中位置的命中。
- **定理 S（L70–74）.** $\exists x\in I_h$，使每条以 $x$ 为起点的真实轨道与每个序数可定义统一规则（允许用 $x$ 和有限序数参数）都有一步不命中。
- **定理 T（L96–102）.** 在状态 $s=(n,u_n)$ 上，三类统一规则（单点、序型 $<\lambda$ 的集合族、序型 $<\lambda$ 的区间族；“至少一次”或“每步”）的存在性等价；$\lambda=(h^+)^{\mathrm{HOD}}$。
- **§6 判据（L120）.** $Y_s$ 有序数可定义的 $h$ 上部分满射 $\iff\exists\tau,a\,Y_s\subseteq K_{\tau,a}(s)$，$K_{\tau,a}$ 定义见 L112–118。

### 2.3 BO 上游链的精确命题（BH→BO）

- **BH（FixedTests L9–21）.** $\operatorname{FixPar}(b)$ 的定义：$\exists R,\gamma<\delta,a\in R^{<\omega}$（$R$ 极限 $>h+\omega$，$b\in V_R$）使每个 $V_R$ 的初等自图 $p$ 满足“$p$ 逐项固定 $\delta,h,a$ 且 $\gamma<\operatorname{crit}(p)<\delta\Rightarrow p(b)=b$”。则  
  (1) 每个序数、每个序数可定义集合满足 FixPar；  
  (2) $b_1,\dots,b_m$ 满足 ⇒ 由它们与有限序数参数在 $V$ 中唯一定义的集合也满足；  
  (3) 每个 $D\in\mathcal W_h$ 满足（标记 $\rho_h(D)$ 后用 No-Berkeley 引理 3）。
- **BI（L47–51）.** $\tau=(2^h)^{\mathrm{HOD}}$，$\mathcal B_*=\{R_0[t]:R_0\subseteq V_h,\operatorname{FixPar}(R_0),t\in V_h\}$。存在 $\theta\le\tau$ 与一致序数可定义的 $(C_i:i<\theta)$ 使 $\mathcal B_*=\{R_0[t]:i<\theta,R_0\in C_i,t\in V_h\}$。（证明用 BB 的对固定虚位父项版本与 HOD 规范良序；完整表相等 ⇔ $C_b$ 相等。）
- **BJ（UniversalTrace L9–46）.** 在 BB 框架下，若 $\theta<\chi$ 且 $(C_i:i<\theta)$ 一致序数可定义，任意有限多个 $C_i,W_z,X_u$ 有共同的逐点固定图，$T_z(w)\subseteq\Omega=\{(i,R,t):i<\theta,R\in C_i,t\in V_h\}$，则完整表的最小代表在 HOD 中 $<\chi$ 个；列数有限时 $\le\tau$。
- **BK（L65–82）.** 在原子情形，删去小族后每条剩余真实序列无穷多步满足：若 $y=w_n$ 的右秩类 $L_s(y)$ 序型 $\ge\chi$，则对每个 $z\in L_s(y)$ 有 $W'\in W_{u,z}$ 使
  $$
  l_*W'=D,\quad \forall\beta\in K_{s,z}\ B_{s,z,\beta}(W')=B_{s,y,\alpha}(W),\quad
  W'\cap\mathcal B_*=W\cap\mathcal B_*,\quad
  (r_*W')\cap\mathcal B_*=(r_*W)\cap\mathcal B_* .
  $$
- **BL（SeparatorLimits L9–14）.** 设 $x:h\to V_h$ 且 $D$-几乎所有 $\xi$ 有 $\operatorname{FixPar}(x(\xi))$。则存在高度、有限序数标记、$\gamma<\delta$，使每个符合该标记的 $p$ 满足 $p(D)=D$ 且 $\{\xi<h:p(x)(\xi)=x(\xi)\}\in D$。
- **BM（L42）.** 设 $t\in V_h$、$A\subseteq h$。若对每个 $\xi<h$（或共尾多 $\xi$）有 $A\cap\xi\in\mathcal B(t)=\{R[t]:R\subseteq V_h,\operatorname{FixPar}(R)\}$，则 $A\in\mathcal B(t)$。
- **BN（L62–66）.** $\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h)$；更精确地，$t\in V_\eta$、$A\in\mathcal B(t)$ ⇒ $A$ 可由序数和秩 $<\max(\eta,\delta)+\omega$ 的一个参数定义。
- **BO（L91–95）.** 对 $A\subseteq h$，
  $$
  A\in\mathcal B_*\iff \sup_{\xi<h}m_A(\xi)<h,\qquad
  m_A(\xi)=\min\{\operatorname{rank}(t):t\in V_h,\ A\cap\xi\in\mathrm{OD}(t)\};
  $$
  右端等价于存在固定 $\eta<h$ 使共尾多 $\xi$ 有 $t_\xi\in V_\eta$ 使 $A\cap\xi\in\mathrm{OD}(t_\xi)$（逐点存在，不要一列选择函数）。
- **推论 BP（L118–124，仅核边界）.** 对任意 $A\subseteq h$ 与“任一这样的”弱正规 $N\in\mathcal W_h$：
  $$
  A\notin\mathcal B_*\iff\{\xi<h:m_A(\xi)=\xi\}\in N .
  $$
  其存在性来自 $D\in\mathcal W_h$（$h^h/D$ 良序）推出的 $N=f_*D$；如把 $\mathcal W_h$ 读作所有超滤子，则须另加良序假设（正文已注明）。

---

## 3. 逐条依赖清单（含是否用选择）

### 3.1 AdaptiveCover §2

| # | 行 | 步骤 | 依赖 | 用选择？ | 裁定 |
|---|---|---|---|---|---|
| A1 | L28 | 合格图的定义（$\tau$ 极限基数、$q$ 初等、$q(\delta)=\delta$、$\operatorname{crit}<\delta$） | 集合满足关系 Sat、基数/初始序数的一阶定义 | 否 | 无误（建议写公式） |
| A2 | L28 | 任意高的合格图：$j$-不动极限基数 $\tau$ 的存在 | 取“首个无限初始序数”、$\omega$ 递归、上确界 | 否（“首个”唯一） | 无误 |
| A3 | L30 | 归谬假设下 $B(h)$ 存在、$H$ 的 $\delta+1$ 长递归 | 替代、超限递归、分离；**$B(h)$ 用上确界定义** | 否 | 无误（P1/P2） |
| A4 | L30 | $H$ 由 $\delta$ 纯一阶定义、$j(H)=H$ | $j$ 初等、$j(\delta)=\delta$、唯一性 | 否 | 无误 |
| A5 | L30 | $j(H_\kappa)=H_{j(\kappa)}\ge H_{\kappa+1}$ 与 $B(H_\kappa)$ 矛盾 | $j$ 对函数取值的相容、$\kappa<j(\kappa)$ | 否 | 无误 |
| A6 | L30/L32 | $h>\delta$、$h$ 极限 | 最小性、$q(\delta)=\delta$ | 否 | 无误（P5） |
| A7 | L32 | 对 $a<h$ 的全部像取界，再取一次共同界 | 序数 $\sup$ | 否 | 无误（P2/P4） |
| A8 | L32 | $S$ 是集合、取 $s\in S$ 使 $s$-类像无界 | 分离、序数良序最小；只需一次存在实例化 | 否 | 无误（P3） |
| A9 | L32 | $s(a)<h$ 用 $q^2$ 反证 | 初等性、复合、源高 | 否 | 无误 |
| A10 | L32 | 若 $V_\xi$ 子集满射到 $h$ 则矛盾 ⇒ 封闭 | Hartogs、满射搬运 | 否（Hartogs 是 ZF 定理） | 无误 |
| A11 | L32 | $\Theta(V_\xi)<h$ | 编码集 $C\subseteq V_{\xi+m}$、取像、封闭 | 否 | 无误（P6） |

### 3.2 FixedRanks / RightMap / OrbitCover

| # | 位置 | 命题/步骤 | 依赖 | 用选择？ | 裁定 |
|---|---|---|---|---|---|
| B1 | FixedRanks L22–28 | 引理 1：$\operatorname{otp}C(A)<\operatorname{crit}(q)$ | 枚举、逐点固定、$q$ 固定参数 | 否 | 无误 |
| B2 | L30 | 取 $j$-不动 Γ 与充分晚 $Q_i$ 固定有限标记/临界点 $>\gamma$ | 第十四轮 T（**已修**）、$\kappa_i\to\delta$ | 否 | 无误（引用 T） |
| B3 | L36–40 | $Z_m\neq\varnothing$、$\mu_m$ 存在 | 第二轮尾交论证（T）、序数最小值 | 否 | 无误 |
| B4 | L53 | 左端 $\mu_{n+1}<c_n$：p 固定 $E_n$ 用秩保护；限制 p 过 $Z_{n+1}$ | Lemma 3、对角论证、秩保护 | 否 | 无误 |
| B5 | L55–61 | 右端：取 $t$ 达 $\mu_{n+2}$；$e(t)$ 固定 $b_{n+1}$、解码 $d(u_n)$、限制拉回 $q$ | 初等性、反射余量、$d,e$ 在 $V_h$ 一致 | 否（单个 t 由 min 取） | 无误（P9） |
| B6 | L70–83 | 定理 J：$J,M,T\subseteq C(\{\alpha,\beta\})$ 用引理 G、引理 1 | 定理 D 双射、比较秩保护 | 否 | 无误 |
| B7 | L99–117 | 定理 K：反射 $V_\tau$、取 $Q_s$ 固定 $\tau$ 等；$otp Y<\mathrm{crit}(Q_s)$ | 反射、T、引理 1 的枚举论证 | 否 | 无误 |
| B8 | L138–156 | $\Theta(X_\alpha)<\delta$；$Y$ 的 $\Theta$ 界 | 秩保护逐点固定 $X_\alpha$、预良序商序号 | 否 | 无误 |
| B9 | RightMap L11–16 | $H(s)<v$、$d(R(h))=R(k)$、$R(k)+\omega\cdot3<L$ | 封闭（$\xi+\omega<h$）、$d$ 初等 | 否 | 无误（P9） |
| B10 | L18–29 | $D_x$、$\Phi(x)$、$a(d(x))=k$ | 比较秩、封闭、绝对性 | 否 | 无误（P10） |
| B11 | L44–59 | 定理 O：对 $p\in\mathcal P_B(\Phi[A])$，$e(t)$ 固定 $k$ 及 $d(\widehat C_B(A))$ 枚举 ⇒ $\theta_B(A)<c_B(\Phi[A])$ | 对角论证、引理 G、引理 1、$q$ 属于图像图族 | 否 | 无误 |
| B12 | L61–65 | $\Phi[A]\nsubseteq C_B(A)$；$G$ 的输出排除 | 定理 O | 否 | 无误 |
| B13 | L69–88 | 定理 P：$f$ 由 $\widehat C$ 定义；$W$ 固定；$\xi<\operatorname{crit}(p)$；$f_*W=D_y$ | 引理 G、定理 O、有限交 | 否 | 无误（P12 记号） |
| B14 | L93–109 | (1)；短集逃逸；$N$ 的不等式 | 定理 O/P、引理 G、T、LimitOrder 定理 M | 否 | 无误（P13） |
| B15 | L111–124 | $z_i=\Phi^i(h)$ 下界序列逃出短集 | 定理 O/P、尾列/T、最小临界点 | 否 | 无误 |
| B16 | OrbitCover L19–35 | 定理 Q、$C(u_n)$ 的轨道前缀界 | 定理 P、引理 G | 否 | 无误 |
| B17 | L46–59 | 定理 R 的四行转换 | 枚举 $<\delta$ 的位置 | 否 | 无误（P14） |
| B18 | L70–74 | 定理 S：对每起点取**首个**规则代码 | 序数编码的最小（非选择）；分支篇 §1 | 否 | 无误（P15） |
| B19 | L76–89 | §4 递减删除、首个触发阶段/代码、Hartogs 稳定 | 序数最小、Hartogs | 否 | 无误 |
| B20 | L96–102 | 定理 T 的 HOD 满射取“规范良序首个” | HOD 全局良序 | 否 | 无误（P16） |
| B21 | L112–124 | §6 判据：每个答案把输入序号加入 $B$；反射高度 | T、引理 1、$\forall y\exists$ 的单步存在 | 否 | 无误 |

### 3.3 BO 上游链

| # | 位置 | 命题/步骤 | 依赖 | 用选择？ | 裁定 |
|---|---|---|---|---|---|
| C1 | FixedTests L9–21 | BH ①②③ | 有限公式 ZF 反射、标记增强、引理 3 | 否 | 无误 |
| C2 | L47–57 | BI：对每个 $C_b$ 取**首个**有效标记组，替代 → 指标集；用 BB 得 HOD 大小 $\le\tau$ | 类良序的最小（序数编码）；BB；HOD 规范双射 | 否 | 无误（P18） |
| C3 | UniversalTrace L9–35 | BJ 一列：$\mathcal F_z$ 有 $\le\tau$ 组；码 $c(T)$；组内序型 $<\delta$ | BB、$\Theta<\delta$ 定理、序数最小 | 否 | 无误 |
| C4 | L37–46 | BJ 无限列：HOD 基数归纳、$\lambda<\chi$、$cf^V\theta\ge\delta$ 时递减交、$<\delta$ 时共尾列编码 | 递减非空族交空会给出 $\Theta(W_{z'})$ 矛盾；$f$ 存在实例化 | 否（$f$ 是一次选择，不是 AC） | 无误 |
| C5 | L50–82 | BK：短类并、$K_s$ 对角交、长类匹配 $W'$、$\mathcal B_*$ 轴 | AR、BC、BI、BN 前驱、BG | 否 | 无误 |
| C6 | SeparatorLimits L9–36 | BL：按 BI 序列表、$h$ 层 $<h$、$cf\delta=\omega$ 找共同 $\gamma$、$a_*D,i_*D\in W_h$、对角论证 | BI、BH、$D$ 可数完备（$W_h$ 良序）、$D\in W_h$ | 否 | 无误 |
| C7 | L42–56 | BM：逐 $\xi$ **取首个** $b_\xi$；$x(\xi)$ 并；BH 闭包 ⇒ FixPar；$R^*$；BL 得 $p$；截段 | BI 首标记良序、BH、BL、$D$ 可数完备 | **否——用可定义选取（最小标记），非 AC** | 无误（P19） |
| C8 | L62–80 | BN：主方向用 $Y$ 的 $\Theta$ 与首差异编码；反向用 BH | $\Theta(Y\times Y)<\delta$、首差异最小、BH(1) | 否 | 无误（P22） |
| C9 | L84–112 | BO：$m_A$ 单调用；$\operatorname{cf}h=h$ 时 $t\mapsto\sup S_t$；$\operatorname{cf}h<h$ 时 $H_j$ 与 $t$ | 封闭（$\xi+\omega<h$）、BI/BH、序数最小 | 否 | 无误（P23） |
| C10 | L116–126 | §5 弱正规 $N$ 的构造；BP 的双向 | $D\in\mathcal W_h$ 的 $h^h/D$ 良序；“最小无界类取任一代表”是单个实例化 | 否（若 $\mathcal W_h$=所有超滤子则**另加**良序假设） | 条件成立，边界已写明 |
| C11 | L128–140 | §6 求和表示与 $m_A$ 的推论 | BP、BP 对每个 $N$ | 否 | 无误（不属本轮缺口） |

---

## 4. 精确缺口或反例

### 4.1 实质缺口：无；已否：无

- **实质缺口 0 条。** 三块内容的每个关键量词交换、保序性、反射余量、共同见证位置都检查过；凡看似选择的地方都能由“序数编码取最小 / 取上确界 / 分离”落地。
- **反例搜索 0 条。** 试过的破坏路径：让 $h$ 为非基数（被封闭性排除：取 $\theta<a$ 与双射 $\theta\to a$ 的 $\theta\in V_{\theta+1}$ 得满射）；让 $h$ 为后继（$q(h)=q(\eta)+1$ 有界）；让 $q\cong q\restriction V_h$ 在某 $a<h$ 处把 $s(a)$ 送到 $\ge h$（$q^2$ 与最小性矛盾）；让 $\Theta(V_\xi)=h$（编码集在 $V_{\xi+m}$ 满射到 $h$ 与封闭矛盾）；让 BM 需选 $b_\xi$ 而无良序（BI 标签良序使其可定义最小）；让 BO 正则分支需逐个选 $t$（用 $\sup$ 反证成单个 $t$）。全部不成立。

### 4.2 需小补丁（都是“表述/引用”，不是逻辑缺口）

**AdaptiveCover §2**
- **P1 (L30).** 把 $P(h)$ 显式写成 $\forall\beta\,\exists\tau>h\,\exists q\ [\delta\text{-合格}\wedge\beta<q(h)]$，并在定义“合格图”时说明 $q(h)$ 只在 $\tau>h$ 时有意义。建议同时把“$\tau$ 极限基数”明确为“无限初始序数且极限序数”。
- **P2 (L30).** $B(h)$ 直接写成 $\min\{\beta:\forall\tau>h\,\forall q\,\ldots q(h)<\beta\}$（而不是“取共同界”）；括号说明“全体 $q(h)$ 有界时是集合，故可用分离”。
- **P3 (L32).** “用替代选出一种固定限制 $s$”改为：$S$ 是集合（用 $\theta$ 的秩界），由分离取 $S'=\{s\in S:\text{该 }s\text{-类像无界}\}\ne\varnothing$，再任取一个 $s\in S'$；这是存在实例化，不是选择公理。
- **P4 (L32).** “限制全落在某一个集合中”补一行：对 $x\in V_h$，$\operatorname{rank}(q(x))=q(\operatorname{rank}(x))<\theta$，故 $S\subseteq{}^{V_h}V_\theta$ 是集合。
- **P5 (L32).** “由此也排除 $h$ 为后继”补一句：若 $h=\eta+1$，则 $q(h)=q(\eta)+1$，而 $q(\eta)$ 有界（$\eta<h$ 的最小性），矛盾。
- **P6 (L32).** $\Theta(V_\xi)<h$ 的等号排除补：预良序编码属于 $V_{\xi+m}$，对全部编码取“长度”的像已包含 $h$，于是 $V_{\xi+m}$ 的子集满射到 $h$。
- **P7 (L28).** “初等自嵌入”的一阶化（Sat 公式）和“极限基数”的定义引用可加一句脚注（项目其它文件已默认）。
- **P8 (L59).** “取 $Z$ 中临界点最小的 $t$”处可加“临界点是序数集，取最小无需选择”。

**FixedRanks / RightMap / OrbitCover**
- **P9 (RightMap L16；FixedRanks L16/L61).** 把 $R(k)+\omega\cdot3<L$ 的根据写明：$L$ 封闭 ⇒ $\xi+\omega<L$（No-Berkeley 的做法：$\xi+\omega$ 由有界秩集合的配对编码）；并引用“源高留出 $R(h)+\omega\cdot3$”的既定要求（RightMap L7）。
- **P10 (RightMap L29).** “$a(d(x))=k$、沿 $e$ 取像后同一答案”补一句：$a$ 是“最大封闭序数 $\le\cdot$”的序数可定义函数，封闭性对 $V_L$ 绝对（$L>d(x)+\omega$），故 $e(a)(d(x))$ 就是 $V_L$ 中最大封闭序数 $=k$。
- **P11 (RightMap L49/L53).** “由 $q(d(x))=d(x)$ 故 $q$ 固定 $k$”处补引 P10 的 $a(d(x))=k$（$k$ 是 $d(x)$ 以下最大封闭序数）。
- **P12 (RightMap L76–84).** 统一记号：说明定理 P 中的 $f$ 定义在 $h^m$ 上（元组取自 $h$），种子 $v=(d(x_i))$ 的值在 $e(f)$ 的域 $L^m$ 中；$W$ 是 $h^m$ 上沿 $e$ 由种子导出的超滤子（写出 $W=\{A\subseteq h^m:\text{种子}\in e(A)\}$ 一类定义）。否则“$h^m$”与 $x_i\in I_h=[h,H(h))$ 的表面域冲突会被误读为问题。
- **P13 (RightMap L120).** “同一张高处图固定全部 $z_i$”补一句链：$z_i\in C(z_m)$（由 L115–118 的 $z_i\in C(\Phi^m(h))$ 归并），固定某个 $z_m$ 即固定所有 $z_i$；并指出所需的短集逃逸仍用 LimitOrder 定理 M 的 $N$ 论证。
- **P14 (OrbitCover L59).** “按序枚举只用小于 $\delta$ 的位置”处补引 FixedRanks 引理 1（$\operatorname{otp}C(A)<\delta$，$A$ 为有限）。
- **P15 (OrbitCover L72).** “对每个起点选首个这样的定义代码”补一句：代码按序数编码良序，“首个”=最小序数，故由起点、$h,\delta$ 可定义，不是 AC。
- **P16 (OrbitCover L102).** “取 HOD 规范良序的首个”补引 HOD 的全局可定义良序（HOD 满足 ZFC）。
- **P17 (FixedTests L19).** BH(3) 用引理 3 时，补一句“把 $V_R$ 限制到引理 3 的高度段（$h$ 为 k 的角色），$p$ 固定 $h$ 与 $\rho_h(D)$”。
- **P18 (FixedTests L53).** “取首个有效标记组”同 P15 补最小说明，并标明标记的类良序来自 $\mathrm{Ord}^{<\omega}$ 的标准序数编码。

**SeparatorLimits**
- **P19 (L44).** BM 的“取首个标记组 $b_\xi$”应明确写出“按 BI 的标记顺序（高度、下界、元组长度、字典序）取最小”。这是 BM 唯一看起来像选择的步骤；**实际是可定义最小，非 AC**。不写清，读者会误以为 BM 用了选择原则。
- **P20 (L49).** “由 BH 后的闭包性质”补“FixedTests §4：任意 $C_b$ 的子集都可由序数标记固定”。
- **P21 (L56).** “由 $[x]_D,D,\eta,h$ 唯一确定”补：$[x]_D$ 是 $h\to V_h$ 函数模 $D$ 的等价类（属于由 $h\to V_h$ 函数集的商）；这一步需把 $\eta$ 加入 BL 的有限标记（补一句）。这也明确“[x]_D 满足 FixPar”的含义。
- **P22 (L78).** BN 的“反向包含直接来自 BH”补一行推导：若 $A=\{\xi<h:\varphi(\xi,\bar t,\vec\alpha)\}$，令 $R_0=\{(v,\xi):v\in V_h\ \wedge\ \xi<h\ \wedge\ \varphi(\xi,v,\vec\alpha)\}$，则 $R_0$ 只带序数参数（故序数可定义，BH(1) 给 FixPar），且 $R_0[\bar t]=A$。
- **P23 (L105).** “$\max(\eta,\nu)+\omega<h$”补“$h$ 封闭 ⇒ 对 $\xi<h$ 有 $\xi+\omega<h$（No-Berkeley §2）”；并明确 $\nu=\operatorname{cf}^V h<h$ 时 $\nu<h$，故 $\max(\eta,\nu)<h$。
- **P24 (L116).** §5 无需再改：正文已含 “$\mathcal W_h$ 采用 No-Berkeley §3 定义，要求 $h^h/D$ 良序” 及“若 $\mathcal W_h$ 被解释为所有超滤子必须另加假设”。建议只把“$D\in\mathcal W_h$”与“所以 $h^h/D$ 良序”之间的推断再加半句（$D$ 是含尾段的超滤子且在 $\mathcal W_h$ 中）。

### 4.3 第十四轮勘误的“下游落实”核查（只作记录，不重报缺口）

- 规范文本中仍出现的 $Q_i(\alpha)=j^{i+1}(\alpha)$ 字符串共 6 处，**全部**属于以下三类之一：否定/勘误句（`TestChain.md:120`、`STATUS.md:36`）、勘误横幅引用（`FixedHeightAudit.md:3`）、带撤回标记的历史正文（`TestChain.md:114`、`FixedHeightAudit.md:31`、`ReinhardtBridge.md:40`）。无未标注残留。
- `AdaptiveCover.md:106` 的旧审计注记标题已带“（第十四轮已撤回，保留历史）”，与 `TestChain.md:109` 一致；`README.md` 顶部 L7–13 已给撤回与正确读法，仅第 13 轮小节（L17–25）保留当初原始表述（作为历史正文）；若要在正文内再避免误读，建议给该节标题加“（第十四轮已撤回）”一类标记——**属排版建议，本次不改**。
- `README.md:11`、`STATUS.md:10` 已写 $\Gamma>h+\omega$ 且 $j(\Gamma)=\Gamma$，E 审计指出的“$h<\Gamma$ 未写”已补。
- FixedRanks/RightMap/OrbitCover 及 FixedTests/UniversalTrace/SeparatorLimits 中依赖“$Q_i$ 最终固定”的句子提到的都是同一第十四轮事实，没有再出现旧读法或旧缺口断言。

---

## 5. 建议是否需要向 Gemini 申请升级汇报给 GPT

**建议：不需要以“红灯预警”升级；建议把本报告作为“常规审计通过 + 小补丁清单”提交 Gemini 复核。**

理由：
1. 本报告没有发现上游地基的实质漏洞（§1、§4.1）。§2 红灯为 0 条。
2. 第 1、2、3 块审计中出现的只是表述补丁（P1–P24），可以在 Gemini 复核后作为文字修订入档；不影响任何主结论的真值。
3. `work/13` 的 BP 良序问题已在 `SeparatorLimits.md §5` 落实修补（L116），不需要再草拟新前置假设。
4. 本报告**未**证明 $\mathsf{ZF}(j)$ 一致或不一致；主线 $(CW_\alpha)$、8/9 轮分支等未决项仍然未决。
5. 若 Gemini 需要一个“可引用结论”，可引用以下三句话：
   - **（I-1）** AdaptiveCover §2 的 $h$ 存在性归谬在 ZF(j) 中成立（已证；只用纯集合语言的一阶定义 + 替代 + 序数最小/上确界，没有隐藏选择公理）。
   - **（I-2）** FixedRanks、RightMap、OrbitCover 中与固定性无关的量词次序/保序/反射余量/共同见证审查：逐条“无误”或“需小补丁”，无“实质缺口”。
   - **（I-3）** BH→BI→BJ→BK→BL→BM→BN→BO 在无选择 ZF 下成立；BM 的 $D$-极限粘合依赖“逐 $\xi$ 取最小标记组”的可定义选取（来自 BI 标记良序），不依赖选择公理；SeparatorLimits §5 的 $\mathcal W_h$ 良序假设边界已在正文写明。

---

## 附：本次审计未触及／未声称的边界

- 未重新验证第十四轮定理 T 的证明本身（只按已接受状态引用）；未重新审计 `work/13` 的 BP 推导细节（只核对修补落实）；未修改任何 canonical 文件。
- 未审计第八轮无界分支、第九轮可分割分支、$(CW_\alpha)$、BK/BF 候选的 $\mathcal B_*$ 分离集合存在性；也未对其作任何否定或确认。
- 本报告中的“无误”是就**所引用句子在当前上下文中的逻辑作用**而言，不等于对整篇文档（含未列出的步骤）的全部结论背书。
