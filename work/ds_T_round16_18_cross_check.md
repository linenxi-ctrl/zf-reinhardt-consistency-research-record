# 子任务 T：第 16–18 轮跨轮接口一致性、弃用清理与最小依赖骨架 v3

日期：2026-12-28  
执行：ds-t-cross（DeepSeek 侧翼子代理，T）  
唯一写入文件：`work/ds_T_round16_18_cross_check.md`  
依据：`work/23_deepseek_round3_tasks.md` §一 与 §二.T

> **边界声明**：本报告不证明 $\mathsf{ZF}(j)$ 不一致，也不证明其一致；不触碰第十九轮开放缺口（最小 HOD 基数 $\alpha>h$ 的两共尾度分支）；不写 Lean；未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 的任何文件。
>
> **skill 检查（开工前）**：已读 `<available_skills>` 全表。全部条目为 HOI4 模组工具链、DSH 自身、Office 文档、游戏逆向/建造、迷你主机视频流水线等；**没有与「集合论依赖图 / 跨轮记号审计 / 最小闭链」匹配的 skill**，故本任务未调用任何 skill（`office` 等不适用）。
>
> **与 Q、R、S 的交叉印证状态**：读取时 `work/ds_Q_round16_audit.md`、`work/ds_R_round17_audit.md`、`work/ds_S_round18_audit.md` **尚未落盘**（`work/` 下仅有 ds_A..ds_P）。因此本报告对三处共享承重点（a(·) 的封闭序数定位、$d,e$ 一致域、"h 封闭"的层次）作**独立判定**并给出行号（见 §2.3、§2.4、§2.6、§6），供主代理与 Q/S 结论对表；如不一致，以 canonical 原文行号为准。

---

## 0　结论速览

| 编号 | 核查项 | 判定 | 级别 |
|---|---|---|---|
| T-1 | $C(t)$ / $C^+(t)$ / $L_s$ 三者自洽、无越界 | 三者定义域与包含关系完全对得上；$L_s=C^+(s)\cap I$ 只是把 $C^+$ 截到 $I$ | 绿 |
| T-2 | $I$ vs $P$；$\mathcal W_h$ vs $\mathcal W^\infty$ | 自洽；$P=I\cap\rho_h[\mathcal W^\infty]$ 是外部 $V$ 的集合定义；第 18 轮的 $P$ 值性靠 ConeEscape §2 的整表稳定取得 | 绿 |
| T-3 | 高度门槛阶梯 $R(h)\to\tau\to\sigma\to T\to d\to e\to\Gamma$ | 阶梯是**两条**并行构造（ConeEscape §2 的 $\tau,\sigma$ 与 HighTableEscape §1 的 $T$），不构成单链但彼此可由"先加高度下界"相容拼接；$\Gamma$ 需按被固定对象的秩加大（黄灯 Y-2） | 绿（含 1 补丁） |
| T-4 | $d,e$ 共同低限制 $s$ 的**精确定义域** | **$s=d\restriction V_h=e\restriction V_h$，定义域恰为整个 $V_h$**；故 $e(i)=d(i)$ 对**所有** $i<h$、$e(B)=d(B)$ 对任意有限 $B\subset h$、$e(\xi)=d(\xi)$ 对 $\xi<\delta$ 均无条件成立（不含"只到某截段"的限制） | 绿（关键） |
| T-5 | "小族"（CofinalPrediction 理想 $\mathcal J$）vs "小集"（HighTableEscape 中 HOD 大小 $\le h$ 的 $I$ 子集）vs "短表"（$\operatorname{otp}<h$） | **从未混用**；HighTableEscape L5 有显式声明；三者关系已核实（短 $\Rightarrow$ 小；反之未必） | 绿 |
| T-6 | 第 18 轮对第 16–17 轮的取代/存活 | 可逐节划分：`CofinalPrediction` §5 第二支、§7 分岔被排除；`MarkedBounds` §3（$M$）、§4 失效为空；§6 短覆盖在高源族上被排除；其余存活 | 绿 |
| T-7 | 第 18 轮是否有反向依赖（循环） | **无环**：第 18 轮只引用存活的 §6(5)、§5 可数保留、§2 合并等；未引用任何被自己淘汰的分支前提 | 绿 |
| T-8 | 通往第 18 轮核心结论的最小依赖骨架 v3 | 核心闭链 **11 个主线/辅助节点 + 外部 No-Berkeley**（含第 16–18 轮的 6 篇，不含 `CofinalPrediction`）；**不需要**第 8–13 轮分支机器、第 15 轮、第 7 轮；唯一触点是 `FixedTests` §1–§2（第 12 轮），且原文同句给了可内联的替代证明 | 绿（见 §4.3） |
| T-9 | 记号碰撞（跨轮同名异物） | 有若干（$L_s$ / $L_s(y)$；$M$ / $\mathcal M$；$T$ 三义；$z$ 代码 vs 轨道；$s$ 低限制 vs $s\in I$；$D$ 锥 vs 超滤子）；**未发现已造成误用** | 黄（表述） |
| T-10 | $\mathrm{OD}(V_h)$ 的出处 | 该术语的明文定义在 `02_.../SeparatorLimits.md:60`（第 12 轮）与 `02_.../LocalProfileWidth.md:5`（第 15 轮）；第 17–18 轮只在**记号**上继承、未引用其定理 | 黄（建议补一行自足定义） |

**红/黄/绿判定**：**0 条红灯；6 条黄灯（Y-1..Y-6，均为表述/引用补丁，不触及推导）；主体为绿灯。** 本报告未发现跨轮接口层面能击穿第 18 轮结论的实质漏洞，也未发现第 18 轮与第 16–17 轮之间的命题互相矛盾。

> 唯一"较硬"的核查点是 T-4（一致域），它是 `NoMarkedBound` §2 的 $e(f_{B,\xi})(d(s))=d(x)$ 与 `HighTableEscape` §2 的 $e(f_i)(d(c))=d(g(i))$ 共同依赖的东西；本报告据原文判定为**成立**（详见 §2.4），与任务书"致命点 B/E"的问法相同。该判定的根据是 `AdaptiveCover.md:36` 的一行公式，而不是推断。

---

## 1　精确命题与量词

### 1.1　第 18 轮核心结论（逐条精确化）

（a）**低标记逃逸**（`NoMarkedBound.md:15-17`，式 (1)）。固定一对满足高度余量的图 $d,e$，令 $\Phi(x)=\rho_h(D_x)$，$D_x=\{A\subseteq h:d(x)\in e(A)\}$（`RightMap.md:21`）。对
$$L_s=C^+(s)\cap I\qquad(s\in I=[h,H(h)),\ H(h)=\operatorname{ran}\rho_h)$$
有
$$
\forall s\in I\ \exists N<\omega\ \forall x\in I\ \forall n\ge N\qquad \Phi^n(x)\notin L_s .
$$
量词读法（原文 `NoMarkedBound.md:18`）："$N$ 可以依赖 $s,\Phi$"；**$N$ 不依赖 $x$**。$C^+(s)=\bigcup_{B\in[h]^{<\omega}}\widehat C_B(\{s\})$（`SeedClosure.md:15`）是允许有限个低序数标记者，所以这里 $N$ 对"逐项任意添加不同有限标记"也一致。

（b）**最短无界列长度**（`NoMarkedBound.md:18-20` 引 `MarkedBounds.md:11` 的定义）：
$$
\mathfrak b=\omega .
$$
这里 $\mathfrak b$ 是 $P$ 上 $\le_*$-无界序列的最小序数长度，$P=I\cap\rho_h[\mathcal W^\infty]$（`RankCones.md:13`）。

（c）**单个超滤子解码整个下集**（`NoMarkedBound.md:26-31`）。存在只用 $h,\delta$ 定义的部分函数 $F$，使
$$
\forall s\in I\ \forall x\in L_s\qquad F(s,x,D_s)=D_x,\qquad D_x=\{A\subseteq h:d(x)\in e(A)\}.
$$

（d）**高源短表逃逸**（`HighTableEscape.md:45-49`，式 (2)）。在选两图**之前**先取定对所有 OD 满射表 $g:h\to I$ 的统一代码界 $T$（§1），再选 $d,e$；则
$$
\forall Y\in\mathrm{HOD}\ \Big(Y\subseteq I,\ |Y|^{\mathrm{HOD}}\le h\Big)\ \exists N<\omega\ \forall n\ge N\qquad \Phi^n[I]\cap Y=\varnothing .
$$
原文 `HighTableEscape.md:51`：$N$ 可依赖表（$Y$）和图，**对所有起点一致**。

（e）**解码恒等式**（`HighTableEscape.md:31`，式 (1)）：对每个 $g\in\mathcal G$（$h\to I$ 的 OD 函数）和其代码 $c<T$，在 $W_c=\{A\subseteq h:d(c)\in e(A)\}$ 下有
$$
D_{g(i)}=(f_i)_*W_c\qquad(i<h).
$$

（f）**最小 HOD 基数**（`HighTableEscape.md:63`）：$\mu=|P|^{\mathrm{HOD}}$，存在**最小** $\alpha\le\mu$，使"存在不能被 HOD 中大小至多 $h$ 的序数集覆盖的可数列"；此 $\alpha$ 是 $>h$ 的 HOD 基数，$\operatorname{cf}^V\alpha=\omega$，且 $\alpha$ 由 $\delta$ 一阶定义故 $j(\alpha)=\alpha$。原文另给：若 $\operatorname{cf}^{\mathrm{HOD}}\alpha>h$ 则 $\alpha$ 在 HOD 内正则（`HighTableEscape.md:65`）。

（g）**局部限制**（`HighTableEscape.md:73-74`，式 (3)）：对同一高源见证与每个 HOD 中 $|Y|^{\mathrm{HOD}}\le h$ 的 $Y\subseteq I$，
$$
\Phi\restriction Y\in\mathrm{OD}(V_\delta),\qquad \exists Z\in\mathrm{HOD}\ \big(\Phi[Y]\subseteq Z\subseteq I,\ |Z|^{\mathrm{HOD}}\le h\big).
$$

### 1.2　仍存活、且被第 18 轮引用的第 16–17 轮命题

（i）`MarkedBounds.md:88-95` 式 (5)（**无条件**等价式；它排在"附加条件"段之前）：
$$
f\in\mathrm{OD}(V_h)\iff \exists Y\in\mathrm{HOD}\ \big(Y\subseteq P,\ \operatorname{otp}Y<h,\ \operatorname{ran}f\subseteq Y\big).
$$
（ii）`CofinalPrediction.md:83-88` 可数保留定理（(4) 型）；`CofinalPrediction.md:35` 合并定理（$\mu$ 个一致 OD 小族之并小）。
（iii）`SeedClosure.md:25` 两个基本界：$h\subseteq K(u)$，$C^+(u)\hookrightarrow h$；`SeedClosure.md:23` 有限标记可取并（$\preceq^+$ 传递性的可用来源）。
（iv）`RankCones.md:17-23` 固定种子引理（$P\ne\varnothing$）；`RankCones.md:34-39` 乘积引理（$\preceq$ 的有限有向性，$t\in P$）。

---

## 2　跨轮记号与前提一致性总表（交付 1）

### 2.1　$C(t)$、$C^+(t)$、$L_s$

| 记号 | 定义处（逐字位置） | 定义域 | 内容 |
|---|---|---|---|
| $\mathcal P_B(A)$、$C_B(A)$ | `RightMap.md:33-40` | $A\subseteq I_h$ 有限非空，$B\subseteq h$ 有限 | $C_B(A)=\{y\in I_h:\forall p\in\mathcal P_B(A)\ p(y)=y\}$，$\mathcal P_B(A)$ 是 $V_R$ ($R=R(h)$) 上固定 $\delta,h,A,B$、$\operatorname{crit}<\delta$ 的初等自图 |
| $\widehat C_B(A)$，$\theta_B(A)$ | `RightMap.md:38` | 同上，值域放宽到 $y<H(h)$ | "使用相同的图但允许 $y<H(h)$"，$\theta_B(A)=\operatorname{otp}\widehat C_B(A)<\delta$ |
| $C(t)$ | `RightMap.md:36` 的 $B=\varnothing$、单参数省花括号 | $t\in I_h$ | $=C_\varnothing(\{t\})$（**不加低标记**）；`RankCones.md:29-32` 用它定义 $a\preceq t\iff a\in C(t)$ |
| $C^+(u)$ | `SeedClosure.md:15-16` | $u\in I_h$（允许 $u\in I_h$；写 $u' \in I_h\cap C^+(u)$ 见 L23） | $=\bigcup_{B\in[h]^{<\omega}}\widehat C_B(\{u\})\subseteq H(h)$ |
| $x\preceq^+ t$，$x\le_* t$ | `ConeEscape.md:158`；`CofinalPrediction.md:7` | $x,t$ 同属 $I$ | $\iff x\in C^+(t)$；`CofinalPrediction` 写 $x\le_*t$，`ConeEscape` 写 $\preceq^+$，**同一关系** |
| $L_s$ | `NoMarkedBound.md:9` | $s\in I$ | $=C^+(s)\cap I$ |

**核查结论（绿）**：

1. $C^+(t)\cap I=\bigcup_B C_B(\{t\})$，即 $C^+(t)$ 截到 $I$ 就是把 $\widehat C$ 换成 $C$，与 `RightMap` 的 $C_B$ 完全对齐。
2. $C(t)\subseteq C^+(t)$（取 $B=\varnothing$），故 $\preceq\ \subseteq\ \preceq^+$。这解释了 `RankCones.md:32` 的"若 $a\preceq t$ … 对同一张 $e$ 有 $K(a)\subseteq K(t)$"与 `SeedClosure.md:23` 的 $C^+(u)\subseteq C^+(u')$ 型单调性两套陈述不冲突：一套是 $B=\varnothing$ 的粗关系，一套是取并后的细关系。
3. 传递性：$\preceq^+$ 的传递性来源是"有限标记取并"（`SeedClosure.md:23`；`ConeEscape.md:158` "有限标记取并给出传递性"）。`NoMarkedBound.md:56` 用"合并低标记就会有 $z_N\in L_s$"，用的正是这一条。
4. $C^+(t)$ 可含 $<h$ 的点（因为 $\widehat C$），但 $L_s$ 明确截到 $I$；`NoMarkedBound` 的所有量词都是 $I$，无法外越。
5. **注**：`ConeEscape.md:37-42` 另用了 $\mathcal P^\tau_B(t)$、$c$、$\theta$ —— 那是 **$V_\tau$ 上**（$\tau>R+\omega$，且多加了 $\tau,\vec m,R$ 参数）的同一族的"加强版"，其不动点集更小，故 $\theta$ 不大于 $\widehat C_B$ 的序型；这是**加强**而非冲突（现 $\mathcal P_B(A)\subseteq$ 限制回 $V_R$ 的 $\mathcal P^\tau_B(t)$）。

### 2.2　$I$ vs $P$；$\mathcal W_h$ vs $\mathcal W^\infty$

| 记号 | 定义 | 出处 | 核查 |
|---|---|---|---|
| $I=I_h$ | $[h,H(h))$，$H(s)=\operatorname{ran}\rho_s$ | `RightMap.md:11-14` | 自洽；$H(h)>h$ 由 `RightMap.md:113`（$D_h$ 存在且秩 $\ge h$），故 $h\in I$（`CofinalPrediction.md:109` 用它） |
| $\mathcal W_h$ | No-Berkeley 定义：$D$ 是 $h$ 上超滤子且 $h^h/D$ 良序 | `Fibre.md:5`、`RightMap.md` 全篇 | 未在本报告重证（上游） |
| $\mathcal W^\infty$ | $\{D\in\mathcal W_h:\forall\eta\in\mathrm{Ord}\ \eta^h/D\ \text{良序}\}$ | `RankCones.md:11-15` | **明确是外部 $V$ 的集合定义**（L15），不做 $V_R$ 正确性假设 |
| $P$ | $I\cap\rho_h[\mathcal W^\infty]$ | `RankCones.md:13` | $P\subseteq I$；$P\ne\varnothing$（`RankCones.md:23` 末句） |

**核查结论（绿）**：

1. 第 16 轮的 $K(u)=\{z<L:v(z)\in C^+(u)\}$（`SeedClosure.md:16`）里，$v(z)=\rho_h(U_z)$ 对**所有** $z<L$ 有定义（`SeedClosure.md:11-13` "即使 $z<h$，求值仍给出商良序"），与 $P$ 的"每张图都要有全部序数值良序商"是两件事：$K(u)$ 只用**逐点**的秩，$P$ 用**整族**良序条件。第 18 轮的 $z_n=\Phi^n(h)$ 落在 $P$ 里是 `ConeEscape §2` 的**额外**保证（见下），不是 $K$ 的直接推论。
2. **$P$ 值性的来源**：`ConeEscape.md:33` 取 $\sigma> b,H(k)$、同时稳定整表 $\langle U^e_\xi:\xi<\sigma\rangle$，再用"商良序"的逐 $\eta$ 验证 → $\sigma$ 以下每个种子都给 $\mathcal W^\infty$ 成员；又 $d(t)<H(k)<\sigma$ 对所有 $t\in I$，故 $\Phi[I]\subseteq P$；原递归 $b_n<\sigma$ 同理由配对封闭得到。`HighTableEscape.md:15` 明确沿用（"还可按……整表版本预先稳定所需的种子区间，使 $\Phi[I]\subseteq P$"）。
3. **$\Phi$ 的两种口径不矛盾**：`ConeEscape.md:9` 把 $\mathcal M$ 定义为"值域包含于 $P$ 的 $\Phi$"（子类），`ConeEscape.md:72` 的"可用"要求 $\Phi\in\mathcal M$。所以"可用对"自动给 $\Phi[I]\subseteq P$ —— `NoMarkedBound.md:18` 的"见证为可用对时 $z_n\in P$"由此成立。

### 2.3　高度门槛阶梯（逐符号、逐出处）

> 阶梯不是一根线：$\tau,\sigma$ 出自 `ConeEscape §2`（针对**一条** OD 规则 $G$），$T$ 出自 `HighTableEscape §1`（针对**所有** OD 满射表）。两者可以拼接，因为 $\tau,\sigma,T$ 都是 $h,\delta$-定义的高度下界，可以在选 $d,e$ 前依次施加（`HighTableEscape.md:90`）。

| 符号 | 出处（行） | 含义 | 与其他符号的关系 |
|---|---|---|---|
| $\delta$ | `AdaptiveCover.md:5` | $\sup_i j^i(\operatorname{crit}(j))$，$j(\delta)=\delta$ | 一切"$<\delta$"界的基准 |
| $h$ | `AdaptiveCover.md:30` | 使合格图的 $q(h)$ 无界的最小序数；$h>\delta$，**$h$ 封闭**（L32），且 $\Theta(V_\xi)<h$（$\xi<h$） | $\operatorname{cf}^Vh>\omega$（`CofinalPrediction.md:73` 用） |
| $H(s)$ | `RightMap.md:11` | $\operatorname{ran}\rho_s$，序数，$H\ge s$ | $I_s=[s,H(s))$ |
| $R(s)$ | `RightMap.md:13` | $\max\{s,H(s)\}+\omega\cdot4$；$R=R(h)$ | 全部 $V_R$ 依时性计算的高度 |
| $s$ | `AdaptiveCover.md:36` | **$s=d\restriction V_h=e\restriction V_h$**（有无界外移延伸的限制） | 见 §2.4 |
| $k=d(h)$，$L=e(h)$ | `AdaptiveCover.md:36` | $h<k<L$，$k,L$ 封闭 | $d$ 把 $I_h$ 映入 $[k,H(k))$；$d(R(h))=R(k)$、$R(k)+\omega\cdot3<L$（`RightMap.md:16`） |
| $a(y)$ | `RightMap.md:25-27` | 不大于 $y$ 的最大封闭序数；$a(d(x))=k$（$x\in I_h$） | 第 17 轮 `NoMarkedBound.md:33-35` 用它建 $f_{B,\xi}$ |
| $\tau$ | `ConeEscape.md:26` | 反射高度，$\tau>R+\omega$，$G$ 在 $V_\tau$ 唯一可定义且计算正确 | 与 $T$ 互不包含，可同时要求更大 |
| $z$（代码） | `ConeEscape.md:26` | 编码 $\tau,\vec m,R$，$z>H(h)$ | 与轨道 $z_n$ 同名异物（见 §2.6） |
| $b$（种子） | `ConeEscape.md:28` | $b=\pi(k,d(z))$ | 需 $d(z)<L$（由 $z<\tau$ 与 $d(\cdot)<d(\tau)<L$） |
| $\sigma$ | `ConeEscape.md:33` | $>b,H(k)$ 的无限初始序数，整表 $\langle U^e_\xi:\xi<\sigma\rangle$ 被同时固定 | "配对封闭" ⇒ 原递归 $b_n<\sigma$ |
| $G$（规则） | `ConeEscape.md:11` | $G(x,v)$，$x\in I$，$v\in V_h$，输出序数 | 与 `HighTableEscape` 的 $\mathcal G$ 不同（后者是满射表族） |
| $T$ | `HighTableEscape.md:13` | 所有 OD 满射表 $g:h\to I$ 的"首代码"及其解码计算的共同序数界；$T>R(h)+\omega$ 并留余量 | "$d$ 源高于 $T+\omega$"；"$L=e(h)>d(T)+\omega$"（L15） |
| $\Gamma$ | `TestChain.md:116-122`、`STATUS.md:81-84` | $j(\Gamma)=\Gamma$、$\Gamma>h+\omega$ 的 $j$-不动点；$Q_i=j^i(j\restriction V_\Gamma)$ | 尾序列最小反例给 $\forall\alpha<\Gamma\exists N\forall i\ge N\ Q_i(\alpha)=\alpha$；**需按被固定对象的秩加大**（见 Y-2） |

**核查结论**：

- 阶梯上各不等式彼此相容：$R(h)<\tau$、$R(h)<T$、$k<L<\ldots$；`RightMap.md:16` 的 $R(k)+\omega\cdot3<L$ 由 `HighTableEscape.md:15` 的"**并满足右秩函数篇的高度要求**"一句显式补上（该句是必需的；见 Y-1）。
- **$\Gamma$ 的位置**：$Q_i$ 的逐点固定性只对 $\alpha<\Gamma$ 有效。第 18 轮要固定的对象包括 $g$（秩 $\approx H(h)+O(1)$）、$W_c$（$\le h+2$）、$h,\delta$、递归序列——故需 $\Gamma>H(h)+\omega$ 这类更高的不动点。`HighTableEscape.md:37` 只写"充分晚且足够高的 $Q_i$"，未写出 $\Gamma$ 下界；由于 `TestChain` 的定理对**任意** $j$-不动 $\Gamma$ 成立，取足够大即可，**不构成漏洞**，但应补一句（Y-2）。

### 2.4　$d,e$ 共同低限制 $s$ 的精确定义域（含"致命点 B/E"的判定）

**逐字依据**：
- `AdaptiveCover.md:36`：$d\restriction V_h=e\restriction V_h=s,\qquad h<k=d(h)<L=e(h).$
- `AdaptiveCover.md:38`："两张图的域无需相同。"
- `RightMap.md:5`："它们固定 $\delta$，**在 $V_h$ 上相同**，且把 $V_h$ 映入自身。"
- `AdaptiveCover.md:72`："任选 $\zeta<L$，从 $b_0=\pi(k,\zeta)$ 开始，照第 3 节递归。"（$\zeta$ 任意，故 $d(z)$ 作为第二坐标合法）

**判定**：

1. **定义域恰为 $V_h$**（全体秩 $<h$ 的集合），不是"$$\delta$ 以下"也不是"某个低于 $h$ 的截段"。
2. 由此 **无条件** 得到：
   - $e(i)=d(i)$ 对**所有** $i<h$（因为 $i\in V_h$ 对序数 $i<h$ 成立）；
   - $e(B)=d(B)$ 对**任意有限** $B\subset h$（$B\in V_h$：$h$ 是极限序数，有限集的秩 $<\max B+1<h$）；
   - $e(\xi)=d(\xi)$ 对 $\xi<\delta$（$\delta<h$）；$e(\delta)=d(\delta)=\delta$（`RightMap.md:5` "固定 $\delta$"）；
   - 以及在 `SeedClosure`/`ConeEscape` 中反复用的 $e\restriction V_h=d\restriction V_h$ 对**任意** $V_h$ 元素（不只是序数）成立。
3. 因此：
   - `NoMarkedBound.md:35` 的 "$a(d(s))=k$，且 $e(B)=d(B)$、$e(\xi)=d(\xi)$，得到 $e(f_{B,\xi})(d(s))=d(x)$" —— **前提成立**（$a(d(s))=k$ 来自 `RightMap.md:25-27`；$\xi<\delta$ 来自 `RightMap.md:38-40`）。核查 $e(f_{B,\xi})(d(s))=d(x)$ 的机制：$f_{B,\xi}$ 的公式只用 $B,\xi,\delta$（"按同一公式在 $R(r)$ 计算"），在 $d(s)$ 处因 $a(d(s))=k$、$e(B)=d(B)=d[B]$、$e(\xi)=d(\xi)$，$e(f)$ 在 $d(s)$ 处算的是 $\widehat C^k_{d(B)}(\{d(s)\})$ 的第 $d(\xi)$ 项，而 $\widehat C^k_{d(B)}(\{d(s)\})=d(\widehat C^h_B(\{s\}))$（$d$ 的初等性，$s\in I_h$），第 $\xi$ 项为 $x$，故结果为 $d(x)$。**"致命点 B"判为无漏洞。**
   - `HighTableEscape.md:26-27` 的 "$e(i)=d(i)$，且 $d(g(i))<H(k)<L$，$e(f_i)(d(c))=d(g)(d(i))=d(g(i))$" —— **前提成立**；这里用的是 $i<h**（所有** $i<h$，正好落在 $V_h$ 内），**"致命点 E"判为无漏洞**。
4. **历史遗留的较弱接口**：`TestChain.md:78` 只写 $d(\delta)=e(\delta)=\delta$、$d\restriction\delta=e\restriction\delta$（第 2 轮）。第 3 轮的 `AdaptiveCover §2:36` 已加强到 $V_h$。第 16–18 轮一律用第 3 轮版本；这不冲突，但建议在 `Readme`/接手指南里注明"跨轮一律以 `AdaptiveCover:36` 为准"。

### 2.5　"小族" vs "小集" vs "短表"

| 名称 | 定义 | 出处 | 对象 | 关系 |
|---|---|---|---|---|
| **小族** | $B\subseteq\mathcal X$ 小 $\iff\exists$ 一个 OD 规则 $G$，$\forall b\in B\ \forall x\in D\ \exists t\in D\ (x\le_*t\land f_b(t)\in L_G(t))$ | `CofinalPrediction.md:26-31` | $\mathcal X$ 的子集（$\mathcal X$ = 可用记录全族） | 与"大小"无关；$\mathcal X\notin\mathcal J$（L31） |
| **短表** | $Y\in\mathrm{HOD}$，$Y\subseteq P$，$\operatorname{otp}Y<h$ | `MarkedBounds.md:88-95` | 序数集 | "短"= 序型 $<h$ |
| **小集** | $Y\in\mathrm{HOD}$，$Y\subseteq I$，$|Y|^{\mathrm{HOD}}\le h$ | `HighTableEscape.md:5`（**显式声明**："下文'小集'指 HOD 中基数至多 $h$ 的 $I$ 的子集，和共尾预测理想中的小族是两个概念"） | $I$ 的子集 | "小"= HOD 基数 $\le h$ |

**核查结论（绿）**：

1. **从未混用**：全文检索三份文件（`CofinalPrediction`、`MarkedBounds`、`HighTableEscape`）后，"小族"只出现在 $\mathcal X$ 的记录子族语境（`CofinalPrediction` §§1–3、`MarkedBounds` §3/§6 引合并定理处），"小集"只出现在 $I$ 子集语境（`HighTableEscape` §§1、3、5、6）。
2. 三者关系：短 $\Rightarrow$ 小（$\operatorname{otp}Y<h\Rightarrow|Y|^{\mathrm{HOD}}=\operatorname{otp}Y\le h$）；反之不成立（$|Y|^{\mathrm{HOD}}=h$ 时 $\operatorname{otp}Y=h\not<h$）。**第 18 轮的两条结论刚好把两个方向都用对了**：
   - `HighTableEscape.md:55` 用 (2)（"不落入任何 HOD 大小 $\le h$ 的集合"）去排除 $\mathrm{OD}(V_h)$；这一步只需"若 $f\in\mathrm{OD}(V_h)$ 则存在**短**（故**小**）的 $Y$ 覆盖",与 (5) 的方向一致，没有把"小"当"短"。
   - `HighTableEscape.md:43` 的 $Y^\downarrow=\bigcup_{y\in Y}(C^+(y)\cap I)$ 的"大小至多 $h$"用的是 $C^+(y)\hookrightarrow h$（`SeedClosure.md:25`）与 $h$ 的乘法，而不是 $\operatorname{otp}$ 界；此处也不涉"短"。
3. 第三层"$\operatorname{otp}(T\cap z)\ge h$"型（`SeedClosure.md:88`）是 $K_n$ 的**外**度量，与上两者都不同，且未被第 18 轮引用。

### 2.6　其余易混前提的核查

| 点 | 结论 | 依据 |
|---|---|---|
| "$h$ 封闭"的层次 | `SeedClosure.md:27` 用"从 $\mathcal P(\mathcal P(\beta))$ 的子集可满射到 $h$"$\Rightarrow$ 矛盾，正是 `AdaptiveCover.md:32` 的封闭性（"若有某个 $V_\xi$ 的子集满射到 $h$，$\xi<h$ …违反 Hartogs 界"）；$\beta<h\Rightarrow\mathcal P(\mathcal P(\beta))\in V_h$ 需要 $h$ 是极限 | 一致 |
| $h$ 下无 $\omega$ 共尾串 | `CofinalPrediction.md:73` 明写"因 $\operatorname{cf}^Vh>\omega$，可数多个代码有共同严格上界"；其来源是 $h$ 封闭（可数序列的秩 $<h$） | 一致 |
| $\Theta(V_\xi)<h$（$\xi<h$） | `AdaptiveCover.md:32`；`HighTableEscape` §6 未用此条（它用 $\Theta(X_r)<\delta$） | 一致 |
| $a(\cdot)$ 与"封闭序数" | `RightMap.md:25` 明确"$H(k)$ 严格低于 $k$ 以上首个封闭序数"$\Rightarrow a(d(x))=k$ 对 $x\in I_h$。第 17 轮 `NoMarkedBound.md:35` 与第 18 轮 `HighTableEscape.md` 都只用这一条 | 一致（证明责任在 `RightMap §1`，见 §6 备注） |
| $d$ 把 $I_h$ 映入 $[k,H(k))$ | `RightMap.md:23`（"$k\le d(x)<H(k)<L$"）；`HighTableEscape.md:25-26` 用 $d(g(i))<H(k)<L$ | 一致 |
| $\mathcal A_t$（局部固定参数） | `ConeEscape.md:124-127` 定义（$A\in V_R$，存在有限 $B\subset h$ 使所有 $p\in\mathcal P_B(\{t\})$ 固定 $A$）；`CofinalPrediction.md:20` 沿用并给单调性 | 一致 |
| $\mathrm{OD}(V_h)$ | 明文定义在 `SeparatorLimits.md:60`（"$\mathrm{OD}(V_h)$ 在本文表示允许任意有限个 $V_h$ 元素作参数"）与 `LocalProfileWidth.md:5`；`MarkedBounds.md:90,97`、`HighTableEscape.md:55,73,86` 直接使用 | **记号继承**，Y-5 |
| $\Phi^n$ | 都是 $\Phi$ 的 $n$ 次迭代（$n<\omega$）；`RightMap.md:116`、`NoMarkedBound.md:15`、`HighTableEscape.md:48` 一致 | 一致 |
| "$\Phi\in\mathcal M$ 是否自动 $\Phi[I]\subseteq P$" | 是（$\mathcal M$ 的定义就是值域 $\subseteq P$，`ConeEscape.md:9`）；但**任意**一对图给的 $\Phi$ 未必如此，`ConeEscape §2` 是额外构造 | 一致 |

### 2.7　记号碰撞登记（跨轮同名异物；**未发现已造成误用**，建议后续统一）

| 记号 | 含义 A | 含义 B（及 C） | 出处 |
|---|---|---|---|
| $L_s$ | $C^+(s)\cap I$ | 第 8–12 轮：$L_s(y)$ = 短候选表 | `NoMarkedBound.md:9` vs `BoundedProfiles`/`MatchedSuccessors`/`LeastWidth` |
| $L$ | $e(h)$ | 第 12 轮 $L_s(y)$ 的 L；`LeastWidth` 的 $L(s)$ | 多处 |
| $M$ | $V_{e(R)}$（`SeedClosure.md:33`） | 记录族 $M$（`MarkedBounds.md:48`，现为 $\varnothing$）；$\mathcal M$ = 可用函数类（`ConeEscape.md:9`）；$M(\eta)$（`FixedRanks.md:75`） | 四义 |
| $T$ | `HighTableEscape.md:13` 的代码界 | `FixedRanks.md:76` 的 $T(\alpha,\beta)$；`SeedClosure.md:43` 的 $T(\vec i)$；`CofinalPrediction.md:81` 的检验关系 $T(r,b)$ | 四义 |
| $z$ | 代码（`SeedClosure.md:140`、`ConeEscape.md:26`） | 轨道 $z_n=\Phi^n(h)$（`RightMap.md:113`、`NoMarkedBound.md:11`、`HighTableEscape.md:37`） | 两义 |
| $s$ | 共同低限制（`AdaptiveCover.md:36`） | $s\in I$ 的任意"上界候选"（`NoMarkedBound.md:9`），以及 $s$ 为有界判据参数（`CofinalPrediction.md:67`） | 两义（**注意 `NoMarkedBound` 里 $s$ 不是限制**） |
| $D$ | 超滤子（`RankCones.md:34`、`RightMap.md:21` 的 $D_x$） | 锥 $D=\{t\in P:a\le_*t\}$（`CofinalPrediction.md:13`） | 两义 |
| $b$ | 记录（`CofinalPrediction.md:18`、`MarkedBounds.md:46`） | 种子（`SeedClosure.md:109`、`ConeEscape.md:28`）；输入（`HighTableEscape.md:25` 的 $b<h$） | 三义 |
| $\alpha$ | 第 18 轮最小 HOD 基数（`HighTableEscape.md:63`） | `MarkedBounds.md:29` 的序数变量；`CofinalPrediction` 中 $\alpha$ 未用 | 两义 |
| $\sigma$ | `ConeEscape.md:33` 整表稳定界 | `TraceLimits`/旧文件中的别的参数 | 两义 |
| $\mu$ | $|P|^{\mathrm{HOD}}$ | `SeedGap.md:66` 的 $\mu(b)$；`FixedRanks.md:40` 的 $\mu_m$ | 三义 |
| $C$（大写） | $C_B(A)$、$C(t)$ | `FixedTests` 的 $C_b$；`ConeEscape.md:40` 的 $C$（$\mathcal P^\tau_B(t)$ 的不动点集） | 多义（同一文件 `ConeEscape` 内 $C$ 与 $C^+$ 不同层） |
| $G$ | 规则（`ConeEscape.md:11`、`HighTableEscape` §4） | $\mathcal G$ = 满射表族（`HighTableEscape.md:9`） | 两者不同但字母近；不冲突 |

建议：不改正文含义，只在接手/总表里放这张"碰撞表"（或给第 18 轮记号加前缀 $L^{(\mathrm{low})}_s$ 等）。**这些都不影响推理**。

---

## 3　第 18 轮对第 16–17 轮的取代与存活（交付 2）

### 3.1　逐节清单

符号：**活** = 命题仍有效且未被削弱；**并** = 仍真但被更强结论吞并（可作注）；**室** = 条件分支变空/失效（仍可读，但已无内容）；**故** = 作为目标/充分条件已过时（命题仍真）；**代** = 被第 18 轮取代/否决。

| 文件 / 节 | 状态 | 依据（逐字） |
|---|---|---|
| `CofinalPrediction` §1（$D,\mu,\lambda,\mathcal X,\mathcal J$ 定义；$\mathcal X\notin\mathcal J$） | 活 | `CofinalPrediction.md:9-31`；第 18 轮不涉 |
| §2 合并定理（$\mu$ 个一致小族并小） | 活 | L35；`MarkedBounds.md:59` 曾用 |
| §3 每个足够高状态有 $\ge\lambda$ 多正分支（(2)） | 活 | L50-61；未被第 18 轮引用，但未被否 |
| §4 有界判据 (3) | 活 | L67-77 |
| §5 可数保留定理 (4) | 活（文档明说"对一般有界样本的证明不变"） | L3 顶注、L79-92 |
| §5 "对原问题的二分"第 2 支（"存在这样的上界"） | **代**（对真实父秩历史被排除） | L3："已排除 §5 中真实父秩历史有共同上界的情形"；`NoMarkedBound.md:60-65` |
| §5 末段的条件推论"若所有可数 $P$ 序列都有上界，第二种情况必发生" | 故（其反题成真：$\mathfrak b=\omega$ 给出无界可数列） | `NoMarkedBound.md:18-20` |
| §6 任意有限样本 vs 真实可数样本 | 活 | L101-105 |
| §7 $\ell_\Phi$ 的定义、单调性、$\ell_\Phi(\Phi(t))\ge\ell_\Phi(t)+1$ | 活 | L109 |
| §7 分岔"某 $t$ 使 $\ell_\Phi(t)=\omega$ / 否则..." 的第一支 | **代**（第 18 轮证明 $\ell$ 只取有限值） | L3："并证明 §7 的分层函数只取有限值"；`NoMarkedBound.md:67` |
| §7 末句"仍未证明所有轨道落在哪一侧" | 过时 | `NoMarkedBound.md:15-22` |
| `MarkedBounds` §1（$\mathfrak b$ 存在/正则/$j(\mathfrak b)=\mathfrak b$/三分；$\mathfrak b\le\mathfrak b_{\rm H}$） | 活（但三分只剩第一支） | L11-25；`NoMarkedBound.md:18-20` 给 $\mathfrak b=\omega$ |
| §2 三条充分条件 | 故（均已成立，不再需要） | L36-42 |
| §3 $M$、二分（"若 $M$ 小"/"若 $M$ 正"） | **室**（$M=\varnothing$，第一支恒真，第二支空） | L3 顶注："§3 中的 $M$ 为空"；`NoMarkedBound.md:65` |
| §3 框 $\delta\le\operatorname{otp}Y_{s,\gamma}<h$ | 室（随 §3 第二支空） | L61-65 |
| §4 有界分支的额外必要条件 | 室（无有界分支） | L69-80 |
| §5 "若 $\mathfrak b>\omega$ …；若 $\mathfrak b=\omega$，只得到某条 $P$ 序列无界，仍须判定能否由同一对图的真实轨道见证" | 前半故；后半**被回答**（无界列由真实轨道给出，`NoMarkedBound.md:18`） | L84 |
| §6 式 (5) 低参数覆盖等价式（无条件） | **活**（`HighTableEscape.md:55` 引用） | L88-95 |
| §6 附加条件 + 两可能（[a] / [b]） | [b] 在高源族上**代**；[a] 在高源族上实现 | `HighTableEscape.md:92`；`MarkedBounds.md:3` |
| `ConeEscape` §1 (1)（上锥逃逸） | 活 | L13-19 |
| §2 整表固定种子（$\Phi[I]\subseteq P$） | 活（第 18 轮前提） | L26-33 |
| §§3–4 | 活 | |
| §5 固定锥底（首码法） | 活（"可用"定义被第 18 轮引用） | L72 |
| §§6、8 大分叉与保留定理 | 活 | |
| §7 普通上锥可数交为空 | **并**（被 `NoMarkedBound §1` 严格加强：从"从 $h$ 的轨道 + 无标记"到"所有 $x$、任意 $s$、带低标记"） | L110-114 vs `NoMarkedBound.md:15` |
| §9 $\preceq^+$、前缀+超滤子样本保留 | 活 | L158-168 |
| `SeedClosure` §§1–8 | 全部活（未被第 18 轮否定） | 第 18 轮用 §1；§6 的两个"存在断言"仍为缺口登记（L119-121） |
| `SeedClosure` §6 的未证存在断言 | 仍开（未被第 18 轮解决） | L119-121 |
| `RankCones` §§1–3 | 活 | 第 18 轮用 §1、§2 |
| `RankCones` §4–§6 | 活（第 18 轮不引用） | L65-117 |

### 3.2　第 18 轮是否反向依赖了被自己淘汰的命题（循环依赖检查）

**结论：无环。** 逐条核对第 18 轮两篇的每一处上游引用，均已落在上述"活"清单内：

| 第 18 轮引用 | 引用的命题 | 状态 |
|---|---|---|
| `NoMarkedBound.md:3` 表头 | `MarkedBounds`（"低标记上界问题"） | 用其 §1 的 $\mathfrak b$ 定义（活） |
| `NoMarkedBound.md:18` | `MarkedBounds §1` 最短无界列长度 | 活 |
| `NoMarkedBound.md:35` | `RightMap §3`（定理 P 的求值）、`RightMap §1`（$a(d(x))=k$） | 活 |
| `NoMarkedBound.md:40`（"由定理 P 证明中的求值等式"） | `RightMap §3` | 活 |
| `NoMarkedBound.md:50` | `FixedTests §1`（BH）；同句给"更直接"的反射+$Q_i$ 替代 | 活 / 可内联 |
| `NoMarkedBound.md:56` | `RightMap §5`（$z_i\le\Phi^i(x)$、$z_i\in C(\Phi^i(x))$） | 活 |
| `NoMarkedBound.md:60-63` | `RightMap §4`（$w_n\in C(u_{n+1})$ 等） | 活 |
| `NoMarkedBound.md:65` | `MarkedBounds §3` —— 但只是**陈述其结论**"$M$ 为空" | 不是前提 |
| `HighTableEscape.md:37` | `RightMap §5`（全交为空） | 活 |
| `HighTableEscape.md:43` | `SeedClosure §1` | 活 |
| `HighTableEscape.md:55` | `MarkedBounds §6` 式 (5) | **活**（无条件式） |
| `HighTableEscape.md:82` | `FixedTests §2` 计数事实；同句给 $Q_j$ 的替代证明 | 活 / 可内联 |
| `HighTableEscape.md:90-92` | `ConeEscape`、`CofinalPrediction`、`MarkedBounds §6`——均为"向前衔接"的**计划**，且所引部分（§2、§5 可数保留）都是活的部分 | 活 |
| `HighTableEscape.md:15` | `ConeEscape §2` | 活 |

**未出现**：对 `CofinalPrediction §5` 第 2 支、`MarkedBounds §3` 的 $M$ 非空支、`MarkedBounds §6` 的 [b] 任何"作为前提"的使用。→ **无循环**。

### 3.3　第 18 轮自身内部是否自证自（二次检查）

- `HighTableEscape §3` 的 (2) 用 `RightMap §5`，不用 (1)；`§2` 的 (1) 用 $d,e$ 一致与 $a$-定位（§2.4），不用 (2)。**互不依赖**。
- `§4` 的 $\mathrm{OD}(V_h)$ 排除用 `MarkedBounds §6(5)`（独立）+ (2)。
- `§5` 的 $\alpha$ 用 (2)/(§4)。
- `§6` 的 (3) 只用 §2 的解码与 $Q_j$/计数事实，不用 (2)。
→ 无自循环，无"用结论证前提"。

---

## 4　最小依赖骨架 v3（交付 3）

### 4.1　七篇新文件的"节点 → 上游"清单（按正文实际引用，非表头）

| ID | 位置（行） | 结果简称 | 上游 | 是否进核心 |
|---|---|---|---|---|
| SC-1 | `SeedClosure` §1 (7–29) | $C^+,K$ 定义；(1)；两个基本界 $h\subseteq K(u)$、$C^+(u)\hookrightarrow h$；标记可并 | RightMap §2、FixedRanks 引理 1、AdaptiveCover §2 | **是** |
| SC-2 | §2 (31–64) | 关键封闭性（含短表版 (2)） | SeedClosure §1、RightMap §2、Marginal G（有限元组）、$h$ 封闭、$e(\eta)<h$ | 否 |
| SC-3 | §3 (66–90) | (3) $b_n\in K_n$、$K_n\subsetneq K_{n+1}$、未来右秩纤维；(4) $\operatorname{otp}\ge h$ | 同上 + 定理 O/P | 否 |
| SC-4 | §4 (92–105) | (5) 最小临界点同时移动未来 $d(u_i)$ | SC-1..3、FixedRanks 引理 1、$R(k)+\omega<L$ | 否 |
| SC-5 | §5 (107–115) | (6) $J_b\cap K_n=\epsilon_b[C^+(u_n)\cap o(D)]$ | SC-1、Marginal G、定理 P | 否 |
| SC-6 | §6 (117–121) | 充分条件 + 两个未证存在断言 | — | 否（缺口登记） |
| SC-7 | §7 (123–144) | (7) 固定一张 $d$ 在 $d[I_h]$ 上对角逃避任意 OD $G$ | AdaptiveCover §2、§4（任意第二坐标）、\(§3\) | 否 |
| SC-8 | §8 (146–164) | 多张 $d_j$ 共用一列；$[h,k)$ 不可整体并入低种子 | SC-1、SC-2、AdaptiveCover §2 | 否 |
| RC-1 | `RankCones` §1 (7–23) | $\mathcal W^\infty$、$P$、固定种子引理（$P\ne\varnothing$） | AdaptiveCover §2、$e(h)$ 无界延伸、认列引 $e(i)(=d(i))$… | **是** |
| RC-2 | §2 (25–53) | 乘积引理 $D\otimes W$；$\preceq$ 预序；(1) 共同上界；$t\in P$ | $D\in\mathcal W^\infty$、Marginal G | **是** |
| RC-3 | §3 (55–63) | 上锥无界；$|S\cap\uparrow a|=|S|$；$|P|\ge h$ | Fibre 定理 D | 否（仅 $\mu\ge\lambda$ 用） |
| RC-4 | §4 (65–90) | 上锥定理 (2) | SC-1–2、定理 O | 否 |
| RC-5 | §5 (92–107) | 逐步重选外图的对局 | RC-3–4、定理 O/P | 否 |
| RC-6 | §6 (109–117) | $B_{s,G}$ 不共尾；缺口 $t\in K(t)$ | — | 否 |
| CE-1 | `ConeEscape` §1 (7–22) | (1) 定理；$\mathcal M$ 定义 | RC、RightMap | 仅记号 |
| CE-2 | §2 (24–33) | $\tau,z,d,e,b,\sigma$ 构造；$\Phi[I]\subseteq P$、$a\in P$ | AdaptiveCover §2、RankCones §1、§2 的"有界性证明" | **是** |
| CE-3 | §3 (35–60) | §3 的 $\theta<\operatorname{crit}(p)$（式 (2)） | RC、RightMap、FixedRanks | 否 |
| CE-4 | §4 (62–66) | 读入当前秩与低参数 | CE-3、$h$ 封闭、定理 O | 否 |
| CE-5 | §5 (70–80) | 存在固定锥底（首码法）；"可用"定义 | CE-1–4、Branching §1 | 否（定义被用） |
| CE-6 | §6 (82–106) | 有限问答后大分叉 $\ge\lambda$ | CE-5、Branching §1、$\lambda$ | 否 |
| CE-7 | §7 (108–116) | 普通上锥可数交为空 | RightMap §5 | 否（被加强） |
| CE-8 | §8 (118–154) | $\mathcal A_t$；参数加强 (5)；保留定理 | CE-6、Branching §1 | 否 |
| CE-9 | §9 (156–168) | $\preceq^+$；前缀+超滤子样本保留 | SC-1（编码）、CE-8 | 传递性条文被引 |
| CP-1 | `CofinalPrediction` §1 (9–31) | $D,\mu,\lambda,\mathcal X,\mathcal J$；$\mathcal X\notin\mathcal J$ | CE §§8–9、RC §2、Fibre §2 | 否 |
| CP-2 | §2 (33–46) | 合并定理 | CP-1、SC-1 编码、RC §2 | 仅经 MB §3（已室） |
| CP-3 | §3 (48–63) | 高状态 $\ge\lambda$ 正分支 | CP-1–2 | 否 |
| CP-4 | §4 (65–77) | 有界判据 (3) | CP-1、$h$ 封闭（$\operatorname{cf}^Vh>\omega$） | 否 |
| CP-5 | §5 (79–99) | 可数保留 (4)；二分 | CP-1–4、CS？ | 否（但其 (4) 仍被 §18 之外的走向使用） |
| CP-6 | §6 (101–105) | 有限样本 vs 真实可数样本 | CP-5 | 否 |
| CP-7 | §7 (107–111) | $\ell_\Phi$ 分岔 | CP-1、定理 P | 否 |
| MB-1 | `MarkedBounds` §1 (9–25) | $\mathfrak b$、正则、$j(\mathfrak b)=\mathfrak b$、三分、$\mathfrak b_{\rm H}$ | CP-1（$\mu,\lambda$）、SC-1、Fibre §2 + RC §3 | **是**（定义与 $\mathfrak b=\omega$ 陈述） |
| MB-2 | §2 (27–42) | 覆盖检验；三条充分条件 | CP-4、SC-1 | 否 |
| MB-3 | §3 (44–67) | $M$、二分、$\delta\le\operatorname{otp}<\ h$ | CP-2、RightMap §4 | 室 |
| MB-4 | §4 (69–80) | 有界分支必要条件 | MB-3、$Q_i$ | 室 |
| MB-5 | §5 (82–84) | 两问题分开 | — | 否 |
| MB-6 | §6 (86–107) | 式 (5)；附加条件；两可能 | 反射、$h$ 封闭 | **是**（(5)） |
| NB-1 | `NoMarkedBound` §1 (9–22) | (1)；$\mathfrak b=\omega$ | SC-1、RightMap §2,§3,§5、AdaptiveCover §2、FixedRanks §1、RC §2（有向性） | **核心** |
| NB-2 | §2 (26–40) | 解码 $F(s,x,D_s)=D_x$ | RightMap §1–§3、AdaptiveCover §2 | **核心** |
| NB-3 | §2 的证明 §3 (42–56) | 递归 + FixPar + $Q_i$ + RightMap §5 | FixedTests §1、TestChain、$Q_i$ | **核心** |
| NB-4 | §4 (58–69) | 原父秩/右秩后果；$\ell$ | RightMap §4 | 否（推论） |
| HT-1 | `HighTableEscape` §1 (7–15) | $\mathcal G$、首代码、$T$、$d,e$ | SC-1、AdaptiveCover §2、$h$ 封闭 | **核心** |
| HT-2 | §2 (17–33) | $W_c$、$f_i$、(1) | RightMap §2,§3、§2.4 的一致域 | **核心** |
| HT-3 | §3 (35–51) | (2) | RightMap §5、SC-1 | **核心** |
| HT-4 | §4 (53–59) | 可数覆盖失败、$\mathrm{OD}(V_h)$ 排除、预测器界 | MB-6 (5)、(2) | **核心结论** |
| HT-5 | §5 (61–67) | 最小 $\alpha>h$、$\operatorname{cf}^V\alpha=\omega$ | (2)/(§4)、纯集合 | **核心** |
| HT-6 | §6 (69–86) | (3) 局部限制、局部/整体 | HT-2、FixedTests §2 或 $Q_j$、$\Theta$ | 核心结论（附带） |
| HT-7 | §7 (88–92) | 与第 17 轮衔接 | CE、CP、MB §6 | 否（计划） |

### 4.2　依赖图（v3，只画正文实边；虚线为"可内联"）

```text
ZF(j) + No-Berkeley §2 引理 1 / §3 引理 2–3
   │
   ├─ TestChain §§1–5（两图构造、尾交、对角论证） + 第14轮 L116–122（Q_i 尾固定）
   │
   ├─ AdaptiveCover §2（h 存在/封闭；s=d↾V_h=e↾V_h；k,L）
   │     ├─ §3（递归 b_0=π(k,ζ), E_n, u_n）
   │     └─ §4（族 C：任选 ζ<L）
   │
   ├─ FixedRanks §1 引理 1（otp C(A)<crit(q)；θ_B<δ）
   │
   ├─ Marginal §1 引理 G（p(W)=W ⇔ p(l_*W)=p(r_*W)）+ 有限元组推广
   │
   └───────────────┬───────────────┐
                   ▼               ▼
        RightMap §1–§3、§5      （§4 只给父/右秩历史附注）
        O、P、z_i∈C(Φ^i(x))、
        z_i 严格递增、全交为空
                   │
                   ▼
        SeedClosure §1  (C^+,K,编码,两个基本界)
                   │
        RankCones §1（固定种子引理）──§2（乘积引理：P 有向、t∈P）
                   │
                   ▼
        ConeEscape §1（定义 M）/ §2（整表稳定：Φ[I]⊆P，a∈P）
                   │
                   ├──────────────────────────────┐
                   ▼                              ▼
            NoMarkedBound §1–§4             HighTableEscape §1–§6
            (1) + b=ω → b=ω                        (2),(1),§4,§5,§6
                   │                              │
                   ▼                              ▼
            MarkedBounds §1（b） ◄────── §6(5) ◄── HT §4
```

虚线（可内联）：
`FixedTests §1 (BH)` — 被 `NoMarkedBound.md:50` 引用，同句给"反射+$Q_i$"替代；
`FixedTests §2 (计数事实)` — 被 `HighTableEscape.md:82` 引用，同句给"取充分晚且高度足够的 $Q_j$ 固定 $h,r$"替代。

### 4.3　最小闭链清单（M 级）

> 口径：**M1 = 按现行文本的引用且不内联替代证明时，核心结论所需的节点**；**M2 = 被引用但原文已给同句替代、或只在附加推论里用**；**M3 = 明确不需要**。

**核心结论指**（任务书所列三项 + 它们的直接只见量词推论）：
① $\mathfrak b=\omega$（`NoMarkedBound §1`）；
② 高源短表逃逸（`HighTableEscape` (2) 与 (1)，及 §4 的可数覆盖失败、§5 的 $\alpha>h$）；
③ 最小 HOD 基数 $\alpha>h$ 的覆盖失败（`HighTableEscape §5`）。

**M1（12 项 = 11 个主线/辅助节点 + 1 个外部；含 7 篇中的 6 篇——`CofinalPrediction` 不在核心闭链内）**
1. `01_主线/TestChain.md` §§1–5 + 第 14 轮 L116–122（$Q_i$ 尾固定性）
2. `01_主线/AdaptiveCover.md` §2（h、封闭、$s$、$d,e$）、§3（递归）、§4（族 $C$、任选 $\zeta<L$）
3. `01_主线/FixedRanks.md` §1 引理 1
4. `03_辅助/Marginal.md` §1 引理 G（＋有限元组推广）
5. `01_主线/RightMap.md` §1–§3、§5（§4 仅作"父/右秩历史"推论）
6. `01_主线/SeedClosure.md` §1
7. `01_主线/RankCones.md` §1、§2
8. `01_主线/ConeEscape.md` §1（定义）、§2（整表稳定）
9. `01_主线/MarkedBounds.md` §1（$\mathfrak b$ 定义）、§6（(5)）
10. `01_主线/NoMarkedBound.md`（全篇）
11. `01_主线/HighTableEscape.md`（全篇）
12. （外部）No-Berkeley §2 引理 1、§3 引理 2/3 + ZF(j) 设定

**M2（被引用但可内联/仅推论）**
- `02_覆盖与正规理想分支/FixedTests.md` §1（BH）、§2（计数事实）—— 两处各有原文替代（`NoMarkedBound.md:50`、`HighTableEscape.md:82`）
- `01_主线/Fibre.md` §1–§2 与 `RankCones.md` §3 —— 只在保留 `MarkedBounds §1` 的"$\mathfrak b$ 存在性"原证（用 $\mu\ge\lambda$）、或使用 $\mu,\lambda$ 时进出；核心三结论可不用
- `01_主线/CofinalPrediction.md` 全篇 —— 第 17 轮主线；对第 18 轮三结论不是前提（仅 §7 的"向前衔接"提及）
- `03_辅助/Branching.md` §1 —— 只服务 `ConeEscape §§5–6, §8` 的首码删除；核心要的"可用对存在"由 `ConeEscape §2` 给，不用 Branching

**M3（明确不需要）**
- 第 7 轮：`01_主线/OrbitCover.md`（`ConeEscape` 表头链接，正文无定理引用）
- 第 8 轮：`02_.../LeastWidth.md`、`TraceLimits.md`、`TraceIdeal.md`
- 第 9 轮：`IdealSplit.md`、`MovingCells.md`、`TraceAtoms.md`、`AtomBranches.md`
- 第 10 轮：`AtomOracle.md`
- 第 11–12 轮：`BoundedProfiles.md`、`CofinalityMerge.md`、`MatchedSuccessors.md`、`ParentTrace.md`、`UniversalTrace.md`、`SeparatorLimits.md`（**BK/BC/BP 与 $L1$ 所在**；仅 `SeparatorLimits:60` 的 `OD(V_h)` **定义**被继承，见 Y-5）
- 第 13 轮审计：`04_审计/FixedHeightAudit.md`、`ReinhardtBridge.md`（已撤回）
- 第 15 轮：`ProfileOrbits.md`、`ProfileTests.md`、`LocalProfileWidth.md`（**仅 HighTableEscape 表头链接后者作"有界 OD 代码"的方法出处；正文 §1 独立重做编码论证，无定理引用**）
- 其余：`SeedGap.md`（SeedClosure 表头链接）、`LimitOrder.md`、`SeedBlocks.md`、`LocalWindow.md`、`Projection.md`、`RegularGaps.md`、`TailCuts.md`、`ClubCover.md`、`AdaptiveCover §5–§6`、`TestChain §6`（只作注）
- `05_Lean形式化/` 全部（本报告不做 Lean）

### 4.4　架构问题回答

**问：要严格推出第 18 轮核心结论，最少只需上游哪些文件？是否已经完全绕开第 5–13 轮（含 (U-OPEN)、SPLIT-OPEN、BK/BC/BP、L1）与第 15 轮？**

**答（分层，避免一句话含糊）**：

1. **"完全绕开第 8–13 轮的分支机器"：是。**
   第 18 轮的两篇没有引用任何第 8–13 轮的定理。唯一落到 02_ 目录的**正文引用**是 `FixedTests` §1（BH，`NoMarkedBound.md:50`）与 §2（计数事实，`HighTableEscape.md:82`），而两处都有**同句替代证明**（前者"更直接地，先反射…再取充分晚的 $Q_i$"，后者"也可直接取充分晚且高度足够的 $Q_j$…"）。把两处替代改写进正文，第 18 轮就与 02_ 目录（含 BK/BC/BP、$L1$、$\mathcal B_*$、$(CW_\alpha)$、第 8 轮 $(U-OPEN)$、第 9 轮 SPLIT-OPEN）彻底脱钩。**结论：绕开。**
2. **"第 5–13 轮"逐字理解为所有文件：否，仍必须用两篇基础层。**
   必须：`FixedRanks` §1（第 5 轮）、`RightMap` §1–§3/§5（第 6 轮）；它们通过 `TestChain`（第 2 轮）、`AdaptiveCover §2`（第 3 轮）落地，并**间接**用 `Fibre`（第 4 轮，仅当保留 $\mu\ge\lambda$ 的原证）。这两篇本身不含任何分支缺口；它们不依赖第 8–13 轮。
   故更准确的说法：**绕开"第 5–13 轮的缺口与分支成果"，只剩第 5–6 轮的两条基础定理。**
   （另：不属于核心闭链的 `CofinalPrediction` 表头把 `LeastWidth.md`（第 8 轮）列为"原来的反复命中理想"作**背景链接**；这属于第 17 轮自身的历史挂靠，与第 18 轮核心无关。）
3. **第 15 轮：完全绕开（作为定理）；作为"术语/方法出处"有一处表头链接。**
   `HighTableEscape` 表头 `[有界 OD 代码](../02_.../LocalProfileWidth.md)` 指向第 15 轮文件；正文 §1 自己重做"首代码 + 有限元组编码 + 替代取界"，未引用该篇任何结论。建议改为"方法参考"或补"本文独立重证"一句（Y-5 附条）。
4. **第 8/9 轮的 $(U-OPEN)$、SPLIT-OPEN、第 12 轮的 BK/BC/BP、$L1$：完全无关。** 第 18 轮既不引用、也不被它们约束；第 19 轮的 `GlobalCoverFailure`/`MinimalEscape` 同样以第 18 轮为上游（下游关系详见 §4.5）。
5. **第 17 轮 `CofinalPrediction` 是否必要？** 就第 18 轮三结论而言**不必要**；它属于"共尾命中"支线（第 17 轮主线），第 18 轮只在 §7 的衔接段提到它（"可从一开始就在该高源族上执行共尾预测理想的推导"），那是下一步计划而不是当前前提。
6. **一句话的最小闭链**（可直接抄进总表）：
   > `TestChain(§§1–5+第14轮)` · `AdaptiveCover §2–§4` · `FixedRanks §1` · `Marginal §1` · `RightMap §1–§3,§5` · `SeedClosure §1` · `RankCones §1–§2` · `ConeEscape §1,§2` · `MarkedBounds §1,§6` · `NoMarkedBound` · `HighTableEscape` （＋外部 No-Berkeley §2/§3）。可选内联：`FixedTests §1,§2`。
   > 共 **11 个主线/辅助节点 + 外部**；其中第 16–18 轮自身 **6 篇**（SeedClosure, RankCones, ConeEscape, MarkedBounds, NoMarkedBound, HighTableEscape）。

### 4.5　Dependency Delta v2 → v3

- v2（`work/ds_J_dependency_v2.md`）覆盖 31 篇 + 第 14 轮后工作稿裁决；其主链止于第 12 轮与（第 15 轮为第 K/N 批审计）。
- v3 增补第 16–18 轮 7 篇与第 19 轮 4 篇（本报告按任务只到第 18 轮；第 19 轮四篇只**标注为下游**，不展开、不评估开放缺口）：
  - 第 19 轮 4 篇（`GlobalCoverFailure.md`、`MinimalEscape.md`、`FixedIndexProduct.md`、`ActualWidths.md`）与（同批新出现的）`HitGaps.md` 都以第 18 轮 `HighTableEscape`、`NoMarkedBound` 为上游（合并持到 `HighTableEscape` 引文：`GlobalCoverFailure.md:3,21`；`MinimalEscape.md:3`；`ActualWidths.md:3,85`；`HitGaps.md:3,9,15,43,86`）。**无反向引用**（第 18 轮不引第 19 轮）。
  - v2 的 `01_主线` 8 篇（TestChain/AdaptiveCover/Fibre/SeedGap/FixedRanks/LimitOrder/RightMap/OrbitCover）在 v3 中的角色：TestChain、AdaptiveCover、FixedRanks、RightMap 仍为核心；Fibre 降为可选；SeedGap、LimitOrder、OrbitCover 对第 18 轮核心**退场**。
  - `02_...` 18 篇中，对第 18 轮核心只有 `FixedTests` §1–§2 的弱引用（可内联）；其余 17 篇退场。
- **"第 14 轮固定性勘误"**仍是全链条的共同底座（第 16–18 轮的每个 $Q_i$ 步都吃它）；这一点在 v2 的 TC-7 处已记，v3 不变。
- 第 16–18 轮的"新缺口登记"：`SeedClosure §6`（两个存在断言）、`RankCones §6`（$t\in K(t)$）、`ConeEscape §2` 的"未同时选代表"句、`CofinalPrediction §6`（不能把任意可数超滤子列包成一个 $A_0$）、`MarkedBounds §5` 的"真实轨迹见证"、`NoMarkedBound §4`（$\ell$ 不自动在 HOD）、`HighTableEscape §5` 的 $\alpha$ 两共尾度分支（第 19 轮接手的开放项，**本报告不触碰**）。

---

## 5　逐条依赖清单（含是否用选择）

> 口径：全表 **"是否用选择"= 否**。所有"取最小/最小编码/首个代码"都是**序数的最小元**（ZF(j) 内分离+序数良序）；所有"HOD 内良序/规范双射"是 HOD$\models$ZFC 的 ZF 定理；所有"取一份见证/取一张图"是单个存在实例化，不是对族做选择。**未发现任何需要 AC/DC 或未证可数并的步骤。**

| ID | 位置 | 命题（简写） | 上游（行号见 §4.1） | 用选择 |
|---|---|---|---|---|
| SC-1 | `SeedClosure.md:7-29` | $C^+,K$；$h\subseteq K(u)$；$C^+(u)\hookrightarrow h$ | RightMap §2、FixedRanks §1、AdaptiveCover §2 | 否（有限集规范编码 + 序数配对；"取最小编码"） |
| SC-2 | `SeedClosure.md:31-64` | 关键封闭性；短表版 (2) | SC-1、Marginal G（有限元组）、$e(\eta)<h$ | 否 |
| SC-3 | `SeedClosure.md:66-90` | (3)(4) | SC-1–2、定理 O/P | 否 |
| SC-4 | `SeedClosure.md:92-105` | (5) | SC-1–3、FixedRanks §1 | 否（取最小临界点） |
| SC-5 | `SeedClosure.md:107-115` | (6) | SC-1、Marginal G、定理 P | 否（"所有该位置代表给同一推前，无须选择代表系" L113） |
| SC-6 | `SeedClosure.md:117-121` | 充分条件与缺口登记 | — | — |
| SC-7 | `SeedClosure.md:123-144` | (7) 固定 $d$ 的逐步对角化 | AdaptiveCover §2、§4 | 否 |
| SC-8 | `SeedClosure.md:146-164` | 多外图共用列 | SC-1–2、AdaptiveCover §2 | 否 |
| RC-1 | `RankCones.md:7-23` | 固定种子引理；\mathcal W^\infty$ 与 $P$ | AdaptiveCover §2、$e(h)$ 无界延伸 | 否（"同一超滤子适用于每个 η，不需选择一列延伸" L23） |
| RC-2 | `RankCones.md:25-53` | 乘积引理；$\preceq$；(1) | Marginal G | 否（"没有对一族商类同时选代表" L45） |
| RC-3 | `RankCones.md:55-63` | 上锥大小；$|P|\ge h$ | Fibre 定理 D §1–§2 | 否 |
| RC-4 | `RankCones.md:65-90` | 上锥定理 (2) | SC-1–2、定理 O | 否 |
| RC-5 | `RankCones.md:92-107` | 逐底重选对局 | RC-3–4 | 否（明写"并未用依赖选择" L105） |
| RC-6 | `RankCones.md:109-117` | 反证条件 + $t\in K(t)$ 缺口 | — | — |
| CE-1 | `ConeEscape.md:7-22` | (1) 定理 | RC、RightMap | 否 |
| CE-2 | `ConeEscape.md:24-33` | $\tau,z,d,e,b,\sigma$；$\Phi[I]\subseteq P$ | AdaptiveCover §2、RankCones §1 | 否（"没有同时选代表或对真类取交" L33） |
| CE-3 | `ConeEscape.md:35-60` | $\theta<\operatorname{crit}(p)$ | RightMap、FixedRanks | 否 |
| CE-4 | `ConeEscape.md:62-66` | 读入当前秩/低参数 | CE-3、$h$ 封闭 | 否 |
| CE-5 | `ConeEscape.md:70-80` | 固定锥底（首码法） | CE-1–4、Branching §1 | 否（首码是序数最小；`ConeEscape.md:78`） |
| CE-6 | `ConeEscape.md:82-106` | 大分叉 $\ge\lambda$ | CE-5、Branching §1 | 否（删除递归的极限取交，Hartogs 界；L98） |
| CE-7 | `ConeEscape.md:108-116` | 普通上锥可数交空 | RightMap §5 | 否 |
| CE-8 | `ConeEscape.md:118-154` | $\mathcal A_t$、(5)、保留定理 | CE-6、Branching §1 | 否（"对每个 (t,A)…删此格" 无选择） |
| CE-9 | `ConeEscape.md:156-168` | $\preceq^+$；前缀/超滤子样本保留 | SC-1、CE-8 | 否 |
| CP-1 | `CofinalPrediction.md:9-31` | $D,\mu,\lambda,\mathcal X,\mathcal J$；$\mathcal X\notin\mathcal J$ | CE §§8–9、RC §2、Fibre §2 | 否 |
| CP-2 | `CofinalPrediction.md:33-46` | 合并定理 | CP-1、SC-1 编码、RC §2 | 否（"对每个 r 取首个有效 OD 预测器代码" L37） |
| CP-3 | `CofinalPrediction.md:48-63` | $\ge\lambda$ 正分支 | CP-1–2 | 否 |
| CP-4 | `CofinalPrediction.md:65-77` | 有界判据 (3) | CP-1、$h$ 封闭 | 否（"每项取最小可用代码" L73；"可数多个代码有共同界"由 $h$ 封闭） |
| CP-5 | `CofinalPrediction.md:79-99` | 可数保留 (4)；二分 | CP-1–4 | 否 |
| CP-6 | `CofinalPrediction.md:101-105` | 有限 vs 可数样本 | CP-5 | 否 |
| CP-7 | `CofinalPrediction.md:107-111` | $\ell_\Phi$ | CP-1、定理 P | 否 |
| MB-1 | `MarkedBounds.md:9-25` | $\mathfrak b$ 等 | CP-1、SC-1、Fibre §2 + RC §3 | 否（取最小序数） |
| MB-2 | `MarkedBounds.md:27-42` | 三条充分条件 | CP-4 | 否 |
| MB-3 | `MarkedBounds.md:44-67` | $M$、二分 | CP-2、RightMap §4 | 否（现为室） |
| MB-4 | `MarkedBounds.md:69-80` | 有界分支必要条件 | MB-3、$Q_i$ | 否（室） |
| MB-5 | `MarkedBounds.md:82-84` | 两问题分开 | — | — |
| MB-6 | `MarkedBounds.md:86-107` | (5)；附加条件；两可能 | 反射、$h$ 封闭 | 否 |
| NB-1 | `NoMarkedBound.md:9-22` | (1)；$\mathfrak b=\omega$ | SC-1、RM §2,§3,§5、AC §2、FR §1、RC §2 | 否（"取第一个 $z_N$"；固定 $i$ 的 $\exists$ 实例化，见 §6-R1） |
| NB-2 | `NoMarkedBound.md:24-40` | $F$ 解码 | RM §1–§3、AC §2 | 否（"取序数编码最小的有限 $B$"、最小 $B$ 的枚举位置） |
| NB-3 | `NoMarkedBound.md:42-56` | (2) 的证明 | FixedTests §1（或反射+$Q_i$）、TestChain、$Q_i$ | 否 |
| NB-4 | `NoMarkedBound.md:58-69` | $\ell$、后果 | RM §4 | 否 |
| HT-1 | `HighTableEscape.md:7-15` | $\mathcal G$、$T$ | SC-1、AC §2、$h$ 封闭 | 否（"每张表选第一个序数定义代码"；替代收集代码集；有限反射） |
| HT-2 | `HighTableEscape.md:17-33` | (1) | RM §2,§3、AC §2（一致域） | 否 |
| HT-3 | `HighTableEscape.md:35-51` | (2) | RM §5、SC-1 | 否（见 §6-R1） |
| HT-4 | `HighTableEscape.md:53-59` | 可数覆盖失败、$\mathrm{OD}(V_h)$ 排除 | MB-6 (5)、(2) | 否 |
| HT-5 | `HighTableEscape.md:61-67` | $\alpha>h$、$\operatorname{cf}^V\alpha=\omega$、$j(\alpha)=\alpha$ | HT-3–4 | 否 |
| HT-6 | `HighTableEscape.md:69-86` | (3) | HT-2、FixedTests §2 或 $Q_j$、$\Theta$ | 否 |
| HT-7 | `HighTableEscape.md:88-92` | 与第 17 轮衔接 | CE、CP、MB §6 | — |

**"反幻觉"专项（三个最容易被误读成 AC/DC 的点，已逐一核对）**：

- **R1（`NoMarkedBound.md:56` 与 `HighTableEscape.md:43` 的"对每个 $i$ 取一次命中"）**：文字像可数选择，但只需要"对每个 $i$，存在 $n_x,\ x$ 使 …"这一**逐 $i$ 的 $\exists$-实例化**；结论"$\forall i\ z_i\in Y^\downarrow$"是逐 $i$ 陈述，**不需要把见证汇成序列**（且可直接取 $n=i$）。**不是可数选择。**
- **R2（`SeedClosure.md:27` "从 $\mathcal P(\mathcal P(\beta))$ 的子集可满射到 $h$"）**：这是 $h$ 封闭性的**反证**用法（假设 $\operatorname{otp}Y_\beta\ge h$ 则存在满射，与封闭矛盾），不是构造选择；$\beta<h$ 时 $\mathcal P(\mathcal P(\beta))\subseteq V_h$ 用 $h$ 极限。
- **R3（HOD 内的"规范选取"）**：`MarkedBounds §2`/`HighTableEscape §1` 的"取 HOD 中双射/满射/编号"都发生在 HOD（$\models$ZFC，ZF 定理）；对外部 $V$ 未加选择。`CofinalPrediction §4` 明说不需 $r\in\mathrm{HOD}$。

---

## 6　精确缺口 / 黄灯补丁（本报告发现的全部非绿项）

> 这些都是**表述/引用**层面；**未发现任何能推翻第 18 轮结论的实质漏洞或反例**。逐条给出行号与建议补丁；需 GPT/Gemini 决定是否采用。

### Y-1（`HighTableEscape.md:13,15`）高度余量：字面不等式不足以推出 `RightMap` 的余量要求

- 现状：L13 "取 $T$ 同时高于 $R(h)+\omega$ 并**留出满足关系及函数图的秩余量**"；L15 "$L=e(h)>d(T)+\omega$，**并满足右秩函数篇的高度要求**"。
- 需要的硬要求：`RightMap.md:16` 的 $R(k)+\omega\cdot3<L$（$R(k)=d(R(h))$，`RightMap §1`）。
- 判定：**已由 L15 末句的"并满足右秩函数篇的高度要求"补上**（这是对的）；但字面不等式 $T>R(h)+\omega$ 单看**不够**（$d(T)>d(R(h)+\omega)=R(k)+\omega$ 只到 $\omega$ 一倍）。
- 建议：把 L13 的"高于 $R(h)+\omega$"写成"高于 $R(h)+\omega\cdot3$（多出的倍数供解码余量）"，或明确"先取满足 RightMap 高度要求的 $d,e$，再在 $T$ 的公式中读 $R(k)+\omega\cdot3$"。
- 性质：**措辞**（非漏洞）。

### Y-2（`HighTableEscape.md:37`）$Q_i$ 的 $\Gamma$ 下界未写

- 现状："故一张充分晚且足够高的 $Q_i$ 固定 $g,W_c,h,\delta$ 及这个递归"。
- 需要的：$Q_i=j^i(j\restriction V_\Gamma)$ 尾固定定理只对 $\alpha<\Gamma$ 成立（`TestChain.md:116-122`、`STATUS.md:81-84`）。$g\subseteq h\times I$ 的秩 $<H(h)+O(1)$，故需 $\Gamma>H(h)+\omega$ 的 $j$-不动点（并可用 `FixedRanks.md:30` 取得）。
- 判定：**成立**，因为 $\Gamma$ 可任意取大（定理对任意 $j$-不动 $\Gamma$ 成立）。但"充分晚"单独不够，需"$\Gamma$ 大于被固定对象的秩"。
- 建议：在 `HighTableEscape §3` 加一行"取 $j$-不动 $\Gamma>H(h)+\omega$（用 `FixedRanks` 的取法）；以下 $Q_i$ 均指此 $\Gamma$"。
- 性质：**补引用**（非漏洞）。
- 同型位置：`NoMarkedBound.md:50` 的"取充分晚的 $Q_i$ 固定反射高度…" 同样未写 $\Gamma$ 界（那里要固定反射高度、$s,h,\delta,\rho_h(D_s)$、整列，需要把递归反射一次的 $\tau$ 与 $\Gamma$ 的关系写明）。

### Y-3（`SeedClosure.md:41`）引理 G 的"有限元组形式"未在 `Marginal` 明文陈述

- 现状：`SeedClosure.md:41` "由引理 G 的有限元组形式，$p(W)=W$"；`Marginal.md:9-29` 只写两个边缘 $l_*W,r_*W$ 的形式。
- 判定：**对 $h^m$ 用 $\pi$ 递归编码即可立刻得到**（把 $W$ 看成 $h^{m-1}\times h$ 上的超滤子，其两边缘为 $l_*W$ 与 $h^{m-1}$ 上的联合超滤子；后者再递归），无实质缺口。
- 建议：在 `Marginal §1` 末加一句"对 $h^m$ 由配对 $\pi$ 归纳，有限元组形式同样成立"。
- 性质：**补一行**。

### Y-4（记号碰撞表见 §2.7）建议统一前缀/说明

重点两处最易误读：
- `NoMarkedBound.md:9` 的 $L_s$ 与第 8–12 轮 `L_s(y)`（短表）。因第 18 轮随后不再引用旧 $L_s(y)$，**无实际混用**；但若把新旧文件一起读，建议改记 $L^{\mathrm{low}}_s$ 或在总表里注明。
- `NoMarkedBound.md` 中 $s$ 既是 $I$ 中的"上界候选"（(1) 的量词）又不是 `AdaptiveCover` 的"低限制 $s$"。两者同处一文，最易误读。建议把前者改记 $s\in I$ 为 $\sigma$ 或 $e_0$，或在 §1 加一句"本节的 $s$ 是 $I$ 中的任意上界候选，与 `AdaptiveCover` 的限制 $s$ 无关"。
- 性质：**记号**（不影响推理）。

### Y-5（`MarkedBounds.md:90,97`、`HighTableEscape.md:55,73,86`）$\mathrm{OD}(V_h)$ 的定义出处不在本两篇

- 现状：两篇直接使用 $\mathrm{OD}(V_h)$；该词的明文定义见 `02_.../SeparatorLimits.md:60`（第 12 轮）与 `02_.../LocalProfileWidth.md:5`（第 15 轮）。
- 判定：**记号继承**；不是定理依赖。但若严格核查"是否绕开第 12/15 轮"，则**记号是**、**定理不是**。建议在两篇之一加脚注：
  $$\mathrm{OD}(V_h):=\bigcup_{t\in V_h}\mathrm{OD}(t)$$
（允许有限个序数参数 + 有限个 $V_h$ 参数；等价于把有限个 $V_h$ 参数打包成一个 $t$，因 $h$ 极限，`ds_B` 已用此口径）。
- 另建议把 `HighTableEscape` 表头 `[有界 OD 代码](../02_覆盖与正规理想分支/LocalProfileWidth.md)` 改为"（方法参考）"，避免读者以为引用了第 15 轮结论。
- 性质：**补一行**。

### Y-6（`NoMarkedBound.md:35`）同一句话里两个断言的出处未分开

- 现状（逐字）："由[定理 P §3](RightMap.md)的单输入求值，$a(d(s))=k$，且 $e(B)=d(B)$、$e(\xi)=d(\xi)$，得到…"。
- 两个断言的实际出处不同：
  - $a(d(s))=k$ 来自 `RightMap.md:25-27`（**§1**；那里写 $a(d(x))=k$ 对 $x\in I_h$）；
  - $e(f_{B,\xi})(d(s))=d(x)$ 的求值等式来自 `RightMap.md` **§3**（定理 P）的证明（$m=1$ 情形），而 $e(B)=d(B)$、$e(\xi)=d(\xi)$ 来自 `RightMap.md:5` 与 `AdaptiveCover.md:36`（$V_h$ 上一致）。
- 影响：**无**（两处断言都真）；但 S 的"致命点 A"恰在这一点上，建议把这句拆成两处引用，避免"$a(\cdot)$ 的定位是否由定理 P 保证"的歧义。
- 性质：**引用精度**（补一行）。

### 附：三处共享承重点的独立判定（供 Q/S 对表）

| 点 | 本报告判定 | 依据 |
|---|---|---|
| 致命点 A：$a(d(s))=k$；$(k,d(s)]$ 无其他封闭序数 | **成立**（承 `RightMap §1` 的断言"$H(k)$ 严格低于 $k$ 以上首个封闭序数"，`RightMap.md:25`）；`NoMarkedBound §2` 的 $f_{B,\xi}$ 定义（`NoMarkedBound.md:33`）用的正是它 | `RightMap.md:25-27`；`NoMarkedBound.md:33,35` |
| 致命点 B/E：$e(i)=d(i)$ 的域 | **成立且无截段限制**（$V_h$ 全体，含所有 $i<h$、有限 $B\subset h$、$\xi<\delta$） | `AdaptiveCover.md:36`、`RightMap.md:5`、`AdaptiveCover.md:38` |
| $h$ 封闭的层次（`SeedClosure §1` 用 $\mathcal P(\mathcal P(\beta))$） | **成立**，$\beta<h\Rightarrow\mathcal P(\mathcal P(\beta))\subseteq V_h$；封闭性原句在 `AdaptiveCover.md:32` | `SeedClosure.md:27` |
| $h$ 的共尾度 $>\omega$（`CofinalPrediction §4` 用） | **成立**（$h$ 封闭 $\Rightarrow$ 可数序列不可共尾于 $h$）；原文 `CofinalPrediction.md:73` 直接写 | `AdaptiveCover.md:32` |
| 第 18 轮 §5 的 $\alpha$ 存在性（最小序数） | 成立：$\forall$ 可数失败列的定义是一阶（以 $\delta$ 为参数），在 $\mu+1$ 内有最小元 | `HighTableEscape.md:63` |

---

## 7　是否建议向 Gemini 申请升级汇报给 GPT

**建议：不需要按红灯打断；建议作"黄灯补丁清单"随本轮（Q/R/S/T）汇总结转 Gemini，由 Gemini 复核后择机在下一轮开头请 GPT 顺手改（均为表述，不改任何结论）。**

要点（可抄进 `work/24_deepseek_round3_summary.md`）：

1. **0 条红灯**（本报告模板内），不阻碍 GPT 第十九轮推进；本报告不触碰第十九轮开放缺口。
2. **T 的三项交付已完成**：记号/前提一致性总表（§2）、取代与存活清单 + 循环检查（§3）、最小依赖骨架 v3（§4）。
3. **可立即提交者（高性价比）**：
   - 在 `HighTableEscape §3` 加 $Q_i$ 的 $\Gamma$ 下界一句（Y-2），并顺手在同篇补 $\mathrm{OD}(V_h)$ 的官定义脚（Y-5）；
   - 把 `HighTableEscape` 表头的 `LocalProfileWidth` 链接标注"方法参考，非定理引用"（第 15 轮脱钩，Y-5 附条）；
   - 在 `NoMarkedBound §1` 给 $s$ 加一句"与 `AdaptiveCover` 的限制 $s$ 无关"（Y-4）；
   - 在 `Marginal §1` 加"有限元组形式"一句（Y-3）；
   - `HighTableEscape §1` 的 $T>R(h)+\omega$ 写成 $R(h)+\omega\cdot3$（Y-1）。
   - （可选，精度）`NoMarkedBound.md:35` 把 $a(d(s))=k$ 与 $e(f)(d(s))=d(x)$ 的出处拆开：前者 `RightMap.md:25-27`（§1），后者 `RightMap §3`（定理 P 的单输入情形）（Y-6）。
4. **架构汇报一句话**：第 18 轮核心结论的最小闭链是 11 个主线/辅助节点（含第 16–18 轮 6 篇）；**第 8–13 轮的分支机器与第 15 轮作为定理已完全绕开**；`FixedTests` §1–§2 的引用可内联；第 5–6 轮的 `FixedRanks §1`、`RightMap` 仍是底座（不属于分支缺口）。
5. **不越界**：本报告未对 $\mathsf{ZF}(j)$ 的一致性/不一致性作任何断言。

---

## 附录 A　本次核查读过的文件与行号锚点

- `work/23_deepseek_round3_tasks.md`（§一、§二.T）
- `STATUS.md:1-109`（尤其 L16–51、L81–88）
- `work/ds_J_dependency_v2.md`（§3.0–§3.8、附录 A/B）
- 7 篇：`01_主线/SeedClosure.md`、`RankCones.md`、`ConeEscape.md`、`CofinalPrediction.md`、`MarkedBounds.md`、`NoMarkedBound.md`、`HighTableEscape.md`（全文，逐行）
- 上游引用点已核对：`01_主线/RightMap.md`（§1–§5）、`AdaptiveCover.md`（§2–§4）、`FixedRanks.md`（§1、§6）、`Fibre.md`（§1–§2）、`TestChain.md`（§5–§6、L116–122）、`SeedGap.md`；`03_辅助/Marginal.md`（§1）、`Branching.md`（§1）；`02_.../FixedTests.md`（§1–§2）、`LocalProfileWidth.md`（§1 表头/§4）、`SeparatorLimits.md:60`
- 仅作**下游**标注（不展开、不评估）：`01_主线/GlobalCoverFailure.md`、`MinimalEscape.md`、`FixedIndexProduct.md`、`ActualWidths.md`、`HitGaps.md`
- 未读：`06_文献/` 的 PDF；`05_Lean形式化/` 的 Lean 源码（本任务不含 Lean）

## 附录 B　自检

1. 未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 任一文件；唯一写入 `work/ds_T_round16_18_cross_check.md`。
2. 未攻克/未推导第十九轮开放缺口（文中一旦涉及 `HighTableEscape §5` 的 $\alpha$ 两共尾度分支，均标为"第 19 轮开放项，本报告不触碰"）。
3. 未新建 Lean 文件。
4. 未对 $\mathsf{ZF}(j)$ 作"已证伪/已证相容"的断言；所有"已证"均指项目文本中的纸面推导（本报告只作阅读核对，不独立重证）。
5. 所有引文均给到 `文件名:行号`。若行号因后续编辑漂移，以 canonical 原文为准。
6. 本报告"最小闭链 = 11 节点"是**按核对现行文本的实际引用**得出的架构结论；不是对该闭链的独立重证。

（完）
