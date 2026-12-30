# 子任务 K：GPT 第十五轮 4 篇文档逐行独立体检

日期：2026-12-27（第十五轮文档落盘当日）
执行：ds-k-round15（DeepSeek 侧翼 K）
范围：只读审计 `02_覆盖与正规理想分支/ProfileOrbits.md`、`ProfileTests.md`、`LocalProfileWidth.md`、`work/18_high_critical_external_height.md`，并对照上游 `01_主线/AdaptiveCover.md`、`RightMap.md`、`OrbitCover.md`、`FixedRanks.md`、`TestChain.md`、`02_.../FixedTests.md`、`UniversalTrace.md`、`SeparatorLimits.md`、`IdealSplit.md`、`MovingCells.md`、`MatchedSuccessors.md`、`BoundedProfiles.md`、`CofinalityMerge.md`、`AtomOracle.md`、`AtomBranches.md`、`TraceAtoms.md`、`LeastWidth.md`、`03_辅助/Marginal.md`、`LocalWindow.md`、`work/17_gpt_independent_cw_alpha.md`、`work/ds_I_upstream_foundation_audit.md`。

**Skill 检查（任务书 §0.7）**：本会话 `available_skills` 目录中没有集合论／定理审计类 skill（全部是 HOI4、Office、Blender、游戏、DSH 文档等），因此未加载任何 skill，也未使用 MCP；仅用 read / grep 逐行核对。`lean.exe` 在 `D:\lean4331\lean-4.33.1-windows\bin\lean.exe` 可用，但本次没有需要机械核对的纯抽象命题（被审四篇的每一步都带 HOD / 可定义性 / 嵌入等对象级内容），故未跑 Lean，也未改任何 `.lean`。

**边界声明**：

- 未修改 `01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`README.md`、`STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`；唯一写入本文件。
- 未读取 `work/gpt_log/`；未触碰第十六轮方向（统一短表 / 辅助种子固定外图）。
- 本报告**不证明** $\mathsf{ZF}(j)$ 不一致，也**不证明**其一致。下文"无误"只指被审句子在其**当前上下文**中的逻辑成立，不等于对该文档其余未列步骤的背书；"已证"均指纸面推导（本报告只作阅读核对，不独立重证）。
- 采用第十四轮固定性口径：$F=j\restriction V_\Gamma$、$Q_i=j^i(F)$、$Q_i(j^i(x))=j^{i+1}(x)$、$\forall\alpha<\Gamma\,\exists N\,\forall i\ge N\ Q_i(\alpha)=\alpha$（**逐点非统一**，不自动固定 $V_h$ 中任意子集）。
- 行号均为 2026-12-27 当前文件行号。

---

## 0. 红灯预警（任务书 §2 要求放在最前）

> **【无实质漏洞；红灯 0 条。】**
>
> 四篇文档的**主结论**（轮廓下界 / 整图检验 / 局部分叉 / 高临界点门槛）在以下已接受上游成立的前提下，逐行核对**未发现量词交换错误、未发现隐藏选择公理、未发现反例**：
> 第十四轮尾列最终固定性；第三轮 $h$（第一处无界外移高度）的封闭性与 $\Theta(V_\xi)<h$；上游比较秩保护（No-Berkeley 引理 2/3）；测度原子分支给出的 $\chi$ 在 HOD 中正则、强极限（`TraceAtoms` L32 + `ParentTrace` L5 + `BoundedProfiles` L23）。
>
> 但发现 **10 条"需小补丁"**（均属写清即可，不改真值）。其中两条**若不补，读者很容易误读成缺口**，建议在 Gemini 汇总时优先转给 GPT：
>
> - **P-1（`ProfileOrbits.md` L92）**：奇异情形"对每个 $X_i$ 重用上面关于任意 $\lambda<h$ 的结论"没有写明：$X_i=S_{F_i}$，$F_i=F\cup\{(a,y_i)\}$（或 $F\cup\{(x_i,b)\}$），必须**按 $F_i$ 重新取标记**（使 $p$ 固定新增输出 $y_i$）再跑 §2–§3。若按字面理解为"沿用原 $a$、原 $p$"来跑 §4 的计数，(2) $U_a\subseteq\bigcup_b Z_b(X_i)$ 对子格**并不自动成立**（$p(t),p\circ t\notin X_i$），会被误判成循环论证。
> - **P-2（`ProfileTests.md` L32）**：$\tau^{|\theta+1|}<\chi$ 未引上游。需要 $\chi$ 在 HOD 中可测（⇒ 强不可达）与 $\tau<\chi$；前者在 `TraceAtoms.md` L32（测度原子分支下 $\chi$ 在 HOD 中可测）及 `ParentTrace.md` L5（对每个基数 $\lambda<\chi$ 有 $2^\lambda<\chi$），后者在 `BoundedProfiles.md` L23。不补引用，读者会问"$\tau^{|\theta+1|}$ 凭什么 $<\chi$"。

---

## 1. 结论（已证 / 条件成立 / 已否 / 未决）

### 1.1 总表（任务书 §1.K 重点核查清单逐条）

| # | 核查点 | 证据行 | 裁定 |
|---|---|---|---|
| 1a | `ProfileOrbits` §2 复合见证 $d_2,e_2$ 保持 `OrbitCover` 高起点见证全部条件、封闭性、源高度余量 | L33–L50 | **无误**（+小注：标记需含 $D,W'$；"源高度固定"≡$\tau_d,\tau_e\in$标记） |
| 1b | §3 平稳分割 $\vec T$ 的 HOD 构造、闭点论证 $p(\beta)=\beta$ 无选择 | L60–L70 | **无误**（+小补丁：$\vec T$ 取"规范良序首个"宜写明） |
| 1c | §4 奇异情形"固定 $f:\nu\to h$、每个 $i$ 取首个读数"、"$t\restriction V_\eta$ 唯一决定序数作用 ⇒ 矛盾"无隐蔽跳跃 | L90–L96 | **无误**（+**P-1**：对 $X_i$ 的重新标记须写明） |
| 2a | `ProfileTests` §2 $\tau^{|\theta+1|}<\chi$；$\chi$ 在 HOD 可测/强不可达；$\tau<\chi$ 上游；是否漏引前提 | L16、L32 | **条件成立**（+**P-2**：漏引；$\tau<\chi$ 有上游证明，见 `BoundedProfiles` L23 / `ParentTrace` L5） |
| 2b | §3 弱正规超滤子 + $m_B$ 合并（$h$ 奇异时 $H_i$）是否真无选择 | L45–L68 | **无误** |
| 2c | §4 $\operatorname{cf}^V(h)>\omega$ 的证明；固定无界多个 HOD 正则 $\theta$ 的 $p_i$ | L80 | **无误**（+小注：$p_i$ 须先限定"充分晚"；$d[h]\subseteq h$ 的用处宜写出） |
| 3a | `LocalProfileWidth` §1 $R_*$ 存在性与两定义在 $V_\tau$（$\tau>R_*$）内的绝对性；"与每个 OD 闭无界集相交"的绝对性 | L9–L18 | **无误**（+小补丁：绝对性理由 3 句） |
| 3b | §2 逃逸引理及"固定正则基数处加强"（$\lambda_a<\theta$）是否无隐蔽选择 | L30–L46 | **无误**（+小补丁：$\theta$ 的取法） |
| 3c | §3 局部分叉定理与推论 $\Theta(X_\eta)>\operatorname{cf}^V(h)$ | L50–L68 | **无误** |
| 4a | `18_high` §1 任意 $\gamma<\delta$ 的 $h_\gamma$ 存在性归谬；$Q_i$ 固定 $\gamma$、$H_\gamma$；$Q_i\in\mathcal Q_\gamma$ | L7–L15 | **无误**（+小补丁） |
| 4b | §2 $h_{\nu_\gamma}>h_\gamma$ | L19–L29 | **无误** |

**总结论栏**：四篇的定理与引理，在所列已接受上游（第十四轮固定性 + 第三轮 $h$ + 上游比较秩保护 + 测度原子分支的 $\chi$ 强极限）下，**条件成立**；逐条裁定为**"无误"或"需小补丁"，无"实质漏洞"、无"已否"、无"未决"**（就本次被审范围而言）。

### 1.2 关于"当前未证明什么"（沿用任务书 §0.3）

- 本次审计**没有**证明一般 $(CW_\alpha)$ 成立或失败；没有排除测度原子分支；没有排除第八轮无界分支、第九轮可分割分支。
- 没有验证任何 Lean 抽象命题与 $j,Q_i,h,\mathrm{HOD},$ 超滤子的对应。

---

## 2. 精确命题与量词（被审结论的精确形式）

### 2.1 `ProfileOrbits.md`

记 BC 的序数可定义族 $\mathcal E$ 及其极限函数 $A$，固定 $n,\alpha,z,D,W'$，$S$ 为所有满足
$$v_{\mathfrak w}\in\mathcal E,\ A(v_{\mathfrak w})=\alpha,\ E_n=D,\ E_{n+1}=W',\ w_n=z$$
的完整见证的共同轮廓 $t=d\restriction V_h=e\restriction V_h$；对有限 $F\subset h\times h$ 记 $S_F=\{t\in S:\forall(a,b)\in F\ t(a)=b\}$。

**定理（L21–L23）。** $\forall F\in[h\times h]^{<\omega}\ \big(S_F\neq\emptyset\Rightarrow \exists \text{满射 }S_F\twoheadrightarrow h\big)$，且 $\Theta(S_F)>h$。

**§2 复合见证（L33–L50）。** 给定 $t\in S_F$ 与一份见证 $(d,e,b_0)$（源 $\tau_d,\tau_e$），存在 $p$（初等，$V_R$ 处，固定标记含 $h,\delta,\tau_d,\tau_e,F$ 各坐标与 $D,W'$）使
$$t_1=p(t)\in S_F,\quad t_2=p\circ t\in S_F,\quad t_1(p(a))=t_2(a)\ (a<h),$$
且新见证 $(d_2,e_2,b_0^2)$ 满足 $d_2=(p\restriction V_{\tau_d})\circ d$、$e_2=(p\restriction V_{\tau_e})\circ e$、$b_0^2=p(b_0)$，并保持整列 $E_m$、整张 $\Phi$、联合序列 $v$、源高度、$p(k),p(L)$ 的次序与封闭性。量词：$\forall$ 非空 $S_F$ $\forall$ 见证；$p$ 的存在只需一次实例化（**不用 AC**）。

**§3（L66–L70）。** $\exists a<\theta$ 使 $U_a=\{p(a):p\in\mathcal Q\}$ 在 $\theta$ 中无界（$\mathcal Q$ 为按序数标记定义的非空自嵌入族）；反证中用 HOD 正则性与 $T_c$ 的 HOD 平稳性取 $g$ 闭点 $\beta$，得 $p(\beta)=\beta$ 与 $p(\beta)\in T_{p(c)}$ 矛盾。

**§4（L84–L96）。** 对任意 $\lambda<h$，$\exists$ 某 $Y_a(X)$ 或 $Z_b(X)$ 的序型 $\ge\lambda$；$h$ 正则时得某项序型 $=h$ 从而 $X\twoheadrightarrow h$；$\nu=\operatorname{cf}^V(h)<h$ 时用共尾列 $f:\nu\to h$ 与"首个读数"合并成 $X\twoheadrightarrow h$；两种情形都给出 $\Theta(X)>h$。

### 2.2 `ProfileTests.md`

- **§2 计数（L32）。** 固定 $s,y$：对各 $i<\theta\le\tau$ 取第 $i$ 列的最小代表（$\le\tau$ 个），连同 BC 截断行共 $|\theta+1|$ 列，向量总数在 HOD 中 $\le\tau^{|\theta+1|}<\chi$。
  （所需前提：$\chi$ 在 HOD 中正则且强极限；$\tau=(2^h)^{\mathrm{HOD}}<\chi$；$\theta\le\tau$。）
- **整图匹配（L36–L40）。** 在好步骤上，对每个新长类 $z$ 存在 $W'$ 使 $\forall\beta\in K^+_{s,z}$：$S_{s,y,\alpha}(W)\cap\mathcal L=S_{s,z,\beta}(W')\cap\mathcal L$；前 $\alpha$ 个 $z$ 可取 $\beta=\alpha$。
- **§3（L45–L62）。** $m_B(\xi)=\min\{\operatorname{rank}(t):t\in V_h,\ B\cap V_\xi\in\mathrm{OD}(t)\}$，且
  $$(3)\qquad \sup_{\xi<h}m_B(\xi)<h\ \Longrightarrow\ B\in\mathcal L .$$
  （$h$ 正则用"共同界对每个 $t$"，$h$ 奇异用 $H_i$ 参数合并；全程序数最小／替代。）
- **§3 必要条件的弱形式（L64–L68）。** 对任一含尾段的弱正规 $N\in\mathcal W_h$：若 $\{\xi:m_B(\xi)<\xi\}\in N$ 则 $\sup_\xi m_B(\xi)<h$；故"无共同见证"的格满足 $\{\xi:m_{t_0}(\xi)=\xi\}\in N$。
- **§4 引理（L74–L82）。** 给定有限序数标记与任意高度下界，$\exists$ 足够高 $V_R$、$\exists p$（固定标记与 $h,\delta$，$\operatorname{crit}(p)<\delta$）使 $p\restriction h\notin\mathrm{OD}(V_h)$。
- **§4 定理（L84–L90）。** 每份实际见证 $\exists$ 另一份见证（可与原见证相同），保持整列 $E_m$、整张 $\Phi$、源高度和预先指定的有限个轮廓序数值，而其轮廓的序数作用 $\notin\mathrm{OD}(V_h)$（因而 $\notin\mathcal L$）。

### 2.3 `LocalProfileWidth.md`

- **§1（L9–L18）。** $\exists R_*$（只依赖 $h$）使 $\forall$ 极限基数 $\tau>R_*$，$V_\tau$ 用同一公式正确识别 $V_h$ 中的 OD 对象并比较首码；且在 $V_\tau$ 内对 $\delta<\beta<h$ 计算
  - $\theta(\beta)$ = HOD 中严格大于 $\beta$ 的最小基数（<h，且在 HOD 中正则）；
  - $\vec T(\theta,\delta)$ = 首码最早的 OD 序列，$\delta$ 个两两不交分量 $\subseteq\theta$，只含 $\operatorname{cf}^V(\cdot)=\omega$ 的点，且与每个 OD club 相交。
  **两个定义的公式只取显示的序数作参数**：不含 $h$、不含 $R_*$。
- **§2 逃逸引理（L30–L38）。** 若 $G\subseteq h\times h$ 属 $\mathrm{OD}(V_h)$ 且 $\forall a<h\ (a,t_0(a))\in G$，则 $\forall\lambda<h\ \exists a<h$ 使 $\operatorname{otp}G_a\ge\lambda$。
- **§2 加强（L42–L46）。** $\forall$ 上面被固定的 $\theta>\Theta(V_\eta)$，$\exists a<\theta$ 使 $\operatorname{otp}(G_a\cap\theta)=\theta$。
- **§3（L56–L68）。** $\forall\eta,\lambda<h\ \exists a\in[\eta,h)$ 使 $\operatorname{otp}\{t'(a):t'\in X_\eta\}\ge\lambda$；从而 $\Theta(X_\eta)\ge h$，进一步 $\Theta(X_\eta)>\operatorname{cf}^V(h)$。

### 2.4 `work/18_high_critical_external_height.md`

- **§1（L7–L15）。** $\forall\gamma<\delta\ \exists\min h_\gamma$，使 $\{q(h_\gamma):q\in\mathcal Q_\gamma,\ \text{源}>h_\gamma\}$ 无界（$\mathcal Q_\gamma$ = 固定 $\delta$、$\operatorname{crit}\in(\gamma,\delta)$ 的极限基数高度初等自图）。且 $h_\gamma>\delta$、$\gamma\mapsto h_\gamma$ 单调不减、$j(h_\gamma)=h_{j(\gamma)}$。
- **§2（L21–L29）。** 若 $q\in\mathcal Q_\gamma$ 为实际外移见证（$q[h_\gamma]\subseteq h_\gamma$，$h_\gamma<q(h_\gamma)$），则 $\gamma<\operatorname{crit}(q)\le\nu_\gamma:=\operatorname{cf}^V(h_\gamma)$；故 $\nu_\gamma<\delta\Rightarrow h_{\nu_\gamma}>h_\gamma$。

---

## 3. 逐条依赖清单（含是否用选择）

### 3.1 `ProfileOrbits`

| # | 行 | 步骤 | 依赖 | 用选择？ | 裁定 |
|---|---|---|---|---|---|
| O-1 | L31 | $S_F$ 由 $D,W'$ 与有限序数参数定义；BH+反射取标记与 $\gamma<\delta$，使 $p$ 固定 $S_F$ 整体；把 $h,\delta,\tau_d,\tau_e,F$ 坐标加入标记 | BH（`FixedTests` L13–L21）、反射 | 否（BH 标记用 $\rho_h(D)$ 等序数，取最小由序数良序） | 无误（小注：标记须含 $D,W'$） |
| O-2 | L33–L37 | $t_1=p(t)\in S_F$；$d_2=(p\restriction V_{\tau_d})\circ d$、$e_2=(p\restriction V_{\tau_e})\circ e$、$b_0^2=p(b_0)$、$t_2=p\circ t$ | $p$ 初等且 $p(\tau_d)=\tau_d,p(\tau_e)=\tau_e$（源高度已入标记） | 否 | 无误 |
| O-3 | L39 | 复合初等、固定 $\delta$、$\operatorname{crit}<\delta$、在 $V_h$ 上相同且映入自身；新高度 $p(k),p(L)$ 次序与封闭；配对/首坐标/高起点随 $p$ 保留；$t_2$ 满足 $F$ | 初等性保 $<$、$<$ 与封闭性；$p$ 固定 $F$ 输出 | 否 | 无误 |
| O-4 | L41–L50 | 递归核对：$b^2_m=p(b_m)\Rightarrow E^2_m=E_m\Rightarrow u^2_m=u_m\Rightarrow b^2_{m+1}=p(b_{m+1})$；$\Phi$ 与三列联合序列不变；$t_2\in S_F$ | $p$ 保 $\pi$、$d_2(u)=p(d(u))$、$p$ 单射 | 否 | 无误 |
| O-5 | L52–L56 | (1) $t_1(p(a))=t_2(a)$；$t_1$ 单射 ⇒ 可从 $(a,t_1,t_2)$ 读回 $p(a)$ | $t_1$ 为序数严格增函数 | 否 | 无误 |
| O-6 | L60–L62 | HOD 内由 $\{$ cf$^{\mathrm{HOD}}=\omega\}$ 造 $\delta$ 个两两不交平稳集：HOD 规范取首个 $f_\beta$；Fodor；$\theta$ HOD 正则不可数给共同界；"取前 $\delta$ 个" | HOD⊆ZFC（HOD 内 AC 是定理，非 $V$ 的 AC）；Fodor；$\delta<\theta$ | **否**（HOD 内取最小／取首个） | 无误（+小补丁：写明"规范良序首个"） |
| O-7 | L64 | 反射+标记使 $p$ 固定 $\vec T$；$\mathcal Q$ 由序数标记定义、非空（充分晚 $Q_i$ 固定 $R$ 及标记后限制） | 第十四轮尾列固定性；反射 | 否 | 无误 |
| O-8 | L66–L70 | $\exists a<\theta$ 使 $U_a$ 无界：否则 $g(a)=\sup U_a$ 为 HOD 函数；$\exists p\in\mathcal Q$，$c=\operatorname{crit}(p)$，取 $T_c$ 上 $g$ 闭点 $\beta$；$p[\beta]\subseteq\beta$；$T_c$ 元素在 HOD 有 $\omega$-共尾列（列在 $V$ 中）⇒ $p(\beta)=\beta$；$p(T_c)=T_{p(c)}$ 不交 ⇒ 矛盾 | 初等性；$\operatorname{crit}(p)<\delta$ 使 $c$ 是 $\vec T$ 指标；$c<p(c)$ | 否 | 无误 |
| O-9 | L70 末 | $U_a$ 序型在 HOD 与 $V$ 中均为 $\theta$；未对非 HOD 子集用 HOD 正则性 | 递增枚举由 $U_a$ 唯一决定（OD） | 否 | 无误 |
| O-10 | L84–L88 | 任意 $\lambda<h$：反设全 $<λ$ ⇒ 取最小 $b\in Y_a$ 编码 $U_a\hookrightarrow\lambda\times\lambda$ ⇒ $\theta$ 是 $V_{\lambda+\omega}$ 子集的满射像，与 $\theta>\Theta(V_{\lambda+\omega})$ 矛盾 | $\lambda\times\lambda\subseteq V_{\lambda+\omega}$；$\Theta(V_\xi)<h$（$h$ 封闭）；$\theta$ HOD 正则基数存在（$h$ 是 HOD 极限基数） | 否（$\min$ 是序数最小） | 无误 |
| O-11 | L90 | $h$ 在 $V$ 中正则 ⇒ 取 $\theta=h$；若全 $<h$ 则先对 $Z_b$ 取 sup 再沿 $Y_a$ 枚举取共同界 ⇒ 矛盾 | $h$ HOD 正则基数（$V$ 正则 ⇒ HOD 正则，见 §4.1 备注）；$h$ 基数 | 否 | 无误 |
| O-12 | L92–L94 | $\nu=\operatorname{cf}^V(h)<h$：$\lambda=\nu$ 取读数，前 $\nu$ 值分 $X_i$；对每个 $X_i$ 重用"任意 $\lambda$"结论（**须 P-1**）；$V$ 中取共尾列 $f$；每 $i$ 取"首个"读数，输出序号，合并得 $X\twoheadrightarrow h$ | 上述引理对任意有限 $F$ 一致成立；$\min$ 与"首个"是序数最小 | 否（$f$ 为单个实例化，非 AC） | 无误（+**P-1**） |
| O-13 | L96 | $t\restriction V_\eta$ 唯一决定 $t\restriction h$ ⇒ 固定 $t(\eta)=b$ 得 $X'$，截断在 $V_{\max(\eta,b)+\omega}$ 内，满射经截断分解时 $h$ 封闭性被违反 | $h$ 封闭；$\operatorname{rank}(t\restriction V_\eta)\le\max(\eta,b)+\omega$ | 否 | 无误 |

### 3.2 `ProfileTests`

| # | 行 | 步骤 | 依赖 | 用选择？ | 裁定 |
|---|---|---|---|---|---|
| T-1 | L9–L16 | $\mathcal L$ 与 $B_*$ 的关系；$\tau=(2^h)^{\mathrm{HOD}}<\chi$；$\mathcal L$ 允许有限 $V_h$ 参数与序数 | `SeparatorLimits` BN；`BoundedProfiles` L23；`FixedTests` BI | 否 | 无误（+**P-2** 视引用） |
| T-2 | L28–L32 | 第 1 步：把第 $i$ 列视为 $(W_{u,y}\times C_i)\times V_h$ 子集；$\Theta(\mathcal P(\cdot))<\delta$；$\le\tau$ 个最小代表；向量数 $\le\tau^{|\theta+1|}<\chi$；$U$ 完备性得 $K^+_{s,y}\in U$ | $\Theta<\delta$（`CofinalityMerge` (1)）；$U$ 是 $\chi$-完备正规测度；$\chi$ 强极限（**P-2**） | 否（HOD 规范取最小） | 条件成立（**P-2** 漏引） |
| T-3 | L34 | 第 2 步：按 BJ 比较 $\mathcal R$ 完整表；列 = 两份 BI + 一列虚位；$\theta<\chi$；再按 BC §3–4 取短类并、对角交、AR 删族 | BJ（`UniversalTrace` L9–L46）；BC §3–4；AR | 否 | 无误 |
| T-4 | L36–L40 | 整图匹配：好步骤上 $\forall z\in$ 长类 $\exists W'$ 使 $\forall\beta\in K^+_{s,z}$：$S\cap\mathcal L$ 相等；前 $\alpha$ 个 $z$ 取 $\beta=\alpha$ | J 表查询（正向/反向）；$K^+_{s,z}$ | 否 | 无误 |
| T-5 | L45–L52 | $m_B$ 定义；$m_B(\xi)\le\xi$、单调；仅需 (3) | 相对 OD 约定；截短 | 否 | 无误 |
| T-6 | L55–L60 | 共同 $t$ 情形：OD 的 $V_\eta\times V_\xi$ 关系表（按首码），$g(\xi)$ 编码行列，$Z=g_*D\in\mathcal W_h$，$R^*$ 由 BH 得 FixPar，$R^*\langle t\rangle=B$ | BM 的短证（`SeparatorLimits` L107–L112）；BH；$D$ 可数完备（含尾段） | 否 | 无误 |
| T-7 | L62 | 仅逐层有 $t_\xi\in V_\eta$：$h$ 正则用 $t\mapsto\sup S_t$ 反证；$h$ 奇异用 BO 的 $H_i$ 参数合并（$i<\nu$，"取首个代码"，$H_i$ 为全体正确答案的 $v$）；$\langle H_i\rangle\in V_h$ | BO（`SeparatorLimits` L98–L105）；$\max(\eta,\nu)+\omega<h$（$h$ 封闭） | 否（"首个代码"是序数最小；$H_i$ 由公式定义） | 无误 |
| T-8 | L64–L68 | 弱正规 $N$：$\{\xi:m_B(\xi)<\xi\}\in N\Rightarrow\sup m_B<h$（取 $g=m_B$ 的退缩化，模 $N$ 有界，单调性外推）；故"无共同见证"格满足 $\{m_{t_0}=\xi\}\in N$ | 弱正规定义（`SeparatorLimits` §5）；$N$ 含尾段；$m_B$ 单调 | 否 | 无误 |
| T-9 | L74–L82 | 引理：$p\restriction h\notin\mathrm{OD}(V_h)$。反证取 $\theta>\Theta(V_\eta)$ 被 $p_i$ 固定且 $\theta>$ 界；$Y_a$ 序型 $<\Theta(V_\eta)$；$g(a)=\sup Y_a<\theta$（HOD 正则）；得 HOD 中逐点控制 $p\restriction\theta$ 的函数；闭点矛盾（同 `ProfileOrbits` §3） | 第十四轮固定性；HOD 中 $\chi$ 正则；$\Theta(V_\eta)<h$；每个 $\delta<\theta<h$ 的 HOD 正则基数都被最终固定且**同一 $p_i$ 一次固定无界多个** | 否（"无界多个"由 $\operatorname{cf}^V(h)>\omega$ 的 $p_i$ 论证给出） | 无误（+小注 P-8/P-9） |
| T-10 | L80 | $\operatorname{cf}^V(h)>\omega$：否则对实际见证 $d$ 取 $h$ 的可数共尾列，$d(h_n)<h$（$d[h]\subseteq h$），$d(h)=\sup d(h_n)\le h$，与 $d(h)>h$ 矛盾 | $d[h]\subseteq h$（$d$ 把 $V_h$ 映入自身）；$d$ 对 $\omega$-上确界连续 | 否 | 无误（句子压缩，见 P-8） |
| T-11 | L84–L92 | 定理：$t\restriction h$ 的配对编码 $\in B_*$（$t\restriction h\in\mathrm{OD}(V_h)$ 时）；$p(B_*)=B_*$（$p(h)=h$）；$t_2$ 用 §2 复合见证；若 $t_2$ 也有 $B_*$ 码，则 $p(a)$ 由 $(t_1,t_2,a)$ 唯一读出 ⇒ $p\restriction h\in\mathrm{OD}(V_h)$，矛盾 | `ProfileOrbits` §2 的 (1)；BN；BH 闭包 | 否 | 无误 |
| T-12 | L92 | 多个候选的推论：先加有限份见证的源高度再同时后复合；公共轮廓集满足 FixPar；§3–4 原样 | §2 后复合保留每份见证；BH | 否 | 无误 |

### 3.3 `LocalProfileWidth`

| # | 行 | 步骤 | 依赖 | 用选择？ | 裁定 |
|---|---|---|---|---|---|
| L-1 | L9–L11 | $R_*$ 存在：码 $(\zeta,m,\vec a)$，按高度／公式码／长度／字典序（$<$序的初始段为集合），反射、替代收集最小码 | 反射；替代；序数良序 | 否 | 无误（+小补丁：绝对性理由） |
| L-2 | L13–L18 | $\theta(\beta)$、$\vec T(\theta,\delta)$ 在 $V_\tau$ 内且与 $V$ 一致；公式不含 $h,R_*$ | 见 §4.1 的绝对性核对 | 否 | 无误（+小补丁 P-5/P-6） |
| L-3 | L15 | $\theta(\beta)$ 存在 $<h$ 且在 HOD 中正则（后继基数）：$h$ 在 $V$ 中基数（$h$ 封闭）⇒ HOD 基数；$h$ 极限 ⇒ HOD 极限基数 | 封立性 $h$；HOD⊆$V$ | 否 | 无误（+小补丁：理由宜写出） |
| L-4 | L16 | $\vec T$ "只含 $\operatorname{cf}^V=\omega$ 的点" 与 "与每个 OD club 相交" 的 HOD 平稳性 | `ProfileOrbits` §3 构造；HOD-club ⊆ OD-club | 否 | 无误 |
| L-5 | L22–L28 | $d$ 的高源见证、$d[h]\subseteq h$、$d(\delta)=\delta$；$\beta$：$d(\beta)=\beta$ 无界；$d(\theta(\beta))=\theta(\beta)$、$d(\vec T)=\vec T$ | $\operatorname{cf}^V(h)>\omega$；初等性 + §1 的绝对定义 | 否 | 无误 |
| L-6 | L30–L38 | 逃逸引理：$G$ 定义参数 $v_0\in V_\eta$；$\theta>\max\{\delta,\Theta(V_{\max(\eta,\lambda)+\omega})\}$；$Y_a$ 序型 $<\theta$；$g=\sup Y_a<\theta$；$t_0(a)\in Y_a$ 用 $d(\theta)=\theta$；$g$ 闭点 $\rho\in T_c$；$d[\rho]\subseteq\rho$；$\operatorname{cf}^V(\rho)=\omega$ ⇒ $d(\rho)=\rho$；$T_c$ 与 $T_{d(c)}$ 不交 ⇒ 矛盾 | §1 绝对性；$T_c$ 的 HOD 平稳性；$\Theta(V_\cdot)<h$；$h$ 封闭 | 否 | 无误 |
| L-7 | L42–L46 | 加强：固定 $a$，保留"唯一给出关系且 $a$ 处截 $\theta$ 的行序型 $<\theta$"的输入；行长度集 OD 序型 $<\Theta(V_\eta)$；$i<\lambda_a$ 的列同样有界；HOD 正则合并不超过 $\theta$ | $V_\eta$ 的部分满射；$V_\eta$ 的秩界；HOD 正则 | 否 | 无误 |
| L-8 | L50–L61 | 局部分叉：$G^\eta$ 编码 $\in B_*$（$\in\mathrm{OD}(V_h)$）；$(a,t_0(a))\in G^\eta$；逃逸引理给行序型 $\ge\max(\lambda,2)$；$a<\eta$ 行是单点 ⇒ $a\in[\eta,h)$ | BN；FixPar（$S'$、截段 $t_0\restriction V_\eta\in V_h$） | 否 | 无误 |
| L-9 | L67 | $\Theta(X_\eta)>\operatorname{cf}^V(h)$：对每个 $\xi\ge\eta$ 取 $\lambda=2$，得 $t'$ 与 $t_0$ 首次不同位置 $\in[\xi,h)$；值域在 $h$ 中无界；满射到序型 $\ge\operatorname{cf}^V(h)$ | 初等嵌入的序数作用；$\Theta$ 定义 | 否 | 无误 |
| L-10 | L63 | 更精确：无界多个 $\theta<h$，$\exists\eta\le a<\theta$ 使 $\operatorname{otp}\{t'(a)<\theta\}=\theta$ | 上述加强式，$\theta$ 须先超过 $G^\eta$ 的低参数界 | 否 | 无误 |

### 3.4 `work/18_high_critical_external_height.md`

| # | 行 | 步骤 | 依赖 | 用选择？ | 裁定 |
|---|---|---|---|---|---|
| H-1 | L7 | $\mathcal Q_\gamma$ 的定义（固定 $\delta$，$\operatorname{crit}\in(\gamma,\delta)$，极限基数高度初等自图） | 第三轮合格图定义 | 否 | 无误 |
| H-2 | L9 | 归谬：对失败的 $\gamma$ 递归定义 $H_\gamma:\delta\to\mathrm{Ord}$（首 $\delta+1$，后继最小超越，极限取 sup），未失败填空集；$H=\langle H_\gamma\rangle$ 由 $\delta$ 唯一定义，故 $j(H)=H$ | 替代 + 超限递归；递归规则只用 $\delta$ 纯集合语言（失败性一阶） | 否（"最小超越"是序数最小） | 无误（+小补丁：一阶化写明） |
| H-3 | L11 | 取 $\Gamma>rank(H)$ 的 $j$-不动极限基数；$Q_i=j^i(j\restriction V_\Gamma)$；$Q_i(H)=H$；$c=\operatorname{crit}(Q_i)>\gamma$ ⇒ $Q_i$ 固定 $\gamma$ 与 $H_\gamma$；$Q_i\in\mathcal Q_\gamma$ | 第十四轮口径；$\kappa_i\to\delta$；$Q_i(\delta)=\delta$ | 否 | 无误 |
| H-4 | L13 | $Q_i(H_\gamma(c))=H_\gamma(Q_i(c))\ge H_\gamma(c+1)>Q_i(H_\gamma(c))$：前者由 $Q_i$ 初等，严格项由 $H_\gamma$ 定义（"严格超过前项和全部有定义的 $q(H_\gamma(c))$ 的最小序数"）以及 $\Gamma>H_\gamma(c)$ | $\Gamma$ 高于表秩；$H_\gamma$ 严格增；$Q_i$ 是"有定义的 $q$" | 否 | 无误 |
| H-5 | L15 | 所有图固定 $\delta$ ⇒ $h_\gamma>\delta$；$h_\gamma$ 单调不减；$j(h_\gamma)=h_{j(\gamma)}$ | 最小性；定义只依赖 $\gamma,\delta$ | 否 | 无误 |
| H-6 | L19 | 最小性给低限制的共同秩界；替代取一张"有无界多种延伸高度"的限制；该限制必 $q(a)<h_\gamma$（否则 $q^2$ 仍属原族，$q(h_\gamma)$ 无界） | 复合；最小性；限制的延伸 | 否（单个实例化） | 无误 |
| H-7 | L21–L25 | 若 $q[h_\gamma]\subseteq h_\gamma$ 且 $h_\gamma<q(h_\gamma)$，则 $\gamma<\operatorname{crit}(q)\le\nu_\gamma$：否则 $\nu_\gamma$ 长共尾列逐项取像，$q(h_\gamma)=\sup q(h)\le h_\gamma$ | 初等性 + $\operatorname{crit}(q)>\nu_\gamma$ 使 $q$ 固定 $\nu_\gamma$ | 否 | 无误 |
| H-8 | L27–L29 | $\nu_\gamma<\delta\Rightarrow h_{\nu_\gamma}>h_\gamma$：若不大于（等号），在新门槛 $\nu_\gamma$ 下取"有无界延伸的低限制 + 一张有外移的延伸" $q$，得 $\operatorname{crit}(q)>\nu_\gamma$ 又 $\le\nu_\gamma$ | H-6、H-7、$h$ 单调 | 否 | 无误 |

---

## 4. 精确缺口或反例

### 4.1 实质漏洞：0 条；反例：0 条

逐条做过的"攻击"及其结果（都未成立，因此无红灯）：

1. **`ProfileOrbits` §3 是否偷用 $V$ 的正则性于 $U_a$？** 没有：$U_a\in\mathrm{HOD}$，$\operatorname{otp}(U_a)$ 在 HOD 与 $V$ 中一致（递增枚举 OD）；$g=\sup U_a$ 是 HOD 函数；闭点只在 HOD 内取，$T_c$ 在 HOD 平稳；$\operatorname{cf}^V(\beta)=\omega$ 的共尾列属于 HOD，推理 $p(\beta)=\beta$ 在 $V$ 中做（$p$ 是 $V$ 的函数），**没有**对非 HOD 子集用 HOD 正则性（L70 末句明确承认这一点）。**成立**。
2. **$\theta=h$（$h$ 正则）时是否真的 HOD 正则基数？** 是：$h$ 在 $V$ 中基数（$h$ 封闭）⇒ HOD 基数（HOD⊆$V$，双射若在 HOD 也在 $V$）；$h$ 极限序数（绝对）⇒ HOD 极限基数；若 HOD 有共尾 $f:\mu\to h$，$\mu<h$，则 $f\in V$ 与 $V$-正则矛盾 ⇒ HOD 正则。**成立**（`ProfileOrbits` L90 未写理由，属 P-6 类小补丁）。
3. **$q[h_\gamma]\subseteq h_\gamma$ 是否会在 `18_high` §2 中漏掉？** 未漏：L21 是作为"实际外移见证"的假设写明的（"若 $q$ 是实际外移见证，$q[h_\gamma]\subseteq h_\gamma$ 且 $h_\gamma<q(h_\gamma)$"）。**成立**。
4. **`ProfileTests` §3 的 $h$ 奇异 $H_i$ 是否藏着"选一列 $t_\xi$"？** 没有：每 $i$ 取"首个能由某个 $v\in V_\eta$ 定义 $B\cap V_{f(i)}$ 的序数代码"（序数最小），$H_i$ 为全体正确答案的 $v$（公式定义），$\langle H_i:i<\nu\rangle$ 由替代成集。**成立**。
5. **`ProfileTests` §4 的"无界多个 $\theta$ 被**同一** $p_i$ 固定"是否成立？** 成立，但须先限定"充分晚"：设 $N_0$ 为固定 $R$、标记、反射高度的门槛。若所有 $i\ge N_0$ 的 $\Theta_i=\{\theta:Q_i(\theta)=\theta\}$ 都有界，则 $\operatorname{cf}^V(h)>\omega$ 给出共同界 $\xi^*<h$，取 $\theta\in\Theta$、$\theta>\xi^*$，则 $\theta\notin\Theta_i$ 对所有 $i\ge N_0$，与"每个 $\theta$ 最终被固定"（取 $\max(N(\theta),N_0)$）矛盾。**成立**（L80 未显式写"限定 $i\ge N_0$"，属 P-9）。
6. **`LocalProfileWidth` §1 的"与每个 OD club 相交"能否在 $V_\tau$ 内算对？** 能：$\theta<h$ ⇒ 任意 $C\subseteq\theta$ 的 $\operatorname{rank}\le\theta+1<h$ ⇒ $C\in V_h$ ⇒ 若 $C$ OD 则其最小码高度 $<R_*<\tau$；且 $\tau$ 极限基数 ⇒ $V_\tau$ 正确计算 $\mathrm{Sat}(V_\zeta)$（$\zeta<\tau$，秩 $\zeta+\omega<\tau$）；"闭无界"对子集绝对；$\operatorname{cf}^V(\beta)=\omega$ 对 $\beta<\theta$ 的见证 $f:\omega\to\beta$ 秩 $\beta+\omega<\tau$，也绝对。**成立**（L16 只写"闭无界性是绝对的"，不够，属 P-5）。
7. **逃逸引理的 $Y_a$ 是否依赖 $t_0$？** 不依赖：$Y_a$ 只由 $G$ 的定义参数 $v$、$i<\lambda$、$a$ 决定；$t_0(a)\in Y_a$ 用 $d(\theta)=\theta$ 保证 $d(a)<\theta$ 为"值 $<\theta$"，用 $(a,d(a))\in G$ 与 $\operatorname{otp}(G_a)<\lambda$ 保证有 $i<\lambda$ 命中。**成立**。
8. **`ProfileOrbits` §4 的 $Z_b$ 反向情形是否也能做成满射？** 能：若 $\operatorname{otp}Z_b=h$，枚举 $\langle x_\xi\rangle$，令 $f(t)=\min\{\xi:t(x_\xi)=b\}$；对每个 $\xi$ 有 $t$ 使 $t(x_\xi)=b$，且 $t$ 严格增 ⇒ $t(x_{\xi'})<t(x_\xi)=b$（$\xi'<\xi$）⇒ $f(t)=\xi$，故 $f:X\twoheadrightarrow h$。**成立**（L90 未细化，非每步都需补）。
9. **$\operatorname{rank}(t\restriction V_\eta)\le\max(\eta,b)+\omega$（`ProfileOrbits` L96 的截断界）？** 是：$t(\eta)=b$ 且 $t$ 初等 ⇒ 对 $x\in V_\eta$，$\operatorname{rank}(t(x))=t(\operatorname{rank}x)<t(\eta)=b$ ⇒ $t[V_\eta]\subseteq V_b$。**成立**。

### 4.2 需小补丁（10 条，均为"写清即可"，不改真值）

> 下列条文按"建议补的文字"给出；不属实质漏洞，不影响四篇结论。

- **P-1（`ProfileOrbits` L92）** — 最具误导性。请补："$X_i$ 是 $S_{F_i}$，$F_i=F\cup\{(a,y_i)\}$（正向）或 $F\cup\{(x_i,b)\}$（逆向）；对它按 $F_i$ **重新取标记**（含新增输出 $y_i$），使 §2 的 $p$ 固定 $F_i$ 的坐标，于是 $p(t),p\circ t\in X_i$，$(2)$ 对 $X_i$ 成立，再套 §4 的任意 $\lambda$ 结论。**不要**沿用原 $a$、原 $p$。"
- **P-2（`ProfileTests` L32）** — 漏引。请补："由 `TraceAtoms` L32（测度原子分支下 $\chi$ 在 HOD 中可测）、`ParentTrace` L5（$\forall\lambda<\chi\ 2^\lambda<\chi$）与 `BoundedProfiles` L23（$\tau<\chi$），在 HOD（ZFC）中 $\chi$ 强不可达，故 $\tau^{|\theta+1|}\le2^\tau<\chi$（$|\theta+1|\le\tau$）。"
- **P-3（`ProfileOrbits` L31）** — 标记来源。请补："标记还须包含 $D,W'$（经 BH(3) 的 FixPar，用 $\rho_h(D),\rho_h(W')$），以及对 $S_F$ 定义所需的序数（$n,\alpha,z$ 等）；这样 'p 固定 $S_F$ 整体' 才有依据。"
- **P-4（`ProfileOrbits` L62）** — 请补："$\vec T$ 在 HOD 中按规范良序取首个满足条件的分割"，使 L64 的"反射+标记使 $p$ 固定 $\vec T$"有显式的序数可定义依据。
- **P-5（`LocalProfileWidth` L16）** — 绝对性。请补三点："(i) $\tau$ 极限基数 ⇒ $V_\tau$ 正确算每个 $V_\zeta$（$\zeta<\tau$）的满足关系；(ii) $\theta<h$ ⇒ 任意 $C\subseteq\theta$ 有 $\operatorname{rank}\le\theta+1<h$，故 OD club 的最小码高度 $<R_*<\tau$，$V_\tau$ 枚举到全部 OD club；(iii) 对 $\beta<\theta$，$\operatorname{cf}^V(\beta)=\omega$ 的见证 $f\subseteq\beta\times\omega$ 秩 $<\beta+\omega<\tau$，也绝对。"
- **P-6（`LocalProfileWidth` L15）** — 请补："$h$ 封闭 ⇒ $h$ 在 $V$ 中是基数；HOD⊆$V$ ⇒ $h$ 在 HOD 中是基数；$h$ 极限序数（绝对）⇒ HOD 极限基数。于是 $\theta(\beta)\le\beta^{+HOD}<h$，且后继基数在 HOD 中正则。"
- **P-7（`LocalProfileWidth` L36）** — 请补："取 $\beta$ 为足够大的 $d$-不动点（$d$-不动点无界，因 $\operatorname{cf}^V(h)>\omega$ 可从任意起点迭代取可数上确界），令 $\theta=\theta(\beta)$，则 $\theta>\max\{\delta,\Theta(V_{\max(\eta,\lambda)+\omega})\}$。"
- **P-8（`ProfileTests` L80）** — 请把 $\operatorname{cf}^V(h)>\omega$ 的句子写成："若 $\operatorname{cf}^V(h)=\omega$，取 $h=\sup_n h_n$。$d$ 初等且 $d[h]\subseteq h$ ⇒ $d(h)=\sup_n d(h_n)\le h$（初等自图对 $\omega$-上确界连续），与 $d(h)>h$ 矛盾。"
- **P-9（`ProfileTests` L80）** — 请补："先取 $N_0$ 使 $i\ge N_0$ 的 $Q_i$ 固定 $R$、全部标记与反射高度；若所有 $i\ge N_0$ 的 $\Theta_i$ 有界，则由 $\operatorname{cf}^V(h)>\omega$ 得共同界，取更大的 $\theta\in\Theta$ 即与'$\theta$ 最终被固定'矛盾。故有 $i\ge N_0$ 使 $\Theta_i$ 无界；取该 $i$ 为 $p$。"
- **P-10（`work/18` L9）** — 请补："'失败' 是 $\forall h<t$、$\{q(h):q\in\mathcal Q_\gamma,\text{源}>h\}$ 有界，可写成纯集合公式（$\exists\beta\ \forall\tau>h\ \forall q$…），故 $\gamma\mapsto$"是否失败" 与 $H_\gamma$ 的递归都由 $\delta$ 一阶定义，$j(H)=H$。"

### 4.3 另需记录的两点（不是补丁，而是边界）

1. **`ProfileOrbits` L25 / L100 的量词界限**：文中只说"$S_F\twoheadrightarrow h$ 与 $\Theta(S_F)>h$"，**没有**声称 $S_F$ 中任意给定轮廓是孤立点或被排除；L102 的局部正面结论（实际孤立点 $\Rightarrow$ 落入候选格）也不与主定理冲突，因为主定理说的是全格，不是局部邻域。此边界应在引用时保持。
2. **`LocalProfileWidth` L40 "由 BH、BN，$t_0$ 不属于整图检验的 $\mathcal L$"**：需先注意 $t_0$ 的序数作用 $\notin\mathrm{OD}(V_h)$（§2），而 $\mathcal L$ 的元素都可由 $\mathrm{OD}(V_h)$ 的低参数＋$V_h$ 参数定义；这一步是 BN 的反向，成立，但 $V_h$ 对 $t_0$ 作参数的情形不受影响（$t_0$ 本身是 $V_h$ 子集而非 $V_h$ 元素），与 `ProfileTests` §1 的 $\mathcal L$ 定义一致。

---

## 5. 是否建议 Gemini 升级汇报给 GPT

**建议：常规归档（非红灯），但把 P-1 与 P-2 作为"可引用性补丁"一并转给 GPT。**

理由：

1. 四篇的**主结论**与核查清单上每一条都通过（§1.1），**无实质漏洞**；不应当以"红灯预警"打断 GPT 第十六轮。
2. **P-1** 是唯一一处"若照字面读会显得犯循环"的地方（`ProfileOrbits` §4 奇异情形对子格 $X_i$ 的重用）；GPT 第十六轮正在引用 `LocalProfileWidth` 的逃逸引理与轮廓下界，建议在给 GPT 的审计中把这一句写成明确指引，避免 GPT 自己回头重推时误判。
3. **P-2** 是纯引用缺失（`ProfileTests` §2 的 $\tau^{|\theta+1|}<\chi$ 需要 $\chi$ 在 HOD 中可测/强极限）；上游 `TraceAtoms` L32、`ParentTrace` L5、`BoundedProfiles` L23 已自足，只需补引。
4. P-3–P-10 是常规行文补丁，可在下一轮批量改；**不改变任何结论**。
5. 本报告**没有**推翻任何第十五轮结论；`work/17` §2/§9/§10 所记的独立缺口（$(CW_\alpha)$、候选分离、$L1$、$U$-分支、`SPLIT`）**仍然未决**，不在本报告范围内。

---

## 附：本报告未做／未声称的事

- 未重证第十四轮尾列最终固定性（按已接受状态引用）。
- 未重证上游比较秩保护（No-Berkeley 引理 2/3）与 `SeparatorLimits` BN/BO。
- 未重审 `ProfileOrbits.lean` 与 `ProfileOrbits.md` 的逐一对应（属子任务 N）。
- 未审计第八轮无界分支、第九轮可分割分支、$(CW_\alpha)$、BK/BF 的 $\mathcal B_*$ 分离构造；对其未作任何否定或确认。
- **不证明 $\mathsf{ZF}(j)$ 不一致，也不证明其一致。**
- 未触碰第十六轮"统一短表 / 辅助种子 / 固定外图"方向；未读 `work/gpt_log/`。
