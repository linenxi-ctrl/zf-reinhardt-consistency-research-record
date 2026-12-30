# 子代理 V：第 21–22 轮逐行深审（6 篇；核心 `OrderedReadings`）

日期：2026-12-28
执行：ds-v-round21-22（DeepSeek 侧翼 V）
任务书：`work/25_deepseek_round4_tasks.md` §二.V（配合必读 `work/24_deepseek_round3_summary.md`）
被审文件：`01_主线/FirstMovement.md`、`01_主线/ShortRows.md`（第 21 轮）；`01_主线/OrderedReadings.md`、`01_主线/SuccessIndices.md`、`01_主线/RecordClubs.md`、`01_主线/ParentIntervals.md`（第 22 轮）

---

## 0. 开工检查、边界与自检

- **Skill 检查**：本会话 `available_skills` 目录列出的全部是 Windows 沙箱诊断、DSH 文档、HOI4 模组、Office/PPT、游戏逆向、Blender 视频管线等与本任务无关的 skill；**没有任何集合论 / 序数 / 定理审计类 skill**，故本报告未加载任何 skill，未调用任何 MCP 服务器；只用 `read`、`grep`、只读的 `pwsh` 列表/检索命令逐行核对。
- **只读边界**：全程**未修改** `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 的任何文件；只写本文件 `work/ds_V_round21_22_audit.md`。
- **防撞车**：未读取 `work/gpt_log/`；分析只使用第 21–22 轮六篇 + 其直接上游（`RightMap`、`OrbitCover`、`HitGaps`、`OrbitLag`、`FixedRanks`、`TestChain`、`AdaptiveCover`、`03_辅助/Marginal`、`05_Lean形式化/FirstMovement.lean`）及第 24 轮 `SharpPrediction`/`PredictionClosure`（**只为核对 V3 下游接口是否真的能接上**，未触碰第 25–27 轮任何文件或开放问题）。未新建/修改任何 Lean 文件；`FirstMovement.lean` 仅只读旁证。
- **不越界声明**：本报告**不证明** $\mathsf{ZF}(j)$ 不一致，也**不证明**其一致。下文"成立 / 已核"均指：在被审文件引用的**已接受上游前提**（第十四轮尾固定性、第三轮 $h$ 的封闭性、比较秩保护、两图 $d,e$ 的构造、HOD 理论）之下，该句的纸面推导在该文当前上下文中成立。"红/黄/绿"严格按任务书 §一.5。

---

## 1. 结论总览

### 1.1 红 / 黄 / 绿（按篇）

| 文件 | 轮次 | 红 | 黄 | 总评 |
|---|---:|---:|---:|---|
| `01_主线/FirstMovement.md` | 21 | **0** | **0** | 全绿。局部补足 ⟺ 全体基础图上的读数不等式、$+2$ 边界的来源与逆命题均核对成立 |
| `01_主线/ShortRows.md` | 21 | **0** | 4（V-Y1..V-Y4，均为补写） | 无选择公理依赖；$\lambda$ 条真实历史由最小代码确定性生成；整行排除、$\tau$ 的宽度论证成立 |
| `01_主线/OrderedReadings.md` | 22 | **0** | 3（V-Y5..V-Y7，均为补写） | **V1/V2/V3 全部判绿**；比较事件代数 ZF 可良序、超滤子递归无需选择且不漏事件；$\nu,\sigma$ 与填充宽度成立 |
| `01_主线/SuccessIndices.md` | 22 | **0** | 2（V-Y8、V-Y9，措辞） | 标签列、$\chi$ 的界与共尾度成立 |
| `01_主线/RecordClubs.md` | 22 | **0** | **0** | 逐行核对成立；§4 阿列夫不动点限制与其否定的诚实范围均无误 |
| `01_主线/ParentIntervals.md` | 22 | **0** | 2（V-Y10、V-Y11，一处推理跳步、一处措辞） | 二分、相邻父秩间隔、$\mu=\sigma$ 后继基数下的全部结论成立 |

### 1.2 三个核心对抗点的一行判决

- **V1（比较事件代数上的超滤子）**：**绿**。$\mathcal B$ 由可良序的生成元经有限布尔表达式编码良序化（无选择）；按该良序的正反两步递归**每步都保持有限交性质**（两个方向失败合并见证会破坏旧 FIP，这是原文自己的句子，正确）；极限步取并保持 FIP；终态 $\mathcal U$ 是 $\mathcal B$ 上的**真超滤子**（决定每个 $B\in\mathcal B$、排除全部有限集）；初始含全部余有限集、比较常值列的事件是有限/余有限集，故标准整数比较不需额外扩张。**没有漏掉非主/退化事件**；$\mathcal U$ 只作用于 $\mathcal B\subseteq\mathcal P(\omega)$，未对 $\mathcal P(\omega)$ 使用超滤子引理。见 §4.3.1。
- **V2（共初性与宽度 $\sigma$）**：**绿（含两条补写）**。$\nu$ 在 $I,P,S$ 中相同、$\omega\le\nu<\kappa$、$\nu$ 正则；$\sigma$ 的"$\le h$ 被零元组表统一挡住"用 (3) 成立；"$Y\in M$ 共初 ⟺ $|Y|^M\ge\sigma$"的满射像论证成立；$\operatorname{cf}^V\sigma=\nu$ 与"填充生成共初首秩的标签最小覆盖宽度恰为 $\sigma$"成立。见 §4.3.2。
- **V3（重编号不变性与投影等价）**：**绿**。$r(\Phi(x))=r(x)-1$ 及迭代 $r(\Phi^k(x))=r(x)-k$ 成立；$\{A(x)\}\equiv\{\Phi(h),v,\Phi(x)\}$ 的三投影证明在补齐"引理 G 用两次"后完全成立；由此 (6) 的读数公式与 (7) 成立；**第 24 轮 `SharpPrediction` 所用的 $\{a(F(s))\}\equiv\{v,\Phi(h),\Phi(a(s))\}$ 经 $a(t)=A(q(t))$ 恰好是 (6) 的实例，接口可接上**（附核对，见 §4.3.3 与 §4.7）。见 §4.3.3。

### 1.3 是否建议申请升级汇报给 GPT

**不建议以"红灯"名义升级**：0 条红灯，未发现会影响第 22–26 轮地基的实质漏洞。建议把 11 条黄灯（下文 §4）作为"可引用性补丁"按优先级转交 Gemini；其中最高优先级的三个是：**V-Y6**（`OrderedReadings` 三投影处需写"引理 G 用两次"）、**V-Y1**（`ShortRows` §2 递归上界的存在性）、**V-Y10**（`ParentIntervals` §2 的 $s_\xi\in C$ 推理来源）。这三条都不改变真值，只是防误读。

---

## 2. 精确命题与量词

（每一小节给被审文件主要命题的精确形式；"⟹"均为 ZF 内可证，$M=\mathrm{HOD}$，$\kappa=\mathrm{crit}(j)$。）

### 2.1 `FirstMovement.md`

设 $h$ 封闭、$h>\delta$、$R=R(h)$；基础图 $p:V_R\to V_R$ 初等，固定 $\delta,h$ 及给定有限 $F\subset h$ 各项，$\operatorname{crit}(p)<\delta$。对非空有限 $A\subset I$ 定义
$L_p(A)=\min\{n<\omega:\exists x\in A\ p(\Phi^n(x))\ne\Phi^n(x)\}$（L11）。

- **(FM-1)**（L18–22）对每张基础图 $p$，$L_p(A)$ 是有限自然数，且 $L_p(A)=\min_{a\in A}L_p(a)$、$L_p(A)\le L_p(h)$。
- **(FM-2)**（L24–27）$\Gamma$ 为足够高的 $j$-不动极限基数，$p_i=Q_i\restriction V_R$，$Q_i=j^i(j\restriction V_\Gamma)$；对固定 $A$，$L_i(A)\to\infty$（未定义项填零），不要求 $L_i(A)$ 关于 $i$ 单调。
- **(FM-3)**（L40 的 (1)、L44 的 (2)、L50 的 (3)）固定同一有限标记 $F\subset h$。若
  $$T_{m+1}(A)\le_F T_m(A)\cup B,\tag{1}$$
  则 $\forall j<\omega\ T_{m+1+j}(A)\le_F T_m(A)\cup T_j(B)$；且若 $L_p(A)>m$，则
  $$L_p(A)\ge m+1+L_p(B).\tag{3}$$
- **(FM-4)（逆命题，L54）**：若对**每张固定 $F$ 的基础图**都有"$L_p(A)>m\Rightarrow L_p(A)\ge m+1+L_p(B)$"，则 (1) 成立。即：一致在全体 $F$-固定基础图上测试 $\iff$ 局部补足 (1)。
- **(FM-5)**（L62–64 的 (4)）：设 $G$ 为可读全超滤子前缀 + 任意低输入的 OD 规则，$b$ 为其化简表 $g$ 的附加秩（与命中时刻 $n$ 无关）。则
  $$\forall n\ \bigl[n\text{ 命中}\ \Rightarrow\ \exists i_0<\omega\ \forall i\ge i_0\ L_i(u_0)\ge L_i(b)+n+2\bigr].\tag{4}$$
- **(FM-6)**（L69–72）：若 $G$ 有无穷多次命中，则 $L_i(u_0)-L_i(b)\to+\infty$（差按整数算）；"$\forall^\infty$"为除有限多项外。
- **(FM-7)**（L80–84）：有限个真实首秩 $a_0,\dots,a_k$ 与各自标记的局部补足，位置 $m_j$，则 $\forall^\infty i\ L_i(a_0)\ge L_i(a_k)+\sum_{j<k}(m_j+1)$。

### 2.2 `ShortRows.md`

固定 $\kappa=\operatorname{crit}(j)$，$\lambda<\kappa$ 为无限正则基数（后面再由构造定出）。

- **(SR-1)**（L9–13）：选图前把要定界的 OD 部分函数扩大为 $g:I^{<\omega}\times h\rightharpoonup I$（含有限元组所有长度），它是一个集合；对每张 $g$ 取首定义代码 $c_g$ 并让 $T$ 为全部代码共同严格上界（选图前完成）；$b_g=\rho_h(U^e_{\pi(k,d(c_g))})\in S$。固定 $F$ 后 (2)（L23–25）与 (3)（L30–32）成立。
- **(SR-2)**（L29–32）：$Y\subseteq I$、$Y\in\mathrm{HOD}$、$|Y|^M\le h$ $\Rightarrow$ $\exists b\in S$ 使 $\forall y\in Y$，$\Phi(y)\le_* b$ 且 $\forall^\infty i\ \ell_i(y)\ge\ell_i(b)+1$（**不要求同一尾界对全体 $Y$**）。
- **(SR-3)**（L39–40）：$a\prec b:\iff\forall^\infty i\ \ell_i(a)>\ell_i(b)$ 是严格传递关系；每个 $HOD$ 小集内的子族有上界（逐 pair，尾界可依赖点）。
- **(SR-4)**（L43–47）：$\mathcal L=\{(\ell_i(x))_{i<\omega}:x\in I\}\subseteq{}^\omega\omega$ 按最小实现首秩良序后序型 $<\kappa$。存在最小序数 $\lambda$ 使 $S$ 中有一条长度 $\lambda$ 的无界列；$\lambda$ 是**无限正则基数**且 $\lambda<\kappa$。**不存在任何 $\lambda<\kappa$ 的共尾缩短**；$\lambda$ 由（4）与 $\operatorname{cf}^V$ 论证确定。
- **(SR-5)**（L47）：递归选 $a_\xi\in S$ 严格支配 $\{s_\xi\}\cup\{a_\eta:\eta<\xi\}$（取最小可行序数），得严格 $\prec$-链 $a_0\prec a_1\prec\cdots\prec a_\lambda$（无上界）。对每个 $a_\xi$ 取最小可行代码生成一行实际历史 $(E^\xi_n,u^\xi_n,w^\xi_n)$，$u^\xi_0=a_\xi$。
- **(SR-6)**（L51–54 的 (4)）：
  $$\forall b\in S\ \exists \xi_b<\lambda\ \forall \xi\ge\xi_b\ \forall N<\omega\ \exists i\ge N\quad \ell_i(a_\xi)\le\ell_i(b).\tag{4}$$
- **(SR-7)**（L66–86，§4）：对每个固定 OD 规则 $G$，存在 $\xi_G<\lambda$，使得对每个 $\xi\ge\xi_G$：
  1. 只读任意有限个较早行截至下标 $0$ 的前缀及低输入：不能猜中 $a_\xi$，也不能猜中本行任一父秩；
  2. 本行读到 $n$ 为止的完整超滤子前缀、另允许有限个较早行分别读到 $m\le n+1$：不能猜中任何 $w^\xi_k\ (k\ge n)$ 或 $u^\xi_{k+1}\ (k\ge n)$；
  且 (L82–86) 只读本行的规则有统一行界 $\exists\xi_G<\lambda\ \forall\xi\ge\xi_G\ \forall n\ \forall v\in V_h\ \forall k\ge n\ G(\vec E^\xi\restriction(n+1),v)\ne w^\xi_k$。任意长度 $<\lambda$ 的规则列有共同行界（正则性）；不能合并任意 $\lambda$ 条（常值规则反例）。
- **(SR-8)**（L91–107，§5）：若链还满足 (6) $\forall\eta<\xi<\lambda\ \ell_i(a_\eta)-\ell_i(a_\xi)\to+\infty$，则 §4 两项中的早行前缀长度限制全部取消。两种充分条件：（i）$\lambda>\omega$，取下标 $\omega\cdot\xi$；（ii）$S$ 中每个首秩都允许某条规则无穷多次命中，用 OrbitLag §5–6 的 $R_m$ 与 §1(3) 逐级构造。两种构造都在集合上普通递归，不依赖选择。
- **(SR-9)**（L111–123，§6）：$\tau=\min\{|Y|^M:Y\in M,\ Y\subseteq P,\ Y\text{ 含一条 }\lambda\text{-链的全部首秩}\}$，则
  $$h<\tau\le |P|^M,\qquad \operatorname{cf}^V\tau=\lambda<\kappa.\tag{7}$$
  若 $\tau$ 在 $M$ 中奇异，令 $\gamma=\operatorname{cf}^M\tau$，则 $\gamma$ 在 $M$ 中正则且 $\operatorname{cf}^V\gamma=\lambda$；未证 $\gamma>h$，未证 $\lambda>\omega$。
- **(SR-10)**（L129–134，§7）：只读本行前缀的规则化为 $g$ 后用代码 $c_g$；在 $V$ 中覆盖共尾多行的最短 OD 规则列长度恰为 $\lambda$；成功代码列最终避开每个 HOD 中大小 $\le h$ 的代码集。

### 2.3 `OrderedReadings.md`

固定 $I=[h,H)$，$H=H(h)$，$\Phi:I\to P$，测试列 $p_i$，$\ell_i(x)=L_{p_i}(\{x\})$。

- **(OR-1)（比较代数，L10–18）**：对 $x,y\in I$，$m,n\in\mathbb Z$，
  $$E(x,y,m,n)=\{i<\omega:\ell_i(x)+m\le \ell_i(y)+n\}.$$
  $\mathcal B$ 为全部 $E(x,y,m,n)$ 与全部有限集生成的布尔代数。按"最小表达式代码"给 $\mathcal B$ 一个良序（不要求为 OD）；沿此良序递归决定 $B$ 或 $\neg B$（保持 FIP），极限取并，得 $\mathcal U\subseteq\mathcal B$：
  $\forall B\in\mathcal B$ 恰有 $B$ 或 $\neg B\in\mathcal U$，不含有限集，含全部余有限集，$\mathcal U$ 是**集合参数**、秩 $<\kappa$。
  $R=(\{\ell(x)+m:x\in I,m\in\mathbb Z\}/{\equiv_{\mathcal U}},\le_{\mathcal U})$ 是**全序**；记 $r(x)=[\ell(x)]$，$\le$ 与平移相容；$\forall$ 标准整数 $k$：$r(x)>k$。
- **(OR-2)**（L20–30）：$r(\Phi(x))=r(x)-1$（(1)）；若有限非空 $A\subseteq I$、$y\le_* A$，则 $r(y)\ge\min_{a\in A}r(a)$；等价的有限集合有同一最小读数；$(r(u_n),r(w_n))=(r(a)-n,r(a)-n-1)$（(2)）。
- **(OR-3)**（L35–40）：对任意固定 OD 表 $g:I^{<\omega}\times h\rightharpoonup I$，
  $$g(\vec x,t)=y\ \Rightarrow\ r(y)\ge\min\big(\{r(b_g)+1\}\cup\{r(x):x\in \operatorname{ran}\vec x\}\big).\tag{3}$$
  每格单独由余有限事件推出，**未取无穷多事件的交**。
- **(OR-4)**（L42–46）：OD 双射 $f$（$I$ 的两个子集间）有常界 $D$，$r(x)<D$ 或 $r(f(x))<D$ $\Rightarrow r(f(x))=r(x)$。
- **(OR-5)**（L50–56，§3）：共初指 $\forall z\in I\ \exists x\in X\ r(x)<r(z)$；$I,S,P$ 共初；$\nu$ = 共初列最小长度；$\nu$ 为无限正则基数，$\omega\le\nu<\kappa$，且 $\lambda\le\nu$（$\lambda$ 为 §2.2 (SR-4) 的旧最小无上界长度；未证相等）。
- **(OR-6)**（L60–68 的 (4)）：$\sigma=\min\{|Y|^M:Y\in M,\ Y\subseteq I,\ Y\text{ 共初}\}$，$\mu=|P|^M$；
  $$h<\sigma\le\mu,\qquad Y\in M,Y\subseteq I\ \Rightarrow\ (Y\text{ 共初}\iff |Y|^M\ge\sigma).\tag{4}$$
- **(OR-7)**（L72–74 的 (5)）：$\operatorname{cf}^V\sigma=\nu$；且任何 $I$ 中严格下降共初列最终避开所有 $|Z|^M<\sigma$ 的 $Z\in M$。
- **(OR-8)（§4）**：$c(x)=\pi(H+1,x)$，$A(x)=\rho_h(U^e_{\pi(k,d(c(x)))})$，$v=\rho_h(U^e_{d(H+1)})$；要求 T 超过全部 $\pi(H+1,x)$ 后 $A(x)\in S,v\in I$；并有
  $$\{A(x)\}\equiv\{\Phi(h),v,\Phi(x)\}\tag{6前}$$
  $$r(A(x))=\min\{r(\Phi(h)),r(v),r(x)-1\};\tag{6}$$
  对 $Y\subseteq P$、$Y\in M$、$|Y|^M=\sigma$ 及其中从第一项就 $r(x_\xi)<\min\{r(\Phi(h)),r(v)\}$ 的长 $\nu$ 严格下降共初列 $x_\xi$，令 $a_\xi=A(x_\xi)$，得同一对图的实际历史列：
  $$r(a_\xi)=r(x_\xi)-1,\quad r(u^\xi_n)=r(x_\xi)-n-1,\quad r(w^\xi_n)=r(x_\xi)-n-2.\tag{7}$$
  标签的 HOD 覆盖宽度恰为 $\sigma$（小于 $\sigma$ 有共同下界，等于 $\sigma$ 由上述构造可达；只算输入标签）。

### 2.4 `SuccessIndices.md`

- **(SI-1)**（L9–24）：$q:\sigma\to P$ 为 $M$ 中单射；先取长 $\nu$ 的共初列；递归令 $i_\xi$（$\xi<\nu$）为满足"$r(q(i))$ 严格低于：该共初列第 $\xi$ 项、所有此前 $r(x_\eta)$、$r(\Phi(h))$、$r(v)$"的最小 $i<\sigma$；$x_\xi=q(i_\xi)$，$a_\xi=A(x_\xi)$。则
  $$j<i_\xi\Rightarrow r(q(j))>r(x_\xi),\quad r(a_\xi)=r(x_\xi)-1,\quad r(u^\xi_n)=r(x_\xi)-n-1,\quad r(w^\xi_n)=r(x_\xi)-n-2.\tag{1}$$
  $i_\xi$ 严格递增、共尾于 $\sigma$；$B_\xi=r(x_\xi)$ 严格下降且共初。
- **(SI-2)**（L28–46，§2）：对固定 OD 规则 $G$，允许告知本行标签 $i_\xi$、$x_\xi$、任意有限 $j\le i_\xi$，$\exists\xi_G<\nu$ 使 $\forall\xi\ge\xi_G$：(i) 仅再加有限个较早行首超滤子时不能猜中 $a_\xi$ 或本行任一父秩；(ii) 再加本行到 $n$ 的前缀与较早行到 $m\le n+1$ 的前缀时，任何 $n$ 都不能猜中 $w^\xi_k\ (k\ge n)$ 或 $u^\xi_{k+1}$。并声明：若在每个 $i$ 有一致 OD 代码表 $F_i\in M$、$|F_i|^M\le|i|^M$，上述排除同时适用 $F_{i_\xi}$ 内全部规则（L44）。
- **(SI-3)**（L50–62，§3）：$\theta\le\mu$、$p:\theta\to P$ 为 $M$ 中单射；按 $t<\theta$ 索引的 OD 规则表可自由选 $t$ 时，对第 $n$ 步任何命中输出 $y=w^\xi_n$ 或 $u^\xi_{n+1}$，充分晚行
  $$r(p(t))\le r(y)=B_\xi-n-2.\tag{3}$$
  等号版：固定 $\vec z,y$，$t_*$ 为满足某 $l<h$、$g(p(t_*),\vec z,l)=y$ 的最小索引，则充分晚行
  $$r(p(t_*))=r(y).\tag{4}$$
  $t_*$ 无须是真实超滤子前缀下的命中；对原表任意真实命中 (3) 仍成立。若 $\theta=\sigma,p=q$，则 $t>i_\xi$；任意 $M$ 中另一单射 $p$ 亦有 $t>i_\xi$（充分晚）。
- **(SI-4)**（L66–74，§4）：$\chi$ = 使存在 $HOD$ 代码集（$M$ 中大小 $\chi$）在共尾多行上各有某表某步成功的**最小 HOD 基数**（表的输入为本行末父秩与任意低序号；可等价换成完整前缀+未来右秩）。则
  $$\sigma\le\chi\le\mu,\qquad \operatorname{cf}^V\chi=\nu.\tag{5}$$
  且从最小族在共尾多行各选一个成功代码（如最小索引），所选代码集的最小 HOD 覆盖宽度恰为 $\chi$。
- **(SI-5)**（L78，§5）：直接反证可用的局部条件（在同一对图上对 $(i_\xi,u^\xi_n,n)$ 列出候选序数集、每格 HOD 大小 $\le|i_\xi|^M$、共尾多行各含 $w^\xi_n$，则矛盾；对 $a_\xi$ 仅标签同理）；尚未从两图推出这种上界。

### 2.5 `RecordClubs.md`

固定选出的同一列 $i_\xi<\sigma$（$\xi<\nu$），不随下列函数/闭无界集重选；$M$ 内计数、$V$ 内读数与下标界。

- **(RC-1)**（L9–19 的 (1)）：对任一 OD 部分函数 $F:\sigma^{<\omega}\times h\rightharpoonup\sigma$，
  $$\exists\xi_F<\nu\ \forall\xi\ge\xi_F\ \forall\vec j\in i_\xi^{<\omega}\ \forall t<h\quad F(\vec j,t)\ne i_\xi.\tag{1}$$
  允许把 $V_h$ 低输入先分层编号成 $t<h$。严格小于 $i_\xi$ 是本质的：若允许输入 $i_\xi$ 本身，恒等映射就破坏 (1)。
- **(RC-2)**（L25–37 的 (2)）：$\rho_\xi=|i_\xi|^M$，$\theta_\xi=(\rho_\xi^+)^M\le\sigma$；只看 $i_\xi>\rho_\xi$ 的行。若对每个无限 M-基数 $\rho<\sigma$ 给定一致的 OD 部分函数族
  $f_\rho:((\rho^+)^M)^{<\omega}\times V_h\rightharpoonup(\rho^+)^M$，则充分晚行
  $$\vec j\in i_\xi^{<\omega},\ v\in V_h,\ f_{\rho_\xi}(\vec j,v)\downarrow\ \Rightarrow\ f_{\rho_\xi}(\vec j,v)<i_\xi.\tag{2}$$
  特例：对任一一致 OD 选择的 $M$ 中闭无界集 $C_\rho\subseteq(\rho^+)^M$，在 $i_\xi>\rho_\xi$ 的充分晚行 $i_\xi\in C_{\rho_\xi}$。
- **(RC-3)**（L41–52 的 (3)）：若 $\sigma=(\rho^+)^M$，则充分晚行对所有 $C\in M$ 闭无界 $C\subseteq\sigma$ 有 $i_\xi\in C$；并对任意固定 OD 结构 $\mathfrak A$（论域 $\sigma$、固定可数编号的一阶语言、解释按编号 OD）有
  $$\forall^\infty_{\xi<\nu}\quad \mathfrak A\restriction i_\xi\prec\mathfrak A.$$
- **(RC-4)**（L56–60 的 (4)）：对 $M$ 中 $\alpha\mapsto\aleph_\alpha^M$（取值 $<\sigma$ 部分）用 (1)，得若充分晚的 $i_\xi$ 是 $M$ 中基数，则 $i_\xi=\aleph_{i_\xi}^M$；故若有共尾多行是 $M$ 的初始序数，则 $\sigma$ 以下有共尾多 $M$-阿列夫不动点。否则 §2 一直适用但 $\theta_\xi$ 仍可变；未无条件推广到 HOD 极限基数。
- **(RC-5)**（L62）：未证明逆命题："每条共尾列被某个 $M$ 闭无界集在共尾多行漏掉"；也不声称只靠 $\operatorname{cf}^V\sigma=\nu$ 可替代 (3)。

### 2.6 `ParentIntervals.md`

- **(PI-0)**（L5）：前半仅假设 $\sigma=(\rho^+)^M$；§3 另加 $\mu=|P|^M=\sigma$。
- **(PI-1)**（L9–13 的 (1)）：设 $F$ 为固定 OD 规则，从"该次允许的输入（不含自由索引）"给出 $\beta<\sigma$。则充分晚行的任何真实命中必须
  $$t>\beta.\tag{1}$$
  （本行标签与任一成功索引之间可取到 $F$ 对应的 $C$ 点。）
- **(PI-2)**（L19–24，§2）：**二分**（不需要后继基数假设）：
  - 若 $\exists B\in\mathcal R$ 使 $\{B-n:n<\omega\}$ 在 $\mathcal R$ 中共初，则存在一条真实历史 $a$（取决于 $B$，不取决于规则），使每条 OD 规则只有有限多个未来命中；
  - 否则每个 $B$ 都有 $D\in\mathcal R$ 使 $D\le B-n$ 对一切标准 $n$ 成立；选首次越界标签时对每个先前 $B_\eta$ 加这种下界作额外要求，可保持 $\forall\eta<\xi\ \forall m<\omega\ B_\xi<B_\eta-m$（(2)）。此时可读任意多个早行的任意有限长有限前缀；只使用 $\mathcal U$ 上的序关系，不提升为原数列的最终逐点不等式。第一支只有 $\nu=\omega$ 时可能；两支条件互斥；第二支未排除"免于无穷命中"的历史。
- **(PI-3)**（L30–38，§3）：若 $\mu=\sigma=(\rho^+)^M$，取 $M$ 中双射 $p:\sigma\to P$，$t^\xi_n=p^{-1}(u^\xi_n)$。充分晚行
  $$i_\xi<t^\xi_0<t^\xi_1<\cdots<\sigma,$$
  且对每个固定 $C\in M$ 闭无界 $C\subseteq\sigma$，**每个**相邻开区间 $(t^\xi_n,t^\xi_{n+1})$ 及 $(i_\xi,t^\xi_0)$ 都含 $C$ 的点；对每个 $C$ 只有一个行号界（不按 $n$ 取上确界）。
- **(PI-4)**（L40–44）：若在 §2 第二支中选列（条件 (2) 成立），则充分晚时对所有 $\eta<\xi$ 与 $m$，$t^\eta_m<t^\xi_0$；令 $s_\xi=\sup_n t^\xi_n$，则
  $$s_\xi<\sigma,\quad \operatorname{cf}^V s_\xi=\omega,\quad \forall\text{固定 }C\in M\ (s_\xi\in C\text{ 在尾段}),\quad s_\eta\le t^\xi_0\ (<s_\xi),\ s_\xi>i_\xi.$$
  父秩编号各列彼此不交，$s_\xi$ 严格递增且共尾 $\sigma$。
- **(PI-5)**（L46）：结论的条件性：尚有未排除的"被每规则无穷命中且行内所有相邻间隔被每个固定 HOD club 穿透"的排列；未证 $\mu=\sigma$、未证 $\sigma$ 必为 HOD 后继基数。

---

## 3. 依赖清单（含是否用选择）

### 3.1 共享底座（六篇共同）

| 依赖 | 出处 | 用途 | 是否用选择 |
|---|---|---|---|
| ZF + $j:V\to V$ 非平凡初等（纯集合语言，含带 $j$ 分离/替代） | 项目公理 | 全部 | 无 AC/DC |
| 第十四轮固定性：$F=j\restriction V_\Gamma$，$Q_i=j^i(F)$，$Q_i(j^i x)=j^{i+1}x$，$\forall\alpha<\Gamma\,\exists N\,\forall i\ge N\ Q_i(\alpha)=\alpha$ | `TestChain.md` L116–122 | 尾固定测试列 $p_i$、$L_i(A)\to\infty$；$R,h,\delta,\Gamma$ 选择 | 否（尾序列最小反例，ZF 内） |
| 第三轮两图 $d,e$：$d\restriction V_h=e\restriction V_h=s$，$h<k=d(h)<L=e(h)$，$k,L$ 封闭；源高余量 | `AdaptiveCover.md` §二、§三、§四 | $\Phi$、$D_x$、$U^e$、$S$、种子区间 | 否（替代取"有界延伸"的最小出现，ZF） |
| 封闭高度 $h$ 的封闭性（$\Theta(V_\xi)<h$；$h>\delta$） | `AdaptiveCover.md` L30–32 | 分层编码 $t<h$、包装低输入 | 否 |
| 比较秩保护、$\Phi$、定理 O/P、$D_x$ 的 $\Phi(x)\in I$、引理 G（两投影固定 ⇒ 超滤子固定） | `RightMap.md` §§1–3；`03_辅助/Marginal.md` §一 | 贯穿 | 否（No-Berkeley 引理 2/3 + 对角论证） |
| 定理 Q：$\{u_n\}\equiv\{r_0,\dots,r_n\}$、$\{w_n\}\equiv\{r_1,\dots,r_{n+1}\}$ | `OrbitCover.md` | 首秩历史、$L_i$ 计算 | 否 |
| 提升引理、$T$ 代码界（对全部 OD 表取首代码上界） | `HitGaps.md` §§1–2 | ShortRows 表族、$b_g$ | 否（替代取代码上确界） |
| $S$ 的种子族与局部等价、$R_m$ | `OrbitLag.md` §§1–6 | 真实首秩、$b'$、$b_g\in S$、§5(6) 构造 | 否 |
| 引理 G、定理 K（超滤子前缀消去） | `Marginal.md`、`FixedRanks.md` | ShortRows §3、OrderedReadings §2 | 否 |
| HOD $\models$ ZFC（HOD 内选择、规范良序） | ZF 定理 | $M$ 内取双射/满射/规范枚举 | **不是** V 中 AC；仅 HOD 内部定理 |

### 3.2 各篇额外依赖与选择使用

- **`FirstMovement.md`**：依赖 RightMap §2–3（O、P、$c_B$、$C_B$）、RightMap §5（下界轨道 $z_n$ 使 $L_p(A)$ 有限）、OrbitCover 定理 Q（$L_p(u_0)$ 计算）、HitGaps §1–2（$b$）。**无** $AC/DC$：有限 $F$ 固定，$A$ 有限；"取足够高 $\Gamma$"存在性由反射与 $j$-不动点（可数迭代取上确界）给出；$p_i$ 为固定列。对 $i$ 的 $\forall^\infty$ 与"取任意晚 $i$"都只是存在性见证，不做可数选择。
- **`ShortRows.md`**：在共享底座上加 `OrbitLag` §6（$S$ 定义、附加秩换真实首秩）、`FixedRanks` §4 定理 K、`HitGaps` §1 对**全部 OD 表**取代码上界（含 $I^{<\omega}$ 的有限元组表；表族作为 $I^{<\omega}\times h\times I$ 子集是集合，首代码集是序数集，替代取上确界给 $T$，**无选择**）；$\lambda$ 链构造只用"$\lambda$ 最小 ⇒ 任意大小 $<\lambda$ 的集合可枚举为 $<\lambda$ 列并有上界"（**无 $\mathrm{DC}_\lambda$**：每步取最小可行序数首秩，序数集合最小元存在）；$\lambda$ 条真实历史不是同时选，而是由每个 $a_\xi\in S$ 的最小可行代码确定性生成（**无 AC**）；$\tau$ 的最小性在基数（序数）上取最小元。
- **`OrderedReadings.md`**：共享底座 + `ShortRows` §1（表与 $S$）+ `ShortRows` §2 的 $\lambda$ 论证 + `OrbitCover` 定理 Q。专门检查：**$\mathcal U$ 的递归只用固定良序上的一步二选一（由 FIP 的确定性质决定）与序数递归，无选择**；$\nu$、$\sigma$ 的构造每步取"最小可行序数首秩"（序数最小元），双射/满射在 $M$ 内由 HOD 选择取得（**HOD 定理，不是 V 中 AC**）；$c(x)$ 的 $T$ 界用替代取上确界。**全文没有对 $\mathcal P(\omega)$ 用超滤子引理**（原文明说 L5）。
- **`SuccessIndices.md`**：依赖 `OrderedReadings` §1–4（$r$、$(\nu,\sigma)$、$q$、$A(x)$、式 (4)/(6)/(7)）、`ShortRows` §1–3（提升表、前缀化）、`OrbitCover` 定理 Q。无 AC/DC：$i_\xi$ 取最小 $i$；利用 $\mathcal U$ 上的离散性（整数列取商严格差 $\ge1$）避免稠密性假设；$\chi$ 的最小族枚举用 $M$ 内规范枚举。
- **`RecordClubs.md`**：依赖 `SuccessIndices` §1（$i_\xi,B_\xi$）、`OrderedReadings` (4)、`ShortRows` 表提升、`FixedRanks` K（低输入分层）。无 AC/DC：所有"规范的第一张满射"是 $M$ 的规范良序（HOD 内选择）；$\vec j,l$ 每项都 $<i_\xi$，由 §1 的 $F$ 排除，不需要选见证。
- **`ParentIntervals.md`**：依赖 `SuccessIndices` §§1–3（$i_\xi$、自由索引界 (3)/(4)）、`RecordClubs` §2–3（$(i_\xi)$ 列、闭无界集）、`FirstMovement` (4)（读数下界）、`OrbitLag`（$S$ 与 $b$）。无 AC/DC：第一支的 $a$ 由 $B$ 存在性取，$m$ 依赖规则；第二支的 $D$ 由"按最小实现序数取下界"；$p$ 为 $M$ 中双射。

---

## 4. 逐行核查：绿、黄灯与伪漏洞

> 说明：引用格式 `文件名:行号` 均按 2026-12-27/28 当前工作区文件行号；引文为节选，方括号内为我的评注。

### 4.1 `FirstMovement.md`（绿，0 黄）

**(A) 局部补足 ⇔ 全体基础图上的自然数不等式（L40–54）——核对成立。**
- (1)→(2)（L42–46）：对 (1) $T_{m+1}(A)\le_F T_m(A)\cup B$ 施加 $\Phi$ 得 $T_{m+2}(A)\le_F T_{m+1}(A)\cup\Phi[B]$，再并入 $T_{m+1}(A)$ 并用 (1) 把多出的 $T_{m+1}(A)$ 代回 $T_m(A)\cup B$，归纳得 $T_{m+1+j}(A)\le_F T_m(A)\cup T_j(B)$。**此处不漏基础图**：所有 $\le_F$ 均固定同一 $F$，定理 P 的完整证明适用（L36“必须使用定理 P 的完整证明。枚举位置低于固定新边缘秩的图的临界点，所以应用定理 P 不会增加新的低标记”）。
- (2)→(3)（L48–52）：若 $L_p(B)=0$，前提 $L_p(A)>m$ 直接给 $L_p(A)\ge m+1$；若 $L_p(B)=b\ge1$，取 $j=b-1$，(2) 给 $T_{m+b}(A)\le_F T_m(A)\cup T_{b-1}(B)$，而 $p$ 固定 $T_m(A)$（$L_p(A)>m$）与 $T_{b-1}(B)$（$L_p(B)=b$ 的定义），故 $p$ 固定 $T_{m+b}(A)$，即 $L_p(A)>m+b$，从而 $L_p(A)\ge m+b+1=m+1+L_p(B)$。**核对要点**：不要求 $L_i$ 关于 $i$ 单调（L28），只用固定单个 $p$。
- 逆命题（L54）：若对**每张固定 $F$ 的基础图**都有 (3)，取任意 $p$ 固定 $T_m(A)\cup B$（即 $L_p(A)>m$、$L_p(B)\ge1$），则 $L_p(A)\ge m+1+L_p(B)\ge m+2$，故 $p$ 固定 $T_{m+1}(A)$，即 (1)。**"不丢基础图条件"**：这里的 $p$ 正是 $P_F$ 的任意元素（固定 $\delta,h$ 与 $F$），前提 (3) 的量化覆盖它与任意 $B$；原文 L54 的"在固定 $T_m(A)\cup B$ 的图上有 $L_p(B)\ge1$"只是 $L_p(B)>0$ 的定义（$p$ 逐点固定 $B$），不是额外假设。结论"一致使用 $F$ 的全体测试给出了局部补足的充要条件。仅检查 $p_i$ 的尾段则只取到必要条件"（L54）正确。
- **$+2$ 的来源（L58–66）**：命中第 $n$ 步给出 $g(u_n,i)=w_n$（HitGaps §1 (1)），提升引理给 $\Phi(y)\sqsubseteq\{b,\Phi(x)\}$（HitGaps (3)），由此对 $A=\{u_0\},B=\{b\}$ 有 $T_{n+2}(u_0)\le_* T_{n+1}(u_0)\cup\{b\}$（即 (1) 在 $m=n+1$；OrbitLag §3 的 "n 命中 ⇒ n+2∈D" 把命中搬到 $m=n+1$）。由 (3) 得 $L_i(u_0)\ge (n+1)+1+L_i(b)=L_i(b)+n+2$。**$+2$ 不是笔误**：$+1$ 来自 (3) 中的 $m+1$，$m=n+1$ 来自"命中第 $n$ 步 → 局部补足在 $n+1$"，两个 $1$ 来源不同。文本只断言下界 $\ge$，未声称不可改进到 $+1$；以现有证明不能去掉任何一个 $1$。**核对成立**。
- (4) 后的"若某 $r$ 有任意晚 $i$ 满足 $L_i(u_0)\le L_i(b)+r$，则每个命中 $n+2\le r$"（L66）与"无穷多个命中 ⇒ 差按整数算 $\to+\infty$"（L68–72）：对 $n$ 是"足够晚"的命中，把 (4) 的 $i_0$ 与"任意晚 $i$"的存在取交集（两个无限集交集非空：一个是尾段，一个是无限；取足够大的 $N$）即得；无选择。
- L74 的"每组见证该次局部补足的 $F_n$ 中至少有一点被 $p_i$ 移动"：若 $p_i$ 逐点固定整数个 $F_n$，则回到 (3) 得 $L_i(u_0)\ge n+2+L_i(b)$，与 $L_i(u_0)<n+2+L_i(b)$ 矛盾；正确。

**(B) §4 有限/无穷比较（L80–84）**：对有限条边取 $i$ 的共同尾界（有限多个尾界取最大），用 $L_i(a_0)\ge L_i(a_k)+\sum(m_j+1)$；例子 $f_j(i)=\lfloor i/2^j\rfloor$ 是纯数值例（L86 明说不是集合论见证）。无误。

**结论**：`FirstMovement.md` 逐行成立，**0 红 0 黄**。

### 4.2 `ShortRows.md`（绿 + 4 黄）

#### 绿：核对要点

1. **表族是集合、共同高度界 $T$ 存在（L9–13）**。核对两点：(i) $I=[h,H)$ 是序数区间、$h$ 是集合，故 $I^{<\omega}\times h$ 是集合，全体部分函数 $g:I^{<\omega}\times h\rightharpoonup I$ 是 $\mathcal P(I^{<\omega}\times h\times I)$ 的子集，**是集合**（无需 AC）；(ii) 原文引 `HitGaps` §1 的"取首定义代码 $c_g$…替代给出所有代码的共同严格上界 $T$"——对**全体 OD 表**（含带任意高序数参数者）取各自的最小定义代码，代码是序数、指标集是集合，替代/分离给出上确界 $T$，**不需要选择**，也不因参数高而失败（$T$ 取在全部表之后，而不是先固定一个高度）。
2. **$b_g\in S$ 的机制（L13）**：$b_g=\rho_h(U^e_{\pi(k,d(c))})$；$c=c_g\in(H,T)$，$c_g>H$（填充）且 $c_g<T$，故在 `OrbitLag` §6 的 $S$ 定义区间内；稳定种子区间（`HitGaps` §1 要求"稳定高于 $d(T),b_0$ 的初始序数以内"）使 $S$ 中每个 $b_g$ 有良序商且 $b_g\in P$。**核对成立**。
3. **零元组小集引理 (SR-2)（L29–33）**：对 $Y\in M,|Y|^M\le h$，在 $M$ 内取满射 $f:h\to Y$，零元组表 $g(\varnothing,t)=f(t)$ 是 OD（$f\in M$ 由序数参数定义），(1) 对 $r=0$ 给 $\{\Phi(f(t))\}\le_{\{t\}}\{b_g\}$，(2) 给每个 $t$ 一条尾界 $\ell_i(f(t))\ge\ell_i(b_g)+1$；原文明确"不要求同一尾界对全体 $Y$ 有效"（L33），因此只需逐点。"空集任取 $b$"正确（$S$ 非空）。
4. **$\lambda$ 的存在、正则、$\lambda<\kappa$（L43–47）**：$\mathcal L\subseteq{}^\omega\omega$ 按"最小实现首秩"良序的序型 $<\kappa$ 的论证是 L43 原文那段：若序型 $\ge\kappa$，取单射 $f:\kappa\to{}^\omega\omega$，$j(f)\restriction\kappa=f$，$r=j(f)(\kappa)\in\omega^\omega$ 是实数故 $j(r)=r$，且 $r\in\operatorname{ran}(j(f))=j(\operatorname{ran}f)=\operatorname{ran}f$（$\operatorname{ran}f$ 全由被 $j$ 逐点固定的实数组成，故 $j(\operatorname{ran}f)=\operatorname{ran}f$），于是 $r=f(\alpha)$ 某 $\alpha<\kappa$ 与 $j(f)$ 单射、$j(f)(\kappa)=r$ 矛盾。**这一步成立**（原文"由初等性 $r\in\operatorname{ran}f$"压缩了 $j(\operatorname{ran}f)=\operatorname{ran}f$ 这一步，见 V-Y2）。由此任何长度 $\ge\kappa$ 的严格 $\prec$-链会给出 $\kappa$ 个互异读数序列（不同读数类必有不同 $\ell(x)$ 函数，故无需选代表即得单射），与 $\mathcal L$ 的良序序型 $<\kappa$ 矛盾，得 $\lambda<\kappa$。**没有 DC**：递归每步只取最小可行序数。
5. **§2 链递归（L47）**：每步需求集 $D=\{s_\xi\}\cup\{a_\eta:\eta<\xi\}$ 的基数 $<\lambda$（$\xi<\lambda$、$\lambda$ 无限基数）。由 $\lambda$ 的最小性，**任何大小 $<\lambda$ 的子集可枚举成 $<\lambda$ 的列，故有 $\prec$-上界**；取其中最小序数者 $a_\xi$ 即可。**无 $\mathrm{DC}_\lambda$**。（证明未写，见 V-Y1。）
6. **$\forall b\in S\ \exists\xi_b\ \forall\xi\ge\xi_b\ \forall N\ \exists i\ge N\ \ell_i(a_\xi)\le\ell_i(b)$（L51–52）**：由 $b$ 不是上界，存在 $\xi_b$ 使 $a_{\xi_b}\not\prec b$，即 $\neg\forall^\infty\ell_i(a_{\xi_b})>\ell_i(b)$，故有无穷多 $i$ 使 $\ell_i(a_{\xi_b})\le\ell_i(b)$；对 $\xi\ge\xi_b$ 用 $a_{\xi_b}\prec a_\xi$（链传递）得 $\ell_i(a_{\xi_b})>\ell_i(a_\xi)$ 最终，代入得无穷多 $i$ 有 $\ell_i(a_\xi)\le\ell_i(b)$。**核对成立**（$\forall^\infty$ 与 $\exists^\infty$ 的互换只是 $\neg$ 的展开，无选择）。
7. **§4 (5)/(整行排除)（L66–79）**：已逐项核对三个最容易错的环节：
   - **(5) 的读数 $A-m$、$A-m-1$**：由定理 Q 的 $u^\xi_m\equiv T_m(a_\xi)$，取 $\ell_i$ 的 $\min$ 得 $\ell_i(u^\xi_m)=\min_{x\in T_m(a_\xi)}\ell_i(x)=\ell_i(a_\xi)-m$（因 $\ell_i(\Phi^k(a))=\ell_i(a)-k$，需 $m<\ell_i(a)$，即 $\ell_i(a)>m+1$ 之等）；再 $\ell_i(w^\xi_m)=\ell_i(\Phi u^\xi_m)=\ell_i(u^\xi_m)-1$。**核对成立**。
   - **两情形的下界**：第 1 种输入 $\ell_i(a_\eta)\ge A+1$（$\eta<\xi$ 的 $a_\eta\succ a_\xi$，整数差 $\ge1$ 由 L18 的离散性），故 (2) 的 min 至少 $A+1$，不能输出 $\ell_i(a_\xi)=A$；第 2 种本行末父秩 $\ell_i(u^\xi_n)=A-n$，早行末父秩 $\ge A+1-(n+1)=A-n$，而目标 $w^\xi_k\ (k\ge n)$ 或 $u^\xi_{k+1}$ 读数 $\le A-n-1$，与 (2) 的 $\ge A-n$ 冲突。**核对成立**。
   - **$(4)$ 的取 $i$**：$A=\ell_i(a_\xi)\le\ell_i(b_g)$ 的 $i$ 可选任意晚（L52 的 $\forall N\exists i\ge N$），再与有限个尾界要求（固定本次输入、表 (2) 的充分晚、$p_i$ 固定相关标记）取交；尾段间及与无限集相交非空。**无隐藏选择**。
8. **§5 两构造（L100–107）**：条件 1 的 $\omega\cdot\xi$ 下标 $<\lambda$（$\lambda$ 无限基数且 $\xi<\lambda$）且共尾；步数差用有限步尾界合并（对每个固定 $k$ 合并 $k$ 个 $\forall^\infty$）。条件 2 用 `OrbitLag` §5–6：$S$ 中 $a_\eta$ 有最小 $b$ 使 $R_m(a_\eta,b)$ 无穷多 $m$；由 (SR-2) 对 $\{b,s_\xi\}$ 取共同上界 $c$，$a_\xi=c$；对 $R_m(a_\eta,b)$ 施加 $\Phi$ 得 $R_{m+1}(a_\eta,c)$；$R_m$ 无穷多次 + FirstMovement §2 (3) 给 $\ell_i(a_\eta)-\ell_i(a_\xi)\to+\infty$。极限步/第 0 步按 §2 取最小上界（基数 $<\lambda$）。**无选择**。
9. **§6 $\tau$ 与 (7)（L111–121）**：$h<\tau$ 用 (3)（若 $|Y|^M\le h$ 则 $\exists b\in S$ 使所有 $y\in Y$ 有 $y\prec b$，与链无上界矛盾；**注意 $\forall^\infty$ 尾界可逐点依赖 $y$，原文 L33 已澄清**）；$\tau\le|P|^M$ 取 $Y=P$（$P\in M$）；$\operatorname{cf}^V\tau=\lambda$ 的上下界（用 $q:\tau\to Y$ 的 $M$ 双射，$q[\beta+1]$ 的 $M$ 大小 $<τ$ 故不共初 ⇒ $d_\xi=q^{-1}(a_\xi)$ 最终越过每个 $\beta<\tau$；反向用 $\lambda$ 正则合并短共尾列的界）核对成立。**奇异 $\tau$ 的 $\operatorname{cf}^V\gamma=\lambda$** 双向比较正确（详见 V-Y4 的省略说明）。
10. **§7（L129–134）**：$c_\xi$ 的"最小成功代码"由序数最小元；"成功代码列最终避开 HOD 小代码集"的合并规则（先低输入枚举集、再套表执行）是固定 OD 规则；"仅知列长 $<\kappa$ 不能把任意非一致外部列编号成 OD 表"是诚实限制。

#### 黄灯（补写即可）

- **V-Y1（`ShortRows.md` §2 L47）**：原文"递归取 $a_\xi\in S$ 严格支配 $s_\xi$ 及此前全部 $a_\eta$。每次需求的长度小于 $\lambda$，取最小可行首秩即可。"缺一句**为什么"长度小于 $\lambda$"就有上界**：由 $\lambda$ 的最小性（每个长度 $<\lambda$ 的列都有上界）＋把 $<\lambda$ 大小的集合按基数枚举成长度 $<\lambda$ 的列（一次存在性，不用 AC）。建议在 L47 加："任何大小 $<\lambda$ 的子集可枚举为长度 $<\lambda$ 的列，由 $\lambda$ 的最小性有严格上界；取其中最小序数者。"另可用传递性省去"此前全部"：只需支配 $a_{\xi-1}$ 与 $s_\xi$。
- **V-Y2（`ShortRows.md` §2 L43–45）**：\(\mathcal L\) 的良序序型 $<\kappa$ 推出 $\lambda<\kappa$ 的桥接需写明：严格 $\prec$-链给出互异的读数类，而互异读数类给出互异的未商序列 $\ell(x)$（无需选代表），故得到 $\kappa$ 个互异序列（若 $\lambda\ge\kappa$）与 $|\mathcal L|<\kappa$ 冲突；$\lambda$ 的基数和正则性分别由"重新编号"和"奇异则取共尾子列"给出。同理 `OrderedReadings` L52 的 $\nu<\kappa$（V-Y7）可复用同一句。
- **V-Y3（`ShortRows.md` §3 L60）**：化简表 g 的存在性段落取"正确反射该定义的高度及充分晚的高图 $Q_j$ 固定该高度、序数参数、低序号和全部末父秩"。需补一句：因 $Q_j$ 的 $\Gamma$ 取在 $R(h)$ 以上（固定 $R,h,\delta$ 已蕴含 $\Gamma>R(h)>H(h)$），故**所有末父秩 $x\in I\subseteq H(h)$ 与反射高度都 $<\Gamma$，尾固定性给出充分晚的 $Q_j$ 逐点固定它们**。否则读者会疑"$x$ 可能 $\ge\Gamma$"。
- **V-Y4（`ShortRows.md` §6 L123）**："若 $\tau$ 在 $M$ 中奇异，……$\operatorname{cf}^V\gamma=\lambda$，由沿 $M$ 中严格递增共尾映射双向比较得到。"建议补两行：$f:\gamma\to\tau$ 为 $M$ 中严格递增共尾；$V$ 中 $g:\lambda\to\tau$ 共尾，令 $h(\xi)=\min\{\eta<\gamma:f(\eta)>g(\xi)\}$ 得 $h$ 共尾于 $\gamma$，故 $\operatorname{cf}^V\gamma\le\lambda$；反向 $f\circ g$ 给 $\ge$。均在 ZF 内（取最小元），不用 AC。

### 4.3 `OrderedReadings.md`（核心对抗；V1/V2/V3 全绿，3 黄）

#### 4.3.1 V1（比较事件代数上的超滤子）——**判绿**，逐点核对如下

1. **为何在 ZF 下可良序（L14）**：生成元集合为 $\{E(x,y,m,n):(x,y,m,n)\in I^2\times\mathbb Z^2\}$，下标集 $I^2\times\mathbb Z^2$ 由序数区间 $I$ 与可数集 $\mathbb Z^2$ 组成，可良序；"全部有限集"（即 $[\omega]^{<\omega}$）可数，也可良序。有限布尔表达式是这些标号的有限树/有限序列，有限序列在良序字母表上可按长度+字典序良序（ZF 内，对有限长度不需要 AC）；对每个布尔代数元素取**最小表达式代码**，代码是序数，故 $\mathcal B$ 有良序，序型是某个序数。**没有**要求读数列或该良序 OD（L14 明说）。**核对成立**。
2. **超滤子递归每步保持 FIP（L16）**：从"含全部余有限集"的族 $F_0$（FIP，因余有限集的有限交余有限非空）出发，按 $\mathcal B$ 的良序枚举；到 $B$ 时，若 $F\cup\{B\}$ 仍有 FIP 则加 $B$，否则加 $\neg B$。原文给出的合法性论证正确：若两个方向都失败，取 $F_1,F_2$ 有限子族使 $\bigcap F_1\cap B=\varnothing$、$\bigcap F_2\cap\neg B=\varnothing$，则 $F_1\cup F_2$ 的有限交空，违反旧 FIP。**每一步的二选一由"FIP 成立与否"这一确定性质决定，不是选择**；递归沿固定良序进行，ZF 的序数递归足够。
3. **极限步（L16）**：极限 $\delta$ 处取并。任一有限子集只用到有限多个阶段，取这些阶段的最大值（序数良序、有限 max）即落在某个早阶段的 FIP 族中，故并仍有 FIP。**核对成立**。
4. **终态 $\mathcal U$ 是真超滤子（L16）**：每个 $B\in\mathcal B$ 被恰好决定一次（其两个方向不可能都进，否则与 FIP 冲突），故 $\forall B\in\mathcal B$，恰有 $B$ 或 $\neg B\in\mathcal U$。$\mathcal U$ 是**滤子**（对有限交封闭、向上封闭）：若 $B,C\in\mathcal U$ 而 $B\cap C\notin\mathcal U$，则 $\neg(B\cap C)\in\mathcal U$，与 $B\cap C\cap\neg(B\cap C)=\varnothing$ 违反 FIP；向上同理。**不含有限集**：初始含全部余有限集，若有限 $F\in\mathcal U$ 则其补 $\omega\setminus F$ 亦初始在 $\mathcal U$，交为空，矛盾。（原文只写"不含有限集"和"生成滤子"，上述是它隐含的全部内容。）**因此 $\mathcal U$ 是 $\mathcal B$ 上非主超滤子**；因为 $\mathcal B$ 包含全部有限集，非主性自动。
5. **是否漏非主/退化事件**：不漏。$\mathcal B$ 含全部有限集及其补（余有限）与所有比较事件；$\mathcal U$ 决定 $\mathcal B$ 的每个元素（L16 明言"每个元素或其补集恰有一个属于它"）；**$\mathcal B\subsetneq\mathcal P(\omega)$ 无妨**（L16 明言未要求 $\mathcal B=\mathcal P(\omega)$、不产生定义在全体实数上的选择算子）。退化事件：$\varnothing$（被 $\neg\varnothing=\omega$ 排除）、$\omega$（初始余有限）、单点/有限（被排除）、余有限（被纳入）全部处理。**无遗漏**。
6. **全序与平移、整数比较（L18）**：$R$ 由 $\{[\ell(x)+m]\}$ 模 $\mathcal U$ 相等构成；对任意 $a,b$，比较集 $\{i:a(i)\le b(i)\}\in\mathcal B$（对 $a=\ell(x)+m,b=\ell(y)+n$ 就是 $E(x,y,m,n)$），$\mathcal U$ 以超滤子性二选一，得全序；反对称由 $\{a\le b\}\cap\{b\le a\}=\{a=b\}\in\mathcal U$；传递由 $\{a\le b\}\cap\{b\le c\}\subseteq\{a\le c\}$ 及 $\mathcal U$ 向上封闭；平移保序由逐点保序。**离散性**：若 $[a]>[b]$，则 $\{i:a(i)>b(i)\}\in\mathcal U$，而 $a(i),b(i)\in\mathbb Z$，该集上 $a(i)\ge b(i)+1$，故 $[a]\ge[b]+1$（这一"严格差至少为 1"后面 `SuccessIndices`/`ParentIntervals` 反复用到，**正确且是对整数列取商所特有，不是假设稠密**）。
7. **每个 $r(x)$ 大于任意标准整数（L18）**：由 FirstMovement L26（固定 $x$，$\ell_i(x)\to\infty$），对固定 $k<\omega$，集合 $\{i:k\le\ell_i(x)+m\}$ 余有限（在 $\mathcal B$，因余有限集由有限集成补生成）故属于 $\mathcal U$；其补集 $\{i:\ell_i(x)+m\le k\}$ 有限，不含于 $\mathcal U$。故 $k<r(x)+m$，即 $r(x)>k$（对 $m$ 适当）。原文括注"可把常值列加入代数，新增比较都是有限或余有限事件"亦不必要但正确。**核对成立**。
8. **$\mathcal U$ 的秩（L16）**：$\mathcal U\subseteq\mathcal B\subseteq\mathcal P(\omega)$，$\operatorname{rank}(\mathcal U)\le\omega+2<\kappa$（$\kappa>\omega$ 为临界点）。**核对成立**。原文"$\mathcal U$ 是一个集合参数，秩低于 $\kappa$"不需要额外前提。
9. **是否用超滤子引理**：否。全文只在一个**已良序的布尔代数**上沿良序做一次实例化递归；没有把 $\mathcal P(\omega)$ 良序、没有对未良序集合族同时取元素、没有用 BPI。**核对成立**。

**V1 总判**：**绿**。最易错的三个环节（代数可良序、极限步 FIP、$\mathcal U$ 是滤子且不含有限集）逐一成立；原文措辞上只有"由有限交性质及逐点整数序给出全序"略去"$\mathcal U$ 是滤子"的中间检查（V-Y5），不构成漏洞。

#### 4.3.2 V2（共初性与宽度 $\sigma$）——**判绿（附 V-Y6、V-Y7 两条补写）**

1. **$S$ 共初（L50）**：对每个 $x\in I$，$Y=\{x\}$ 满足 $Y\in M$（序数 $\in$ HOD：每个序数由自身作为序数参数定义，故 OD）且 $|Y|^M=1\le h$，故 (3) 给出 $b\in S$，$r(b)\le r(x)-1$。于是 $S$ 共初；$S\subseteq P\subseteq I$，故 $P$ 亦共初；$I$ 由 $r(\Phi(x))=r(x)-1$ 共初且无最小读数（L50 引 (1)）。**"在 $I,P,S$ 中共初性相同"** 由 $S\subset P\subset I$ 且 $S$ 共初推出（若 $D\subseteq X$ 共初于 $I$，则 $X$ 的共初列长度等于 $I$ 的：上界由"列在 $I$ 共初"给 $\nu_I\le\nu_X$，下界由 $D$ 共初把 $X$-共初列映到 $I$ 共初给 $\nu_I\ge\nu_X$）。**核对成立**。
2. **$\nu$ 的构造与正则性（L52）**：从任意最短共初列 $c_\xi$（$\xi<\nu$）出发，递归选 $d_\xi$ 严格低于 $c_\xi$ 与 $d_\eta$（$\eta<\xi$）。存在性：若不存在这样的 $x$，则对 $z=c_\xi$ 用 $x=\Phi(z)$ 得 $d=\Phi(z)$ 不满足"低于全部需求"，即某 $e$ 满足 $r(\Phi(z))\ge r(e)$，即 $r(e)\le r(z)-1<r(z)$— 因而需求集 $D=\{c_\xi\}\cup\{d_\eta:\eta<\xi\}$（基数 $<\nu$）是共初的，与 $\nu$ 最小矛盾。故存在；取最小可行序数首秩（序数最小元，无选择）。**$\nu$ 正则**：若 $\operatorname{cf}\nu=\gamma<\nu$，取共尾 $f:\gamma\to\nu$，则 $d_{f(\alpha)}$ 是一列长度 $\gamma<\nu$ 的共初列（对 $z$ 取 $d_{\xi}<z$，选 $\alpha$ 使 $f(\alpha)>\xi$），矛盾。**$\nu$ 无限**：若有限 $\nu$，取有限共初列中 $\prec$/读数最小者 $d$，但 $r(\Phi(d))=r(d)-1<r(d)$ 也是 $I$ 中读数，共初性要求某列元素 $<r(\Phi(d))<r(d)$，与 $d$ 最小矛盾。（文本"$\nu$ 在 $V$ 中为无限正则基数"未逐一写出这两句，但推理正确。）
3. **$\sigma$ 的界与 (4)（L58–68）**：
   - $h<\sigma$：若 $Y\in M,Y\subseteq I,|Y|^M\le h$ 共初，(3) 给 $\exists b\in S$ 使 $\forall y\in Y$ 有 $y\prec b$（即 $r(y)\ge r(b)+1$）。共初性对 $z=b$ 要求 $\exists y\in Y\ r(y)<r(b)$，矛盾。故 $\sigma>h$。**核对要点**：这里不需要同尾界，原文 L33"不要求同一尾界对全体 $Y$ 有效"刚好够用。
   - $\sigma\le\mu=|P|^M$：$P$ 共初且 $P\in M$（$P=I\cap\rho_h[\mathcal W^\infty]$ 为序数可定义），故 $\sigma\le|P|^M$。**核对成立**。
   - (4) 反向（$\ge\sigma\Rightarrow$ 共初，L68）：$Y\in M,|Y|^M\ge\sigma$，$Y_0$ 为最小（$\sigma$）的共初集；$M\models$ AC 给 $M$ 中满射 $f:Y\to Y_0$（$f\in M\Rightarrow OD$，可作部分函数表）。若不共初，则 $\exists z\in I$ 使 $\forall y\in Y\ r(y)\ge r(z)$。把 (3) 用到表 $f$（输入 $y$）得 $\forall y\in Y\ r(f(y))\ge\min\{r(b_f)+1,r(y)\}$；取泛 $y_0=f(y)$ 得 $Y_0$ 有共同下界 $L:=\min\{r(b_f)+1,r(z)\}\in R$（$L$ 是 $R$ 中元素：$r(b_f)+1$ 与 $r(z)$ 的较小者，二选一都在 $R$）。与 $Y_0$ 共初（对 $L$ 找 $y_0<L$）矛盾。**核对成立**（注意 $r(b_f)+1$ 作为 $R$ 的类确实在 $R$ 中，因为 $R$ 含 $\mathbb Z$ 平移）。
   - (4) 正向（共初 $\Rightarrow|Y|\ge\sigma$）：若 $|Y|^M<\sigma$，由 $\sigma$ 定义 $Y$ 不共初。**核对成立**。
4. **$\operatorname{cf}^V\sigma=\nu$（L72–74 的 (5)）**：$q:\sigma\to Y_0$ 为 $M$ 双射；$Y_0$ 中共初列的长度为 $\nu$（$Y_0$ 共初且共初性等于 $I$ 的 $\nu$——这由 §3 的 "$I,P,S$ 相同"及 $Y_0\subseteq I$ 共初推出）。记该列为 $x_\xi$（$\xi<\nu$）；令 $\alpha_\xi=q^{-1}(x_\xi)$。对每个 $\beta<\sigma$，$q[\beta+1]$ 的 $M$-大小 $\le|\beta+1|^M<\sigma$，由 (4) 不共初，故 $\exists z$ 使其所有读数 $\ge r(z)$；$x_\xi$ 共初 ⇒ 充分晚的 $\xi$ 有 $r(x_\xi)<r(z)$，于是 $\alpha_\xi>\beta$。故 $\operatorname{cf}^V\sigma\le\nu$。若 $\operatorname{cf}^V\sigma<\nu$，取更短共尾列 $\beta_\alpha\ (\alpha<\gamma<\nu)$；对每个 $\alpha$ 取"最终越过 $\beta_\alpha$ 的最早行号" $N_\alpha$，由 $\nu$ 正则得 $\sup_{\alpha<\gamma}N_\alpha<\nu$，在该行后 $\alpha_\xi>\beta_\alpha$ 对所有 $\alpha$ 成立，故 $\alpha_\xi\ge\sup_\alpha(\beta_\alpha+1)=\sigma$（共尾列的 sup 是 $\sigma$），与 $\alpha_\xi<\sigma$ 矛盾。**核对成立**。
   - "任何 $I$ 中严格下降共初列最终避开所有 HOD 小集"：若 $Z\in M,|Z|^M<\sigma$，$Z$ 不共初，故 $\exists z$ 使 $\forall x\in Z\ r(x)\ge r(z)$；共初列充分晚有 $r(x_\xi)<r(z)$，故 $x_\xi\notin Z$。**核对成立**。
5. **填充生成首秩的标签最小 HOD 覆盖宽度恰为 $\sigma$（L93–99）**：已核 `OrderedReadings` §4 的 (6)/(7)（见 4.3.3）。由 (6) $r(A(x))=\min\{r(\Phi(h)),r(v),r(x)-1\}$：
   - 若标签集 $X$ 的 HOD 覆盖 $<σ$（设 $X\subseteq Z\in M,|Z|^M<σ$），则 $Z$ 不共初 ⇒ $\exists z$ 使 $r(x)\ge r(z)$ 对所有 $x\in Z$。对 $x\in Z$ 有 $r(x)-1\ge r(z)-1$，故 $r(A(x))\ge\min\{r(\Phi(h)),r(v),r(z)-1\}=:L\in R$。于是 $\{A(x):x\in X\}$ 有共同下界 $L$，不共初。因此要生成共初的首秩族，标签集合的 HOD 覆盖宽度必须 $\ge\sigma$。
   - 等于 $\sigma$：取 $Y\subseteq P$、$Y\in M$、$|Y|^M=\sigma$（存在，见 §4.3.2 第 7 点），由 (4) $Y$ 共初；从中取长 $\nu$ 的严格下降共初列 $x_\xi$，并可按 §3 的最小性论证要求 $r(x_\xi)<\min\{r(\Phi(h)),r(v)\}$（自第 0 项起加入这两个常数作额外需求，需求数 $<\nu$，存在）。由 (7)，$a_\xi=A(x_\xi)$ 满足 $r(a_\xi)=r(x_\xi)-1$ 且为该对图的真实历史首秩；$\{a_\xi\}$ 读数共初（因 $r(x_\xi)$ 共初且 $r(a_\xi)=r(x_\xi)-1$ 只是在共初列上整体降 1 后仍共初）。故宽度恰为 $\sigma$。**核对成立**。
6. **V2 的补写**
   - **V-Y6（`OrderedReadings.md` §4 L88 "反向由三个边缘固定，按引理 G 固定实际联合超滤子"）**：原文引理 G（`Marginal.md` §一）是**两边缘**形式。这里种子为 $z=\pi(k,\pi(d(H+1),d(x)))$，其诱导超滤子 $E=U^e_z$ 的两投影为 $l_*E=U^e_k$、$r_*E=U^e_{\pi(d(H+1),d(x))}$；右边那个再有两投影 $U^e_{d(H+1)}$、$U^e_{d(x)}$。**要说明"三边缘固定 $\Rightarrow$ 联合超滤子固定"须把引理 G 用两次**（先对嵌套的右种子的一对投影，再对 $(k,\ \pi(d(H+1),d(x)))$）。这是纯补写（引理 G 的证明对任意 $W$ 成立，可迭代；且三投影超滤子都在 $h$ 上，诱导 $E$ 的 BG 商良序由稳定种子保证）。此外，"$A(x)\in S$、$v\in I$"依赖新加的 $T>\pi(H+1,x)$（L5），"$v\in I$"还依赖 $d(H+1)$ 在稳定种子区间（`HitGaps` §1 的稳定区间高于 $d(T)$，且 $T>H+1$）——建议补半句。
   - **V-Y7（`OrderedReadings.md` §3 L52 "所以 $\omega\le\nu<\kappa$"）**：补写同 V-Y2 的桥接：严格下降读数类给出互异的 $\ell(x)$ 序列，故 $\nu\le|\mathcal L|$；$|\mathcal L|<\kappa$ 由 L43 的临界点论证。原文"所有读数列组成的实数集可按最小实现序数良序，由短列 §2 的临界点论证，其序型小于 $\kappa$"已给结论，但"序型小于 $\kappa$ ⇒ 共初长度 $\nu<\kappa$"需一句（可用"严格下降链的不同类有不同 $\ell$ 序列"）。

#### 4.3.3 V3（重编号不变性与投影等价）——**判绿**

1. **$r(\Phi(x))=r(x)-1$ 与 $r(\Phi^k x)=r(x)-k$（L20–22）**：对固定 $x$，尾固定性给充分晚 $i$ 有 $p_i(x)=x$；首次移动位置的定义给 $\ell_i(x)=1+\ell_i(\Phi(x))$（$p_i(x)=x$ 时，$L_p(\{x\})$ 从 $n=0$ 跳过，等于 $1+L_p(\{\Phi(x)\})$）。两个整数序列在余有限集上满足 $\ell_i(\Phi(x))+1=\ell_i(x)$，故在 $\mathcal U$-商中 $r(\Phi(x))+1=r(x)$。迭代即得 $r(\Phi^k(x))=r(x)-k$（对固定 $k$，逐次应用）。**核对成立**。注意这里用的是 $p_i$ 对每个固定 $x$ 的尾固定（FirstMovement L24–26），不是"推前"；未假设 $p_i$ 固定 $\Phi$ 或 $d,e$。
2. **$(r(u_n),r(w_n))=(r(a)-n,r(a)-n-1)$（L28–30）**：由 `OrbitCover` 定理 Q 的等价与 FirstMovement §2 的"等价有限集有共同最小读数"推得；$\{u_n\}\equiv\{a,r_1,\dots,r_n\}$（$r_k$ 为轨道）取读数的 $\min$ 得 $r(u_n)=\min\{r(a)-k:0\le k\le n\}$ —— 这里用到读数的全序与 $r(\Phi^k a)=r(a)-k$ 严格递减；最小值在 $k=n$ 取到；$r(w_n)=r(u_n)-1$。**核对成立**。
3. **投影等价（L86–88）**：$c(x)=\pi(H+1,x)$，$A(x)=\rho_h(U^e_{\pi(k,d(c(x)))})$；$d(c(x))=d(\pi(H+1,x))=\pi(d(H+1),d(x))$（$d$ 初等且 $\pi$ 无参数可定义，故 $d(\pi)=\pi$、逐坐标作用），故种子 $z=\pi(k,\pi(d(H+1),d(x)))$。它的三投影：
   - $l_*U^e_z = U^e_k$（$l(z)=k$），$\rho_h(U^e_k)=\rho_h(D_h)=\Phi(h)$（因 $D_h=\{A:k\in e(A)\}$ 而 $k=d(h)$）；
   - 右投影 $r_*U^e_z=U^e_{\pi(d(H+1),d(x))}$，再投影得 $U^e_{d(H+1)}$ 与 $U^e_{d(x)}$，秩分别为 $v$ 与 $\Phi(x)$（$D_x$ 定义）。
   正向：$p$ 固定 $A(x)=\rho_h(E)$ ⇒ 由秩保护固定 $E$ ⇒ 固定其投影超滤子 ⇒ 固定三个秩。反向：$p$ 固定三个秩 ⇒ 固定这三个投影超滤子（秩保护反向）⇒ **用引理 G 两次**固定 $E$ ⇒ 固定 $A(x)$。故 $\{A(x)\}\equiv\{\Phi(h),v,\Phi(x)\}$。**注意原文"这里只使用配对和投影在各高度的绝对性，未把 $A$ 当作 OD 函数"**：论证只对每个 $x$ 的固定对象做基础图的固定关系，正确的是：$x$ 可以是任意 $I$ 中序数（不在 HOD 内的也允许），不需要 $x\mapsto A(x)$ 可定义。**核对成立**（引理 G 两次是唯一的补写，V-Y6）。
4. **(6) 读数公式（L90）**：由上述等价与 §1 的"若 $y\le_* A$ 则 $r(y)\ge\min_{a\in A}r(a)$、等价有限集同最小读数"得 $\min\{r(A x)\}=\min\{r(\Phi h),r(v),r(\Phi x)\}$；用 $r(\Phi x)=r(x)-1$ 得 (6)。**核对成立**。注意 (6) 的 $x$ 是任意 $x\in I$，不是 $I\to P$ 的限制；右侧的三项都在 $R$ 中（$r(\Phi h),r(v)\in R$；$r(x)-1$ 由 (1) 也是 $R$ 中元素）。
5. **(7)（L95–97）**：$r(a_\xi)=r(x_\xi)-1$ 来自 (6) 且 $r(x_\xi)<\min\{r(\Phi h),r(v)\}$ 使 $\min$ 取第三项；$r(u^\xi_n)=r(a_\xi)-n$、$r(w^\xi_n)=r(a_\xi)-n-1$ 由 (2)。**核对成立**。
6. **V3 下游接口（第 24 轮 `SharpPrediction`，只作接口验证）**：令 $a(t)=A(q(t))$（$t<\mu$，$q(t)\in P\subseteq I$；`CrossRowExclusion` L5 对 $t<\sigma$ 的 $a(t)$ 定义与此相同）。`SharpPrediction` 的 $F(s)=q^{-1}(a(s))$ 给出 $q(F(s))=a(s)$，故 $a(F(s))=A(q(F(s)))=A(a(s))$；对 $x=a(s)$ 用 (6) 得
   $$\{a(F(s))\}\equiv\{\Phi(h),v,\Phi(a(s))\}=\{v,\Phi(h),w^s_0\}$$
   （$w^s_0=\Phi(a(s))$）。这与 `SharpPrediction` L15–16 逐字一致，**$a(s)\in P\subseteq I$**（$q(s)\in P$ 且 $A$ 的定义域是 $I$）。**接口可接上，无漏洞**。同样 (2) 的 $r(u_n)=r(a)-n$、$r(w_n)=r(a)-n-1$ 与该文 §1 一致。

**V2/V3 总判**：**均绿**（V2 附 2 条表述补写，V3 附 1 条"引理 G 两次"补写；均不改变真值）。

**结论**：`OrderedReadings.md` **0 红，3 黄**（V-Y5、V-Y6、V-Y7）。

### 4.4 `SuccessIndices.md`（绿 + 2 黄）

#### 绿：核对要点

1. **§1 标签列的严格递增与共尾（L9–24）**：$q:\sigma\to P$ 是 $M$ 中单射，$q[\sigma]$ 的 $M$-大小是 $\sigma$，由 (OR-4) 读数共初；其共初性与 $I$ 相同（$\nu$），故长 $\nu$ 的共初列可取。$i_\xi$ 取"使 $r(q(i))$ 严格低于 $\xi$-th 共初项、所有此前 $r(q(i_\eta))$、$r(\Phi(h)),r(v)$"的最小 $i<\sigma$。存在性：需求数 $\le\xi+2<\nu$（$\xi<\nu$），而 $q[\sigma]$ 共初且共初性 $\nu$，故存在 $i$（若不存在，则需求集本身把 $q[\sigma]$ 的读数挡住，用 §3 的最小性论证同型得需求集共初、长度 $<\nu$，矛盾）。取最小 $i$（序数最小元，无选择）。
   - $j<i_\xi\Rightarrow r(q(j))>r(x_\xi)$：$j$ 不满足 $i_\xi$ 的最小性条件，故至少落空一条；那个门槛的读数 $>r(x_\xi)$（因 $i_\xi$ 使所有门槛都严格 $>r(x_\xi)$），故 $r(q(j))\ge$该门槛 $>r(x_\xi)$。**核对成立**。
   - $i_\xi$ 严格递增：若 $\eta>\xi$，$i_\eta$ 的要求含 $r(x_\eta)<r(x_\xi)$；若 $i_\eta\le i_\xi$，则 $i_\eta<i_\xi$ 时由上一行 $r(q(i_\eta))>r(q(i_\xi))=r(x_\xi)$，$i_\eta=i_\xi$ 时等号 $=r(x_\xi)$，均矛盾。**成立**。
   - 共尾于 $\sigma$：否则所有 $i_\xi<\beta$，$q[\beta+1]$ 是 $M$ 中大小 $<σ$ 的集合，含共初列 $\{x_\xi\}$（因 $r(x_\xi)$ 严格下降且 $r(x_\xi)<$第 $\xi$ 个共初项，故共初），与 (OR-4) 矛盾。**成立**。
   - $B_\xi$ 严格下降且共初：由要求 (b) 与 (a)；**成立**。
2. **§2 两个排除（L28–46）**：这是最密的一段，逐项核对了三个最易错点：
   - **输入的最低读数**：规则可读 $V_h$ 低输入、本行标签 $i_\xi$、$x_\xi$、任意有限 $j\le i_\xi$。rank 输入为 $x_\xi=q(i_\xi)$（读数 $B_\xi$）与 $q(j)$。对 $j<i_\xi$ 由 §1 (1) 第一行 $r(q(j))>B_\xi$；$j=i_\xi$ 时 $=B_\xi$。$D_g=r(b_g)+1$ 固定，取 $\xi_G$ 使 $B_\xi<D_g$（$B_\xi$ 严格下降且共初；$D_g\in R$，共初性给 $B_\xi<D_g$，且之后保持）。于是所有输入与 $D_g$ 的读数 $\ge B_\xi$。**核对成立**。
   - **第一项**：较早行首超滤子（index 0）给出的输入 rank 是 $u^\eta_0$，读数 $r(u^\eta_0)=B_\eta-1$（(1)）。$\eta<\xi$ 时 $B_\eta>B_\xi$，整数差 $\ge1$（离散性，§4.3.1 第 6 点），故 $B_\eta-1\ge B_\xi$。由 (OR-3)（(2)）输出读数 $\ge\min(D_g,\text{所有输入})\ge B_\xi$，不能输出 $a_\xi$ 的读数 $B_\xi-1$；任何父秩 $u^\xi_m$ 读数 $B_\xi-m\le B_\xi-1$ 亦不能。**成立**。
   - **第二项**：本行到 $n$ 的前缀给末父秩 $u^\xi_n$ 读数 $B_\xi-n-1$；早行到 $m\le n+1$ 给 $u^\eta_m$ 读数 $B_\eta-m-1\ge B_\xi-m\ge B_\xi-n-1$（用 $B_\eta\ge B_\xi+1$）。故所有输入读数 $\ge B_\xi-n-1$。目标 $w^\xi_k\ (k\ge n)$ 或 $u^\xi_{k+1}\ (k\ge n)$ 的读数 $\le B_\xi-n-2$，与 (2) 输出 $\ge B_\xi-n-1$ 冲突。**成立**。
   - **$F_i$ 计数（L44）**：若 $\{F_i\}$ 是一致 OD 的表代码族（$F_i\in M$、$|F_i|^M\le|i|^M$），则"读 $j\le i_\xi$ 选代码、再用集合满足关系执行"是一条 OD 规则；它属于 §2 的格式（把 $q(j)$ 作为 rank 输入、$j$ 作低序号/数字编码），故上述排除对 $F_{i_\xi}$ 中每张规则一致成立（行界 $\xi_G$ 只依赖该合并规则，而它只依赖 $F$ 的定义）。**成立**（"统一"的显写见 V-Y8）。
3. **§3 (3)/(4)（L50–62）**：
   - **前缀化 + 重编号**：固定 OD 表按 $t<\theta$ 索引，化为一以 $p(t)$、其他末父秩 $\vec z$、低序号 $l<h$ 为变量的单表 $g$（ShortRows §3 的化约）——$t$ 的自由索引变成 rank $p(t)$，故可用 (OR-3)。命中（输出 $y=w^\xi_n$ 或 $u^\xi_{n+1}$）给 $r(y)\ge\min\{D_g,r(p(t)),\text{各 }r(\vec z)\}$。$\vec z$ 中本行末父秩读数 $B_\xi-n-1> r(y)=B_\xi-n-2$（$w$）或 $=B_\xi-n-2$（$u_{n+1}$ 与 $w_n$ 同）；早行读数 $\ge B_\xi-n-1>r(y)$；$D_g$ 取足够大。故 $\min$ 只能是 $r(p(t))$，得 $r(p(t))\le r(y)$。**成立**。
   - **(4) 等号版**：$t_*$ 是最小 $t$ 使 $\exists l<h\ g(p(t_*),\vec z,l)=y$。令 $H(\vec z,y)=p(t_*(\vec z,y))$，这是固定 OD 运算；由 (2) 对 $H$ 得 $r(p(t_*))\ge\min\{D_H,r(\vec z),r(y)\}$；$D_H> B_\xi$、$r(\vec z)\ge B_\xi-n-1$ 均 $>r(y)$，故 $\ge r(y)$。反向 $\le$ 不用命中：直接把 (OR-3)/(2) 用于表等式 $g(p(t_*),\vec z,l)=y$（多个可能输入值中的 $p(t_*)$ 与 $l$ 已定），与 (3) 的计算完全相同给 $r(y)\ge\min\{D_g,r(p(t_*)),r(\vec z)\}$，其余 $>r(y)$ ⇒ $r(p(t_*))\le r(y)$。故等号。**核对成立**（原文"故有反向不等式"只写了 $\ge$，$\le$ 由同一 (2) 直接给出；见 V-Y9）。
   - **$t>i_\xi$（$\theta=\sigma,p=q$）**：若 $t\le i_\xi$，$t<i_\xi$ 时 $r(q(t))>B_\xi$（§1 第一行），$t=i_\xi$ 时 $=B_\xi$，均 $> B_\xi-n-2=r(y)$ 与 (3) 矛盾。**成立**。任意 $M$ 单射 $p$ 的情况用 (OR-4) 的"低读数下 OD 重编号保读数"（取充分晚 $r(p(t))$ 低时 $p(t)\leftrightarrow q(t)$ 读数相同）；行界可依赖 $p$。**成立**。
4. **§4 (5)（L66–74）**：已核对：
   - $\sigma\le\chi$：设 $\chi<\sigma$。取该最小成功族 $F$（$|F|^M=\chi$）；因 $i_\xi$ 共尾 $\sigma$ 且 $\chi<\sigma$，充分晚 $i_\xi\ge\chi$，由 $\chi$ 是 HOD 基数得 $|i_\xi|^M\ge\chi=|F|^M$；把 §2 的 $F_i$ 取为常族 $F$，§2 排除（读 $j\le i_\xi$ 选代码）即说 $F$ 中所有规则在充分晚行都不能成功，与 $F$ 在共尾多行成功矛盾。**成立**。
   - $\chi\le\mu$：$P$（$|P|^M=\mu$）的常值规则（每个 $v\in P$ 一张）在 HOD 中规模 $\mu$，对每行 $n$ 其输出 $w^\xi_n\in P$（用 $v=w^\xi_n$ 的表命中），故是成功族。**成立**。
   - $\operatorname{cf}^V\chi=\nu$：最小族 $F=\{g_\alpha:\alpha<\chi\}$；若某 $\beta<\chi$ 的子族 $\{g_\alpha:\alpha\le\beta\}$ 覆盖共尾多行，则其 $M$-大小 $\le|\beta+1|^M<\chi$ 与 $\chi$ 最小矛盾。故对每个 $\beta$，该子族只在有界多行成功。在成功行取最小成功索引 $\alpha_\xi$；则对每个 $\beta$，充分晚成功行的 $\alpha_\xi>\beta$（否则 $\alpha_\xi\le\beta$ 给 $g_{\alpha_\xi}$ 属于覆盖该行的 $\beta$-子族，矛盾）。成功行共尾 $\nu$，故 $\alpha_\xi$ 共尾 $\chi$ ⇒ $\operatorname{cf}^V\chi\le\nu$。反向用 $\nu$ 正则合并短共尾列的界（同 (OR-7)）：若 $\operatorname{cf}^V\chi=\gamma<\nu$，取共尾 $\{\beta_\delta\}_{\delta<\gamma}$；每个 $\beta_\delta$ 的子族有行界 $N_\delta$，$\sup_{\delta<\gamma}N_\delta<\nu$，超出后所有成功行的最小成功索引 $>\beta_\delta$ 对所有 $\delta$，故 $\ge\chi$，矛盾。**成立**。
   - "选中代码集的最小 HOD 覆盖宽度恰为 $\chi$"：选中的索引集 ⊆ $\chi$（作为 $F$ 的编号）；其 HOD 覆盖宽度 $\le\chi$；若 $<χ$，取 $H\in M$ 大小 $<χ$ 覆盖它，则 $H\cap F$ 是 $M$ 中大小 $<χ$ 的成功子族（在共尾多行成功，因为每行选中的成功代码都在其中），矛盾。**成立**。
5. **§5（L78）**：局部反证条件只包含"可由小格内的规范枚举 + 集合满足关系读出"，与 §2 的计数一致；"不能把 d,e 当 OD 参数"是诚实限制。**成立**。

#### 黄灯

- **V-Y8（`SuccessIndices.md` §2 L44）**：原文"若在每个 $i$ 处有一张一致 OD 的规则代码表 $F_i\in M$，且 $|F_i|^M\le|i|^M$，则上述排除同时适用于 $F_{i_\xi}$ 内的全部规则"建议补一句：构造**一条** OD 合并规则——给定 $(i,x,j\le i)$，用 $M$ 规范满射 $i\to F_i$（$|F_i|^M\le|i|^M$ 给 $M$ 中的满射；$F_i$ 非空）读第 $j$ 个代码，用集合满足关系运行——其 $\xi_G$ 只依赖该合并规则，故"同时适用"有统一行界。否则读者需自己补"能否一致选出代码"。
- **V-Y9（`SuccessIndices.md` §3 L56–60 式 (4)）**：建议在"故有反向不等式"后加一句：另一方向 $r(p(t_*))\le r(y)$ **不需要真实命中**，直接把 (OR-3) 用到 $g(p(t_*),\vec z,l)=y$（§3 的化简表等式，输入 $p(t_*)$ 与 $\vec z$）即得，推导与 (3) 完全相同。现文给人的印象是 (4) 的等号只证了 $\ge$；实际上 (4) 正确，只是把"用 (3)"误写成需要命中。
- （措辞小注，不列编号）`SuccessIndices.md` §3 L60"对原表的任意真实命中，(3) 仍然成立"表述容易与 (4) 混淆；建议改为"对任意满足表等式的输入，(3) 的证明同样给出不等式"。

### 4.5 `RecordClubs.md`（绿，0 黄）

逐点核对：

1. **§1 (1)（L9–19）**：$\vec j\in i_\xi^{<\omega}$ 逐项 $<i_\xi$ ⇒ $q(j)$ 的读数 $>B_\xi$（§4.4 §1 第一行）；$t<h$ 是低输入，进入表的 $D_g$；$F$ 的输出 $i_\xi$ 经 $q$ 编码读数 $B_\xi$。把 $F$ 与 $q$ 复合得 OD 表 $F^*$（$(q(j_k),t)\mapsto q(F(\vec j,t))$），(OR-3) 给若 $F(\vec j,t)=i_\xi$ 则 $B_\xi\ge\min\{D_{g^*},\text{输入读数}\}>B_\xi$，矛盾（需 $\xi\ge\xi_{g^*}$ 使 $B_\xi<D_{g^*}$）。空元组：无输入，$\ge D_{g^*}>B_\xi$ 同矛盾。**核对成立**。
   - 低输入 $V_h$ 的说明：按层（$V_\alpha$）把输出递增编号、用 $h$ 编码层与位置——$h$ 封闭保证每层输出序型 $<h$；思想同 FixedRanks K 的分层编码，**成立**（唯一需留心的是 $h$ 封闭性在 `AdaptiveCover` L32 已证）。
2. **§2 (2)（L25–37）**：设 $f_{\rho_\xi}(\vec j,v)=\beta\ge i_\xi$。在 $M$ 取满射 $e:\rho_\xi\to\beta+1$（$\beta<\theta_\xi=(\rho_\xi^+)^M$，$M$-基数 $\rho_\xi$，$M\models$ AC），取 $l=\min\{\alpha<\rho_\xi:e(\alpha)=i_\xi\}$；于是单条 OD 算法从 $\rho_\xi,\vec j,l$ 与分层编码 $t$ 算 $\beta$ 再算 $e(l)=i_\xi$。输入全部 $<\i_\xi$（因 $\rho_\xi<i_\xi$、$\vec j$ 各项 $<i_\xi$、$l<\rho_\xi$；$t<h$ 是低输入），且该算法是一致 OD 的（$f$ 一致 OD、$e$ 规范、$\beta$ 由 $v$ 的分层编码得到），故是 §1 (1) 型的 $F$，与"足够晚行 $F(\cdot)=i_\xi$ 不可能"矛盾。**核对成立**（$\rho_\xi$ 作为表输入需显写为白置；原文"从 $\rho_\xi,\vec j,l$ 及低输入"已含，我判绿）。
   - 特例 $C_\rho$（L37）：取函数 $j\mapsto C_\rho$ 中严格大于 $j$ 的最小元 $f_\rho(j)$（对 $j<i_\xi$ 有定义，$i_\xi<\theta_\xi$）。由 (2)，$f(j)<i_\xi$ 对所有 $j<i_\xi$，即 $C_\rho\cap i_\xi$ 在 $i_\xi$ 中无界；$i_\xi$ 是极限（无限基数）且 $C$ 闭 ⇒ $i_\xi\in C$。**核对成立**。
3. **§3 (3)（L41–52）**：$\sigma=(\rho^+)^M$ 时充分晚 $i_\xi>\rho$ 且 $|i_\xi|^M=\rho$（$\rho<i_\xi<\sigma=\rho^+$ 的序数 $M$-基数都是 $\rho$）。对 $C\in M$ 闭无界，由 §2 (2) 取同一 $f_\rho$ 得 $i_\xi\in C$。**结构初等子结构**：把语言的全部函数符号、以及每个存在公式（按某个可数编号）的"最小见证"函数合并成一张 OD 表（系数可数，编号放低输入 $t<h$）；$j_\xi>i_\xi$ 时的闭包由 (2) 给（$\vec j\in i_\xi^{<\omega}$）；再用 Tarski–Vaught。$\mathfrak A$ 是 OD，其最小见证函数 OD（$\sigma$ 为序数、良序取最小），$M$ 中 $\rho$ 固定。**核对成立**。原文"允许附加指定的有限个常元"对应 Tarski–Vaught 带参数版。**注意**：它只说"不要求对所有结构有一个共同界"（每个 $\mathfrak A$ 的 $\xi$ 可以不同），这正是 (2) 给"对每个固定 $\mathfrak A$ 的 $f_\rho$ 一个行界"的用法，不是量词错误。
4. **§4（L56–60）**：$F(\alpha,t)=\aleph_\alpha^M$（空白处填 0）是 OD 部分函数 $\sigma^{<\omega}\times h\rightharpoonup\sigma$，把定义域限制在 $\alpha<\sigma$ 且值 $<\sigma$ 的部分（可在 $M$ 中定义）。若 $i_\xi=\aleph_\alpha^M$ 且 $\alpha<i_\xi$，(1) 给出 $F(\alpha,t)\ne i_\xi$ 与 $\beta=i_\xi$ 矛盾；$\alpha\le i_\xi$（$\aleph_\alpha^M\ge\alpha$）故 $\alpha=i_\xi$，得 $i_\xi=\aleph_{i_\xi}^M$。**核对成立**。L60 的"尚不能无条件推广到 HOD 极限基数"是对 §4 的正确限制，没有把它当作定理。
5. **§5（L62）**：诚实列出未证的逆向；不与 (3) 冲突。**成立**。

**结论**：`RecordClubs.md` **0 红 0 黄**。

### 4.6 `ParentIntervals.md`（绿 + 2 黄）

1. **§1 (1)（L9–13）**：令 $F$ 为固定 OD 规则，从"该次允许输入（不含自由索引）"给 $\beta<\sigma$；真实命中是自由索引 $t$ 的一次命中。若 $t\le\beta$，在 $M$ 取满射 $e_\beta:\rho\to\beta+1$（$\beta<\sigma=\rho^+$），取 $l=\rho$ 中一个原像（$t\le\beta$），$l<\rho$。因充分晚 $i_\xi>\rho$，$l<i_\xi$，故 $q(l)$ 是 §2 允许的 rank 输入（$j=l<i_\xi$）。把"执行 $F$、取 $e_\beta(l)=t$、再以自由索引 $t$ 运行原表"合成为一条**不含自由索引**的 OD 规则 $H$：它对同一次调用的值就是原命中输出的 $y$。由 `SuccessIndices` §2 的排除（该 $H$ 属于"只读本行前缀 + 早行前缀 + $j\le i_\xi$"的规则类），充分晚行 $H$ 不能命中目标；矛盾。故 $t>\beta$。**核对成立**。
   - "对每个固定 $F$，结论统一于所有允许步骤和调用"：$H$ 依赖 $F$ 与规范枚举，故 $\xi_H$ 是单一的；原文 L13 明确。**核对成立**。
   - "$F$ 为 $C$ 中 $i_\xi$ 之上的下一点"：$C$ 无界闭，$i_\xi<\sigma$，下一个 $C$ 元素 $<σ$；有效。**成立**。
2. **§2 第一支（L19）**：取 $a\in S$ 使 $r(a)<B$（$S$ 共初）。对任意 OD 规则 $G$，其 $b=b_G\in S$ 固定；由 `FirstMovement` (4)：命中 $n$ 时 $\forall^\infty i\ \ell_i(a)\ge\ell_i(b)+n+2$ ⇒ 在 $R$ 中 $r(a)\ge r(b)+n+2$。取 $m$ 使 $B-m<r(b)$（$\{B-n\}$ 共初，故有 $n$ 使 $B-n<r(b)$），则 $n\ge m$ 时 $r(b)+n+2>r(b)+m\ge B>r(a)$（因 $r(b)>B-m$ ⇒ $r(b)+m>B$），矛盾。故只有 $n<m$ 能命中；$G$ 命中有限次。$m$ 依赖 $G$，$a$ 不依赖 $G$（只依赖 $B$）。**核对成立**；无选择（$a$ 由 $B$ 的存在性取一个，$m$ 对每个规则取）。
3. **§2 第二支（L20–24）**：若不存在 $B$ 使 $\{B-n\}$ 共初，则对每个 $B$ 存在 $D\in R$ 使 $D\le B-n$ 对所有 $n$（否定共初：$\exists z\in I$ 使 $\forall n\ \neg(B-n<r(z))$，即 $r(z)\le B-n$；取 $D=r(z)$）。"按最小实现序数取下界"：在所有实现 $D$ 的 $x\in I$ 中取最小序数，无选择。在 §1 选 $i_\xi$ 时把每个先前 $B_\eta$ 的 $D_\eta$ 作为额外严格要求；此时需求数 $\le\xi+2+2\xi<\nu$（$\xi<\nu$、$\nu$ 无限基数），由 §4.3.2 的论证存在；取最小 $i$。于是 $r(x_\xi)<D_\eta\le B_\eta-m$ ⇒ $B_\xi<B_\eta-m$ 对所有 $m$；即 (2)。**核对成立**。
   - "由读数不等式，早行任意有限前缀的末父秩读数都高于 $B_\xi$"：$\ell_i(u^\eta_m)=\ell_i(a_\eta)-m$ 在充分晚 $i$ 成立；在 $R$ 中 $B_\eta-m-1>B_\xi$（取 $m+1$ 用 (2)）；故输入读数 $>B_\xi$，§2 排除的两个证明与 §1 一样地工作（只需所有输入读数高于目标读数，不依赖长度）；原文 L24"这里只使用 $\mathcal U$ 上的序关系，没有把它提升为原数列的最终逐点不等式"正确。**核对成立**。
   - 两支互斥（L26）：第一支的 $B$ 与第二支给同一 $B$ 的 $D$ 矛盾（$D\le B-n$ 与共初列无下界）。**成立**。第一支 ⇒ $\nu=\omega$（长度 $\omega$ 的共初列 $\{B-n\}$）。**成立**。
4. **§3（§3 L34–38）**：$\mu=\sigma=(\rho^+)^M$ 下取 $M$ 双射 $p:\sigma\to P$，$t^\xi_n=p^{-1}(u^\xi_n)$。
   - $i_\xi<t^\xi_0$：把 §1 (1) 用于 $F=$"从允许输入（含本行标签 $i_\xi$）读出 $i_\xi$"，命中是在 $t=t^\xi_0$ 输出 $p(t^\xi_0)=u^\xi_0$ 的首秩预测（`SuccessIndices` §3 的"首秩预测"型），得 $t^\xi_0>i_\xi$。**成立**。
   - $t^\xi_{n+1}>t^\xi_n$：把 §1 (1) 用于 $F=$"从本行前缀到 $n$ 读出 $t^\xi_n$"（$p^{-1}$ 是 $M$ 中 OD 函数），命中是在 $t=t^\xi_{n+1}$ 输出 $p(t^\xi_{n+1})=u^\xi_{n+1}$（"下一父秩"型）；得 $t^\xi_{n+1}>t^\xi_n$。**成立**。
   - 间隔含 $C$ 点：对每个固定 $C\in M$ 闭无界，取 $F=$"返回 $C$ 中严格大于左端点的下一个元素"（对 $(t^\xi_n,t^\xi_{n+1})$ 用左端点 $t^\xi_n$；对 $(i_\xi,t^\xi_0)$ 用 $i_\xi$）。由 (1) 得 $t^\xi_{n+1}>\mathrm{next}_C(t^\xi_n)$（或 $t^\xi_0>\mathrm{next}_C(i_\xi)$），而 $\mathrm{next}_C(\cdot)\in C$。**成立**；对每个 $C$ 只有一个行号界（因 $F$ 对所有 $n$ 同一条），故不必对 $n$ 取上确界。**核对成立**。
5. **§3 第二支（L40–44）**：
   - "此时还可令界为任一较早行任一步的末父秩逆编号，以预测本行首秩"：在第二支下"早行任意有限前缀"的读数 $>B_\xi$；把 $F=$"读给定早行前缀到 $m$ 并输出 $p^{-1}($末父秩$)$"（读早行数据是允许输入的一部分，规则可以固定地这样做）用到 (1) 得 $t^\xi_0>t^\eta_m$，对所有 $\eta<\xi,m$（一条规则 $F$、单一 $\xi_F$ 的行界）；**核对要点**：$F$ 取固定 OD 规则，"$t^\eta_m$"作为输入的一部分而非规则参数；这解释了为何能对全部 $\eta,m$ 统一。
   - $s_\xi=\sup_n t^\xi_n$：由 $t^\xi_n<t^\xi_{n+1}$，且 $t^\xi_n<t^{\xi+1}_0<\sigma$（用上一行对 $\eta=\xi$ 的后行界，或 $t^\xi_n<t^\xi_0$ 型界）得 $s_\xi<\sigma$；$\operatorname{cf}^V s_\xi=\omega$（$\langle t^\xi_n\rangle$ 严格增、共尾）。**成立**。
   - **$s_\xi\in C$**：已由 §3 的间隔性质直接得到（对每个 $n$，$(t^\xi_n,t^\xi_{n+1})$ 含 $c_n\in C$，则 $c_n\to s_\xi$（因 $t^\xi_{n+1}\to s_\xi$ 且 $c_n\le t^\xi_{n+1}$），$C$ 闭 ⇒ $s_\xi\in C$）。原文 L44 把这一推理写成"还可对较早行的编号求严格更大的下一个 $C$ 元素作界，所以……"——这是把另一条（较早行的）界误挂到本结论上（见 V-Y10）。
   - $s_\eta\le t^\xi_0$、列不相交、$s_\xi$ 严格增且共尾 $\sigma$：由 $t^\eta_m<t^\xi_0$ 与 $t^\xi_n$ 互异；$s_\xi>i_\xi$ 且 $i_\xi$ 共尾。**成立**。

#### 黄灯

- **V-Y10（`ParentIntervals.md` §2 L44）**：原文"还可对较早行的编号求严格更大的下一个 $C$ 元素作界，所以每个固定 $C$ 都有 $s_\xi\in C$ 在尾段成立。"如写，从"对早行编号的下一个 $C$ 点作界"不能直接推出 $s_\xi\in C$；真正的推理是 §3 已证的**每个相邻开区间 $(t^\xi_n,t^\xi_{n+1})$ 含 $C$ 点**加上 $C$ 对 $\sup$ 封闭（$\sup_n c_n=s_\xi$）。建议把"所以"那句改为："由 §3 的相邻间隔性质，取 $c_n\in C\cap(t^\xi_n,t^\xi_{n+1})$，则 $c_n\to s_\xi$，由 $C$ 闭得 $s_\xi\in C$。"结论不变。
- **V-Y11（`ParentIntervals.md` §1 L13 与 §2 L24）**：两处"合成一条 §2 排除的规则""早行任意有限个任意长有限前缀"均只一笔带过；建议补明：(i) $\beta+1$ 在 $M$ 内的**规范**满射 $e_\beta:\rho\to\beta+1$ 对 $\beta$ 一致可定义，取 $l$ 为 $t$ 的原像需 $l<\rho<i_\xi$ 才可作允许输入 $q(l)$；(ii) 第二支的排除对"任意长度前缀"的统一来自 (2) 的 $B_\xi<B_\eta-m$ 对所有 $m$，而非对每个 $m$ 各取一次上确界。补写后即可读。

---

### 4.7 已排除的伪漏洞（对抗记录）

以下是我在审读中先怀疑、后逐点否定（非真实漏洞），留作复核证据：

- **伪漏洞 A（V1：$\mathcal B$ 不能良序 / 需 AC）**：$\mathcal B$ 的生成元与有限集标号集 $I^2\times\mathbb Z^2\cup[\omega]^{<\omega}$ 是良序集，有限布尔表达式是良序字母表上的有限串；取最小表达式代码定义良序。**不成立**，V1 绿。
- **伪漏洞 B（V1：超滤子递归某一步两个方向都不可行、或极限步破坏 FIP）**：两个方向失败 ⇒ 合并两个有限见证即破坏旧 FIP（L16 原文已给）；极限步的任意有限子集落在某早阶段。**不成立**。
- **伪漏洞 C（V1：会漏掉"常值列/整数比较"或非主事件）**：有限/余有限集已由"全部有限集 + 补"生成且决定；$\mathcal U$ 排除有限集 ⇒ 非主；$\mathcal B$ 决定每个元素（L16）。**不成立**。
- **伪漏洞 D（ShortRows：$\lambda$ 条真实历史需 $\mathrm{DC}_\lambda$ 或同时选 $\lambda$ 个种子）**：$a_\xi$ 逐次由"最小序数上界"确定（上界存在性由 $\lambda$ 最小性给，对 $<\lambda$ 的集合可枚举），历史由每个 $a_\xi$ 的**最小可行代码**确定；全程序数最小元。**不成立**。
- **伪漏洞 E（ShortRows §2：递归时"此前全部 $a_\eta$"没有上界）**：由 $\lambda$ 最小性，大小 $<\lambda$ 的需求集有上界（其大小 $\le|\xi|+1<\lambda$）；也可用链的传递性只要求超过 $a_{\xi-1}$ 与 $s_\xi$。**不成立**（但建议补 V-Y1 的文字）。
- **伪漏洞 F（OrderedReadings：$\nu$ 的共初列构造需在某步选取变低点，可能用了 DC）**：每步需求集 $D$ 大小 $<\nu$；"不存在 $x$ 低于全部 $D$" ⇒ $D$ 共初（用 $\Phi(z)=r(z)-1$ 与 $z$ 落点），与 $\nu$ 最小矛盾；取最小可行序数。DB 不需要。**不成立**。
- **伪漏洞 G（$\nu<\kappa$ 与"$\mathcal L$ 良序型 $<\kappa$"不是同一个量）**：严格下降读数类 ⇒ 互异 $\ell(x)$ 序列，故长度 $\ge\kappa$ 会注入 $\kappa$ 个互异序列入 $\mathcal L$，与 $|\mathcal L|<\kappa$ 冲突。**不成立**。
- **伪漏洞 H（V2：$\sigma$ 的 $h<\sigma$ 用 (3) 时"∀^∞ 尾界"不统一）**：与共初性对单点 $z=b$ 找 $y\in Y$ 只要存在一对 $(y,i)$ 矛盾即可；且 L33 明说尾界可依赖 $y$。**不成立**。
- **伪漏洞 I（V3：(6) 的 $\{A(x)\}\equiv\{\Phi(h),v,\Phi(x)\}$ 只给"单向固定关系"，不能得读数等式）**：由 §1 的"$\le_*$ 给读数下界"与等价的双向得两侧 $\min$ 相等；再用 $r(\Phi(x))=r(x)-1$。**不成立**。
- **伪漏洞 J（SuccessIndices §3 (4) 的等号缺一半）**：$\le$ 方向由 (OR-3) 直接用于 $g(p(t_*),\vec z,l)=y$（无需命中），原文只是把 $\ge$ 写成"反向"而未点明另一向；**不成立**（建议 V-Y9）。
- **伪漏洞 K（ParentIntervals §2 的 $s_\xi\in C$ 不成立）**：由 §3 间隔 + $C$ 闭已证；只是 L44 的句子挂错理由（V-Y10）。**不成立**。
- **伪漏洞 L（SuccessIndices §4 的 $\sigma\le\chi$ 用错范围）**：对 $\chi<\sigma$，充分晚 $|i_\xi|^M\ge\chi$ 是因 $i_\xi$ 共尾 $\sigma$ 且 $\chi$ 是 HOD 基数；再用 §2 计数排除常族。**不成立**。
- **伪漏洞 M（ShortRows §6 $\operatorname{cf}^V\tau=\lambda$ 的"最小性"误用把 $q[\beta+1]$ 与链上的 $\tau$ 混淆）**：$q[\beta+1]$ 的 $M$ 大小 $<τ$（$\beta<τ$，$τ$ 是 HOD 基数）⇒ 不共初 ⇒ 只能含界多个链首秩；$d_\xi$ 最终越过每个 $\beta$。反向由 $\lambda$ 正则合并。**不成立**。
- **伪漏洞 N（$r(x)>$ 每个整数不成立，因 $\ell_i(x)$ 早期填零）**：填零只有限多，$\ell_i(x)\to\infty$（FirstMovement L26 固定 $x$），故比较集余有限，$\mathcal U$ 含全部余有限集。**不成立**。
- **伪漏洞 O（$\mathcal B$ 不等于 $\mathcal P(\omega)$，全序比较可能不决定某些商）**：商只按 $[\ell(x)+m]$ 之间的比较，比较事件都在 $\mathcal B$ 中且被 $\mathcal U$ 决定；不需要 $\mathcal P(\omega)$ 的全部子集。**不成立**。

---

## 5. 是否建议向 Gemini 申请升级汇报给 GPT

- **红线条目：0 条**；没有任何"实质逻辑漏洞、隐藏 AC/DC、量词交换、域/高度越界或无法微补的前提缺失"。**不建议按红灯流程打断/升级**。
- **V1/V2/V3 均为绿**，因此第 22–24 轮新体系的**核心底座 `OrderedReadings` 可以继续被第 24 轮（`SharpPrediction` 等）与第 25–26 轮（依 Gemini 汇总）引用**；本报告不涉及第 25–27 轮任何内容，也不对其正确性作判断。
- **建议以黄灯清单随批转交**（不改真值，只需补文字/补引用）：优先级从高到低
  1. **V-Y6**（`OrderedReadings` §4 L88：三投影需"引理 G 用两次"，并写清三投影是 $U^e_k,U^e_{d(H+1)},U^e_{d(x)}$）——第 24 轮 `SharpPrediction` 的 (1) 直接依赖 (6)，这里最值得写明。
  2. **V-Y1**（`ShortRows` §2 L47：$<\lambda$ 的集合有 $\prec$-上界的存在性；无 DC）。
  3. **V-Y10**（`ParentIntervals` §2 L44：$s_\xi\in C$ 的真实理由为 §3 区间性质 + 闭性）。
  4. **V-Y2 / V-Y7**（两处 $\lambda<\kappa$、$\nu<\kappa$ 的桥接句）。
  5. **V-Y8 / V-Y9**（`SuccessIndices` §2 L44 的一致 OD 合并规则；§3 (4) 的 $\le$ 方向来自 (OR-3) 直接应用于表等式）。
  6. **V-Y3、V-Y4、V-Y5、V-Y11**（高度/反射说明、奇异 $\tau$ 的双向比较、$\mathcal U$ 是滤子的中间句、$e_\beta$ 规范枚举与 $l<i_\xi$ 的补写）。
- 若 Gemini 有单独的"是否升级给 GPT"的判定栏：**建议填"不升级（0 红）；黄灯随批"**，并附本报告 §4 的黄灯条目。

---

## 6. 自检声明

- **未修改任何主线文件**：只写 `work/ds_V_round21_22_audit.md`；未写 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`work/` 其他文件。
- **未触碰第 25、26、27 轮内容与开放问题**：`RestartRanks`、`TreeReplay`、`SeedDecoder`、`IntegerDelay`、`FiniteDelays`、`ExpandedDecoder`、`ExactRecovery`、`WaitingCount`、`JointClock`、`JointProjection`、`AuxiliaryDepth`、`RelativeEscape` 等文件与本报告无关，未引用其结论；本报告只到第 24 轮 `SharpPrediction`/`PredictionClosure` 的接口核对为止。
- **未新建或修改任何 Lean 文件**：`05_Lean形式化/FirstMovement.lean`、`first-movement.log` 仅只读旁证（`FirstMovement.lean` 的 12 条定理与 `.log` 的 `propext/Quot.sound` 列表说明其抽象算术无选择，但本报告的纸面核对不依赖 Lean）。
- **未读取 `work/gpt_log/`**。
- **未对 $\mathsf{ZF}(j)$ 作越界断言**：既未宣称不一致，也未宣称相容；本报告的"成立/绿"均限定为"在被审文件引用的已接受上游前提下，该纸面步骤成立"。
- **Skill 检查**：无匹配 skill（详见 §0），未使用任何 MCP。
- 行号以 2026-12-27/28 工作区当前文件为准；若主线随后改动，引用行号可能位移，但引文内容可定位。
