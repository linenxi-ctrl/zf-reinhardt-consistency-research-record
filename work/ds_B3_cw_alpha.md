# B3　第 12 轮 CW_α 瓶颈：逐截段见证不能合并，归约到第 28 轮低支撑打包

日期：2026-12-28　子代理：`b3-cw`（任务 `task-37`）
对象：[FixedTests](../02_覆盖与正规理想分支/FixedTests.md)、[UniversalTrace](../02_覆盖与正规理想分支/UniversalTrace.md)、
[SeparatorLimits](../02_覆盖与正规理想分支/SeparatorLimits.md)、[12_BK_BC_BP_audit](12_BK_BC_BP_audit.md)、
[Round28Summary](../01_主线/Round28Summary.md)

**裁决：归约合并（不升级为下一轮主线，不建议报"可突破"）。**
理由两句：CW_α 的两条已有充分条件（D3 的 $\Theta(S)\le\operatorname{cf}^V(h)$、D4 的"有界截断唯一决定"）在第 15 轮被**否证**（$\Theta(S)>h$、每个邻域 $\Theta(X_\eta)>\operatorname{cf}^V(h)$、无任何固定截段唯一决定、目标在每个邻域都有另一张真实轮廓）；剩下的义务与第 28 轮全局 small-family 试金石共享同一个未证的「逐层小性 ⇒ 整体打包」原理，是同一缺口（低支撑打包 / $[\eta,\eta^+)$ 编码层 / HOD amenability）的另一外观。CW_α 本身未被否证，**不判硬阻塞封死**。

---

## 0　范围、自检与披露

- 全部推导只在 $\mathsf{ZF}(j)$ 的纸面框架内；**不使用** AC、DC、可数选择、后继基数正则性、未声明的良序。不套用方案一、方案三 N1–N4、NS1–NS5、第 19–27 轮纯读数不等式，不碰 $D\in P(h)$、$j(J_n)=J_{n+1}$。
- 未修改任何 canonical 文件（`STATUS/HANDOFF/PROJECT_MAP/README/01_主线/02_覆盖与正规理想分支/03_辅助/04_审计/05_Lean形式化`）；只写本文件；不写 Lean。未读取 `work/gpt_log/` 与 `D:\CodexData\`。
- skill 检查：当前可用 skill 目录（HOI4、Office、DSH、逆向、NMS 等）与本任务**无匹配**，未加载任何 skill。
- 第 14 轮勘误沿用：$Q_i=j^i(j\restriction V_\Gamma)$ 最终固定每个 $\alpha<\Gamma$，压倒性关系是 $Q_i(j^i(x))=j^{i+1}(x)$；$h$ 是 $\delta$ 的纯一阶可定义对象，$j(h)=h$。
- 下文凡引用的既有结论都标出处；本报告新增的只是"整理、否定性归纳、同型归约的精确表述"三件，不新证大定理。

---

## 1　CW_α 的精确内容与全部参数

### 1.1　格与参数

沿用第 12 轮原子分支的全部设定：在 HOD 中 $\chi$ 正则且强极限，$\delta<h<\tau=(2^h)^{\mathrm{HOD}}<\chi$，$U$ 为 HOD 中 $\chi$ 上的正规测度，$T$ 为相应原子（测度），$\mathcal E\subseteq\mathcal D_T$ 序数可定义正族；$s=(n,u)$、$y\in I$、$\alpha<\chi$；$K_{s,y},K_s,L_s(y)$ 如 [MatchedSuccessors](../02_覆盖与正规理想分支/MatchedSuccessors.md) §2–3。

固定一个 BC 好步骤（贡献 $s,y,\alpha$），固定

$$
D=E_n,\qquad W=E_{n+1},\qquad z\in L_s(y),\qquad
W'\in W_{u,z}\ \text{（取自 (BC)）},\qquad
\text{原见证 }d,e .
$$

记
$$
S=\Bigl\{t=d'\restriction V_h=e'\restriction V_h\;:\;
v_{\mathfrak w'}\in\mathcal E,\ A(v_{\mathfrak w'})=\alpha,\ E'_n=D,\ w'_n=z,\ E'_{n+1}=W'\Bigr\} ,
$$
$s_0=d\restriction V_h$（原见证的轮廓）。这是 [ProfileOrbits](../02_覆盖与正规理想分支/ProfileOrbits.md) §1 的 $S_F$（取 $F=\varnothing$），即"原始 BC 候选格"的轮廓集。

### 1.2　CW_α 的量词（写成两条）

$$
\text{(BC 给的)}\qquad \forall\beta\in K_{s,z}\ \forall\xi<h\ \exists\mathfrak w':
\ v_{\mathfrak w'}\in\mathcal E,\ A(\cdot)=\beta,\ E'_n=D,\ w'_n=z,\ E'_{n+1}=W',
\ d'\restriction V_\xi=d\restriction V_\xi,\ e'\restriction V_\xi=e\restriction V_\xi . \tag{BC}
$$

$$
\text{(CW}_\alpha\text{)}\qquad \exists\mathfrak w':
\ v_{\mathfrak w'}\in\mathcal E,\ A(\cdot)=\alpha,\ E'_n=D,\ w'_n=z,\ E'_{n+1}=W',
\ d'\restriction V_h=d\restriction V_h,\ e'\restriction V_h=e\restriction V_h. \tag{CW$_\alpha$}
$$

（这是 [ds_D_common_witness](ds_D_common_witness.md) §6.3 的最小格；"共同"是逐 $(\beta,z,\text{参数})$ 格的，跨 $z$ 不共用，见 ds_D §4.1(5)。）等价地，取 $s_0=d\restriction V_h$，则

$$
\text{(CW}_\alpha)\quad\Longleftrightarrow\quad
\forall\xi<h\ \exists s\in S\ (s\restriction V_\xi=s_0\restriction V_\xi)\ \Longrightarrow\ s_0\in S . \tag{1.1}
$$

即"逐层逼近一个点"是否等价于"该点落在这个集合里"。这里**没有逆极限问题**：$V_h=\bigcup_{\xi<h}V_\xi$，各层截断的唯一粘合就是已存在的 $s_0$；缺的只是"这个极限对象是否实现"（ds_D §2.3(3)）。

### 1.3　与 ds_D 判据的一致性

ds_D §2.5 的 D1（递减族交）在纯 ZF 中给出：若 $\Theta(S)\le\operatorname{cf}^V(h)$，则 $\forall\xi\exists$ 推出 $\exists\forall$。这是本格上**唯一**已知的充分条件（D3），外加 D4（某层截断唯一决定整张轮廓）。

---

## 2　不能合并（命题 CW-1）

### 2.1　D3 路线的前提在本格不成立

[ProfileOrbits](../02_覆盖与正规理想分支/ProfileOrbits.md) 定理（第 21–24 行）：
$$
\text{对每个非空 }S_F:\qquad S_F\twoheadrightarrow h,\qquad \Theta(S_F)>h .
$$
（$S_F$ 是固定有限个序数对后的全格子集，$F=\varnothing$ 即本格的 $S$。）

[LocalProfileWidth](../02_覆盖与正规理想分支/LocalProfileWidth.md) §3 推论（第 67 行）：对每个 $\eta<h$，
$$
X_\eta:=\{t'\in S':t'\restriction V_\eta=t_0\restriction V_\eta\},\qquad
\Theta(X_\eta)>\operatorname{cf}^V(h) .
$$
（即使 $h$ 正则也成立；证明用 $X_\eta$ 中序数作用与 $t_0$ 首次不同的序数值域在 $h$ 中无界，再加 $\operatorname{cf}^V(h)$。）

因此 **$\Theta(S)\le\operatorname{cf}^V(h)$ 是假命题**（在本格、在每个邻域都 $>\operatorname{cf}^V(h)$）；D3 的假设不成立。**D3 路线在本格永久关闭**（不是"未证"）。
（前述出处的 $\Theta$ 用"不能从子集满射到的最小序数"，与 BO、AT、D 报告的用法一致。）

### 2.2　D4 / 孤立点路线被否

ProfileOrbits §5 第 96 行：对某个 $\eta<h$，"$t\restriction V_\eta$ 唯一决定 $t$ 在 $h$ 以下的**序数作用**"会经截断分解违反 $h$ 的封闭性。故
$$
\forall\eta<h\ \exists t,t'\in S:\quad t\restriction V_\eta=t'\restriction V_\eta,\quad t\restriction h\neq t'\restriction h .
\tag{2.1}
$$
即 D4 的前提（截断映射单射）在全格上对任何 $\xi_0<h$ 都不成立。

另一条"目标轮廓是孤立点 ⇒ 共见"的局部正面结论（ProfileOrbits §5 第 102 行）：若 $t_0$ 是实际格 $X$ 的孤立点（某个 $V_\eta$ 截断在 $X$ 中只由 $t_0$ 实现），则 $t_0\in Y$（候选格）。但是 LocalProfileWidth §3 第 68 行：**在实际格本身取 $S'$，原目标在每个邻域中都有另一张真实轮廓**，即 $t_0$ 在 $X$ 中**不是孤立点**。故这条正面通道不能用在关键场合。

### 2.3　逐点固定缺位（"整体固定"不够）

17 号记录 §8：由 BH 的有限参数闭包可得 $\operatorname{FixPar}(S)$——存在高位 $Q_i$ 固定 $S$ **整体**；但"$\exists$ 一张临界点超过 $\sigma$ 的 $Q_i$ **逐点**固定 $S$ 的每个轮廓"未证，且**已不可能**（若逐点固定，AtomOracle 的计数论证给出 $\Theta(S)<\delta$，与 $\Theta(S)>h\ge\delta$ 矛盾）。所以 17 §8 设想的"逐点固定 ⇒ $\Theta<\delta$ ⇒ D3 闭合"路线也关闭。

### 2.4　抽象反例说明"不是缺选择"

ds_D §2.5 的 D2′（ZF 中可证，ZFC 中也成立）：
$S=\{f\in{}^h2:\operatorname{supp}f\ne\varnothing\ \text{有限}\}$，$s_0\equiv0$。
对每个 $\xi$，$f_\xi=\chi_{\{\xi\}}\in S$ 满足 $f_\xi\restriction\xi=s_0\restriction\xi$；但 $s_0\notin S$；且 $\Theta(S)=\Theta(h)\ge h^+>h\ge\operatorname{cf}(h)$。
故 **仅凭"每层有见证"推不出"有共同见证"，且这与 AC 无关**。D2′ 的 $S$ 不是由见证递归产生，所以它**不是** $\mathsf{ZF}(j)$ 反例（ds_D §6.4）；但它说明"逐层非空不能合并"是判据被违反时的必然现象。

### 2.5　小结（命题 CW-1）

> **CW-1（否证性，ZF(j) 中成立）。**
> 对第 12 轮原子分支的任一 BC 好步骤、任一候选右秩 $z$、实际极限 $\alpha$，令 $S$ 如上、$X_\eta$ 为 $\eta$-邻域、$s_0$ 为实际轮廓。则
> 1. $\Theta(S)>h$，且 $\forall\eta<h\ \Theta(X_\eta)>\operatorname{cf}^V(h)$；
> 2. $\forall\eta<h\ \exists t,t'\in S$ 在 $V_\eta$ 上一致、在 $h$ 以下分叉——无任何 $\xi_0<h$ 使截断映射单射；
> 3. $s_0$ 在 $S$ 的每个邻域都不是孤立点；
> 4. 因而 D3、D4 两条充分条件的前提在本格都不成立，"整体固定"不能升级为"逐点固定"；
> 5. 由此，**现有材料不能把 (BC) 的逐截段见证合并成 CW_α 的共同见证**。

---

## 3　"直接构造 $B_*$ 分离集合"不是独立路线

### 3.1　$B_*$ 分离 ⇒ 立即矛盾（BF 的 $\mathcal B_D$-一致）

在 BF 好步骤，对候选对 $P,Q$（$P\ne Q$，右秩不同）有
$$
P\cap\mathcal B_D=Q\cap\mathcal B_D
$$
（[ParentTrace](../02_覆盖与正规理想分支/ParentTrace.md) 定理 BF；$\mathcal B_*\subseteq\mathcal B_D$）。若存在 $A\in\mathcal B_*$ 分离 $P,Q$（$A\in P,\ A\notin Q$），则 $A\in\mathcal B_D$ 与上式冲突，**立即得到矛盾**。故"构造 $B_*$ 分离集合"是**收尾**，不是独立的中间引理（12 号审计 §2 的条件闭合定理）。

### 3.2　$B_*$ 外的分离集合必为"$m_A=\mathrm{id}$ 于弱正规大集"

对 BK/BF 候选对的**任一**分离集合 $A\subseteq h$，已证
$$
A\notin\mathcal B_*,\qquad
\{\xi<h:m_A(\xi)=\xi\}\in N,\qquad
\{\xi<h:m_A(\xi)<\xi\}\notin N
\tag{3.1}
$$
（任一含尾段的弱正规 $N$）（BP + [ds_B_rank_descent](ds_B_rank_descent.md) 定理 5.1；BP 的 $N$ 存在性需 $h^h/D$ 良序条件，见 SeparatorLimits §5）。因此"在弱正规 $N$ 的大集上 $m_A(\xi)<\xi$"对 BK 分离集合**是假命题**，不是待证目标（ds_A A5/A6）。

### 3.3　结论

- 构造 $A\in\mathcal B_*$ 区分候选对 ⇒ 已完成 $\mathsf{ZF}(j)$ 的不一致证明（它等价于冲突）；
- 构造 $A\notin\mathcal B_*$ 区分候选对 ⇒ 存在（由 $P\ne Q$ 可取），但 (3.1) 说明它到不了矛盾，且项目已证 $A\notin\mathcal B_*$；
- 由共同见证直接得到分离集合：**不成立**（17 号 §9："(CW_α) 本身只解决见证合并，不自动给出这个分离集合"）。

故"直接构造 $B_*$ 分离集合"路线**永久关闭**（作为中间路线），只剩两种可能：要么直接完成反证，要么不产生新信息。

---

## 4　与第 28 轮的同型归约（命题 CW-2）

### 4.1　量词骨架对照

第 28 轮全局 small-family 试金石（Round28Summary §四）：
$$
\exists X\subseteq\mathcal E_\delta\quad
j\restriction V_\delta\in j(X)\ \land\ \forall\xi<\delta\ \sup\{K(\xi):K\in X\}<\delta .
\tag{SF}
$$
若成立，令 $f(\xi)=\sup\{K(\xi):K\in X\}$，则 $f:\delta\to\delta$，$j(f)$ 在 $j$ 值域并逐点压住 $j\restriction\delta$，与 eventually-dominating 障碍冲突（HANDOFF §六.1）。

把二者按"整体条件 + 逐层条件"拆开：

| | 整体条件 | 逐层条件 | 待证 |
|---|---|---|---|
| SF | $j\restriction V_\delta\in j(X)$ | $\forall\xi<\delta\ \sup_{X}K(\xi)<\delta$（**逐坐标有界**） | $\exists X$ 同时满足两者 |
| CW_α | $v_{\mathfrak w'}\in\mathcal E,\ A(\cdot)=\alpha,\ E'_n=D,\ w'_n=z,\ E'_{n+1}=W'$（**整体**） | $\forall\xi<h\ d'\restriction V_\xi=d\restriction V_\xi,\ e'\restriction V_\xi=e\restriction V_\xi$（**逐截段**） | $\exists\mathfrak w'$ 同时满足两者 |

共同骨架：$\exists$ 整体对象 $\wedge$ $\forall$ 层 局部条件；且"逐层已有"与"整体要有"之间的桥都缺：$\forall\xi\exists$ 不能推到 $\exists\forall$（D2′），$\forall\xi$ 逐坐标有界不能推到 $\exists X$ 的像成员（SF 的无小定理）。

### 4.2　三处同型（精确对应，不是等价）

1. **低支撑覆盖缺口。**
   第 28 轮的 $\Xi=H$ 问："是否所有 $\mathcal W^\infty$ 的高秩都可由某个底 $\alpha<h$ 的商位置逼近。" 本格对应问：候选右秩 $z\in L_s(y)$（$\operatorname{otp}L_s(y)\ge\chi$）的高秩是否由同一个低限制 $s_0$ 的见证压住。两者都是"把高秩对象压到一条低支撑曲线"的同一问题（Reinhardt-rank-boundary §6、§12）。
2. **$[\eta,\eta^+)$ 编码层。**
   根族 $X_\eta$ 在 $\xi<\eta$ 自动有界（$K(\xi)<\eta$），失控被精确推到 $[\eta,\eta^+)$（Reinhardt-rank-boundary §13；$[\eta,\eta^+)$ 收紧见第 33 轮）。本格对应：$X_\eta$ 对每个 $\eta<h$ 的**低段**（$V_\eta$ 截断）都实现，分叉出现在任意层的 $[\eta,h)$（LocalProfileWidth：$\forall\eta,\lambda<h\ \exists a\in[\eta,h)$，$\operatorname{otp}\{t'(a):t'\in X_\eta\}\ge\lambda$）。两边都是"低段自动有、失控在指定层以上"，只是层长（$\delta$ vs $h$）与对象（嵌入 vs 轮廓）不同。
3. **HOD amenability 缺口。**
   第 28 轮：HOD 中的规范分割/测度/尾模型不能自动成为 $V$ 中可用的 $j$-不变对象。本格对应：$\operatorname{FixPar}(S)$ 只给**整体**固定（存在 $Q_i$ 固定集合 $S$ 本身），而"逐点固定 $S$ 的成员"缺位；这不是集合不够大，而是 HOD 层的定义性（$U$、$\chi$ 正则、测度完备）不能搬运成 $V$ 层的逐点固定。§2.3 已证逐点固定不可能（否则 $\Theta(S)<\delta$ 与 $\Theta(S)>h$ 冲突）。

### 4.3　没有已证的双向蕴含

**必须精确表述**：本报告**没有**证明"S$\Rightarrow$CW_α"或"CW_α$\Rightarrow$SF"中的任一条。

- **SF ⇒ CW_α 不是有趣的蕴含**：SF 与 eventually-dominating 矛盾，故 SF 在 $\mathsf{ZF}(j)$ 中**不可能成立**（无 small 定理）；从不可能前件推任何命题都真，但不能当工具用。
- **CW_α ⇒ SF 不能由现有材料推出**：CW_α 只给**一份**见证 $\mathfrak w'$（$s_0\in S$），给不出 SF 需要的整族 $X\subseteq\mathcal E_\delta$；而且见证是合格图 $V_\tau\to V_\tau$（$\tau>h>\delta$），限制到 $V_\delta$ 是 $\mathcal E_\delta$ 的候选，但 SF 还要"$j\restriction V_\delta\in j(X)$"这一**像成员条件**——CW_α 的存在性见证给不出它。$j(X)$ 的成员条件是外层条件，不能从单份见证猜测。
- 所以"归约合并"的精确含义是：**CW_α 与 SF 共享同一个未证原理（LP），而不是一方化为另一方**。

> **（同型归约，命题 CW-2）**
> 设 LP 为"逐层小性 ⇒ 整体打包"的原理：对满足 FixPar 的族 $Y$ 与逐层非空 $X_\xi\subseteq Y$，
> $$
> \forall\xi<h\ X_\xi\ne\varnothing\ \longmapsto\ \bigcap_{\xi<h}X_\xi\ne\varnothing
> $$
> 的可用判据由小性（$\Theta\le\operatorname{cf}$、有界决定、逐点固定）提供。
> 则：(i) CW_α 的证明义务是 LP 在"见证轮廓格"上的一个实例；(ii) SF 的成立是 LP 在"根族 $X_\eta$"上的一个实例（逐坐标有界不是小性而是逐层有界，同属 LP 的形态）；(iii) 二者都不蕴含对方（§4.3 前两条）；(iv) 因此 CW_α **归约合并**到第 28 轮的低支撑打包缺口，不引入新原理。

### 4.4　归约的成果与边界

**成果**：CW_α 的**两条**赋充分条件（D3、D4）在第 15 轮之后不能再用；本格的 $\Theta(X_\eta)>\operatorname{cf}^V(h)$（每个邻域）说明"轮廓族太大"不是技术性遗漏，而是**逐层大分叉的必然**。这与第 28 轮"自然根族在低坐标自动有界、失控被推到 $[\eta,\eta^+)$"是同一类现象。
**边界**：这不构成"CW_α 假"。CW_α 本身仍可能真——只真不是现有工具能证明的。

### 4.5　对"暗含"一词的精确回答

第 28 轮 §四的原话是："只推进一个明确的 $(CW_\alpha)$ 版本，并检查它是否已经暗含上述低支撑打包。"本报告的答案是**否定式**，并把量词写清：

- 若"暗含"指"CW_α ⇒ 低支撑打包"，则**未证**；§4.3 已给出不能直接推出的两处原因（见证是单一对象、像成员条件是外层条件）。
- 若"暗含"指"低支撑打包 ⇒ CW_α"，则 **不能当成有意义的蕴含**：SF 与 eventually-dominating 冲突（无 small 定理），前件在 $\mathsf{ZF}(j)$ 中不可满足。
- 可成立的是**同型**（CW-2）：二者共享"逐层 $\exists$ 不能整体 $\exists$"的 bridge，且都需要一个未证的小性/打包原理；CW_α 的每一条已否判据（$\Theta$ 界、有界决定、逐点固定）恰是 SF 那头"逐坐标有界/像控制"缺口的对应物。

因此验收结论不是"CW_α 暗含 low support packing"（这需要新证明），而是"CW_α 与 low support packing 是同一个未证原理的两种实例"——正是"归约合并"的含义。

---

## 5　隐藏选择与 I1 校准自检

### 5.1　隐藏选择

本报告新写的只有整理与否定性归纳，逐项检查：

| 步骤 | 是否用选择 |
|---|---|
| 取 $z\in L_s(y)$、取 $W'$（BC、BF 的存在实例） | 否（单个存在实例化；不要求同时选一列 $W'$） |
| $\Theta$ 的定义与 D1 的递减族交（ds_D 引理 D1） | 否（D1 证明只用分离、替代、良序集序型） |
| ProfileOrbits / LocalProfileWidth 的推导 | 项目已复核：HOD 内用 Ulam–Solovay（HOD 有 AC，但只是内模型），外部只取 $\Theta$ 与序数；报告不把 HOD 的 AC 当作 $V$ 的 AC |
| 取 $\min$、取上确界、取 $X_\eta$、$\operatorname{FixPar}$ | 否（序数最小元、替代、分离） |
| BF 的 $\mathcal B_D$-一致 | 否（引用） |
| BP 的弱正规 $N$ | 需 $h^h/D$ 良序（已有的 $D\in\mathcal W_h$ 定义与假设；SeparatorLimits §5）；报告照原样标为条件 |

结论：本报告的否证性结论**没有隐含 AC/DC/可数选择/后继正则性**；若有隐藏选择，最可能在 BP 一路，故 §3.2 的两处用 BP 的结论都标注"条件于弱正规 $N$ 存在"。

### 5.2　I1 校准

- **问**：CW_α 的证明义务能否在 $\mathsf{ZFC}+\mathrm{I1}$（存在 $i:V_{\lambda+1}\to V_{\lambda+1}$ 非平凡初等，$\lambda=\sup_n i^n(\operatorname{crit}i)$）中复现？
- 答：**不能直接复现；本报告未能构造 I1 反例模型**（也未证明不存在）。理由：
  1. CW_α 的整个格（$h,\delta,\chi,U,T,\mathcal E$）建立在 AdaptiveCover §2 的最小高度 $h$ 上；$h$ 的存在性归谬用 $j(H)=H$（$H$ 由 $\delta$ 纯一阶定义、$j:V\to V$）。I1 中只有 $V_{\lambda+1}$ 的自嵌入，$j(H)$ 这一步没有对应物。
  2. 第 14 轮 $Q_i$ 尾固定引用 $j:V\to V$ 的全局性（$j^i(j\restriction V_\Gamma)$ 序列被 $j$ 送到尾序列）。
  3. HOD 测度 $U$、$\chi$ 在 HOD 中的正则强极限、测度原子 $T$、正族 $\mathcal E$ 也没有 I1 内的对应构造。
- 但校准判据（红线 1）仍适用：**若有人给出 CW_α 的证明只用到 $j$ 的 $V_\lambda$ 或 $V_{\lambda+1}$ 片段**，则该证明在 $\mathsf{ZFC}+\mathrm{I1}$（或 $\mathsf{ZF}+\mathrm{I0}$）中可复现，不可能推出 $\mathsf{ZF}(j)$ 矛盾。检查现有材料：CW_α 的证明义务用到 $h$ 的全局性和 $Q_i$ 尾固定，**不**属于可复制的片段型；故红线 1 在这里"不适用"，**不能**以此判死 CW_α。
- **结论**：I1 校准在本点**不能永久关闭 CW_α 本身**，只能作为"禁止某类证明"的判据。可永久关闭的是 §2–§3 列出的具体路线。

### 5.3　永久关闭清单

1. **D3 路线**（$\Theta(S)\le\operatorname{cf}^V(h)$ ⇒ 共同见证）：前提被 ProfileOrbits 与 LocalProfileWidth 否（§2.1）；**永久关闭**。
2. **D4 路线**（有界截断唯一决定 ⇒ 共同见证）与孤立点路线：被 ProfileOrbits §5、LocalProfileWidth §3 否（§2.2）；**永久关闭**（在"全格"及其每个邻域上）。
3. **逐点固定路线**（FixPar ⇒ 逐点固定 ⇒ $\Theta<\delta$ ⇒ D3）：被 $\Theta(S)>h$ 反证，**永久关闭**（§2.3）。
4. **"直接构造 $B_*$ 分离集合"作为独立中间路线**：若 $A\in\mathcal B_*$ 则立即矛盾（BF），若 $A\notin\mathcal B_*$ 则被 BP 判为"$m_A=\mathrm{id}$ 于弱正规大集"，到不了矛盾（§3）；**永久关闭**。
5. **求和表示 + 严格退缩路线**（12 轮 §6 原表述）：被 BP+BO 判为假（ds_B 定理 5.1、ds_A A5）；**永久关闭**。
6. **不关闭**：CW_α 本身（未证未否）；$L1$（求和表示可比性，独立缺口）；第 8/9 轮两条分支（独立必需分支，见 HANDOFF §五.3）。

---

## 6　依赖表（含是否用选择）

| 依赖 | 用途 | 用选择？ |
|---|---|---|
| [MatchedSuccessors](../02_覆盖与正规理想分支/MatchedSuccessors.md) §1–§3、§5 (M) | $\forall\beta\forall\xi\exists\mathfrak w'$；$L_s(y)$、$K_s$ | 否（项目复核；$K_s$ 的对角交在 HOD 内） |
| [MatchedSuccessors](../02_覆盖与正规理想分支/MatchedSuccessors.md) §4 | $\operatorname{otp}L_s(y)\ge\chi$、$\alpha\in K_s\cap K_{s,y}$ | 否 |
| [ProfileOrbits](../02_覆盖与正规理想分支/ProfileOrbits.md) 定理、§5 | $\Theta(S_F)>h$；截断不决定序数作用；孤立点正面结论 | 否（HOD 内 Ulam–Solovay 只是内模型；外部只取 $\Theta$） |
| [LocalProfileWidth](../02_覆盖与正规理想分支/LocalProfileWidth.md) §2–§3 | $\Theta(X_\eta)>\operatorname{cf}^V(h)$；目标非孤立点 | 否（同上） |
| [ProfileTests](../02_覆盖与正规理想分支/ProfileTests.md) §2、§4 | 整图检验 ℒ 内的 CW_α；每格都有 ℒ 外轮廓 | 否（同上） |
| [ds_D_common_witness](ds_D_common_witness.md) §2.3–§2.5、§6.3 | D1、D2′、D3、D4；(CW_α) 的最小格 | 否（纯 ZF） |
| [17_gpt_independent_cw_alpha](17_gpt_independent_cw_alpha.md) §8–§9 | FixPar(S) 整体固定不足；CW_α 不推出分离 | 否 |
| [ParentTrace](../02_覆盖与正规理想分支/ParentTrace.md) 定理 BF | $P\cap\mathcal B_D=Q\cap\mathcal B_D$；都在 $\mathcal B_*$ 上一致 | 否 |
| [SeparatorLimits](../02_覆盖与正规理想分支/SeparatorLimits.md) §3–§5（BN、BO、BP） | $\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h)$；$m_A$；BP | BN/BO 否；BP 的 $N$ 存在性需 $h^h/D$ 良序（§5 已写条件） |
| [ds_B_rank_descent](ds_B_rank_descent.md) 定理 5.1 | $A\in\mathcal B_*\iff\{\xi:m_A(\xi)<\xi\}\in N$ | 否 |
| [ds_A_sum_representation](ds_A_sum_representation.md) A1/A2/A5/A6 | 求和表示 ⇒ 分离；BP 否；严格退缩假 | 否 |
| [12_BK_BC_BP_audit](12_BK_BC_BP_audit.md) §2 | 条件闭合定理（$A\in\mathcal B_*$ 分离 ⇒ 矛盾） | 否 |
| [Round28Summary](../01_主线/Round28Summary.md) §四、[HANDOFF](../HANDOFF.md) §六.1 | SF 试金石与 eventually-dominating | 否 |
| [Reinhardt-rank-boundary](../01_主线/Reinhardt-rank-boundary.md) §6、§13 | 低支撑覆盖 Ξ=H；$[\eta,\eta^+)$ 失控 | 否（引用） |

---

## 7　精确缺口、反例与下一步（≤3 条）

**精确缺口（唯一）**：
> 在固定 BC 好步骤（$s,y,\alpha,z,D,W'$）与固定原见证 $d,e$ 下，
> $$\exists\mathfrak w'\ [\cdots,\ d'\restriction V_h=d\restriction V_h,\ e'\restriction V_h=e\restriction V_h]$$
> 即 $s_0\in S$。已知 $\forall\xi<h\ \exists s\in S\ (s\restriction V_\xi=s_0\restriction V_\xi)$（BC §5），但 D3、D4 两条判据前提在本格都是假（§2）。

**反例（抽象，不是 ZF(j) 反例）**：ds_D §2.5 的 D2′（$\Theta(S)\ge h^+>h\ge\operatorname{cf}(h)$，$\forall\xi\exists$ 但 $s_0\notin S$）；它满足 (H) 不满足 (C)，说明缺少小性时这不是技术细节。**没有**与真实两图递归相容的失败见证（ds_D §6.4 列出了构造条件，未做到；本报告也不声称能造）。

**下一步（≤3 条，可执行）**：
1. **不再**把 D3/D4/逐点固定/孤立点当作工具去进攻 CW_α——它们已被否（§5.3）。
2. 若要继续 CW_α 这一格，唯一还活着的入口是 ProfileTests §2 的**整图检验**：但对每格都存在 ℒ 外轮廓（§4 定理），所以必须先能证明"实际轮廓 $s_0\in\mathcal L$"或把 ℒ 扩大；这两项目前都没有来源。建议登记为**阻塞项**，不要列为下一轮主攻。
3. 若要攻第 28 轮的不小族试金石，入口是 §4.1 的 SF；不要通过 CW_α 绕（没有已证的互推）。

---

## 附：没有做的事

- 未改任何 canonical 文件；只写本文件；不写 Lean。
- 未证明 $\mathsf{ZF}(j)$ 不一致或一致；未声称 CW_α 证成或否证。
- 未读取 `work/gpt_log/` 或 `D:\CodexData\`。
- 未把 D2′ 当作 $\mathsf{ZF}(j)$ 反例；未把 I1 校准当作独立性结论（"I1 不能复现"是当前材料的边界，不是元数学定理）。
- 未重复 ds_D（D）、ds_A（A）、ds_B（B）、ds_B4（B4）的独立结论；只在 §4 用其作同型对照。
