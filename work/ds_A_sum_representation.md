# A　求和表示路线：BK 候选右投影之间没有已知的求和表示

日期：2026-12-27　作者：ds-a-sum（A 子任务）
唯一写文件：`work/ds_A_sum_representation.md`（未修改任何其它文件）

> **边界声明**：本报告没有证明 $\mathsf{ZF}(j)$ 不一致，不声称得到了它。全文严格区分
> **已证 / 条件成立 / 未解决**。文中的「已证」只相对于本报告列出的既有定理与定义；
> 标为「未解决」的命题不得当作已证使用。
>
> **skill 检查**：本任务是纯集合论推导，本会话可用 skill 清单中没有匹配项，未加载 skill。

---

## 0　结论（摘要）

### 0.1 一句话

**A 路线（BK 候选之间先取求和表示，再用对角递归得分离集合）在第一步就断了：现有全部文件没有给出两个不同右秩的 BK 候选（右投影）之间的 $P\triangleleft_h Q$ 或反向之和。** 这一缺口不是技术细节：No-Berkeley 的 $\triangleleft$ 只有良基性与传递性（引理 2），没有线性性；BK/BF/BG 只给「同父、同 $\mathcal B_*$ 记录、右秩不同、无可定义函数投影」，没有一个字把它和 $\triangleleft$ 联系起来。第二段（由 $A_w$ 再得低秩参数）还有独立的、更强的障碍：对 BK 候选的**任何**分离集合，所需「严格退缩」在任一弱正规 $N$ 上**为假**（这已由 BP + `ds_B` 的 T5 证明）。因此 A 路线不能作为一条独立推进的中间路线；把它走通就等于完成反证。

### 0.2 分条状态

| 编号 | 内容 | 状态 |
|---|---|---|
| **A0** | 在一个 BF 好步骤（`ParentTrace.md` 定理 BF，是 BK 候选类的加细；见 §1.3 的说明）的右秩类 $\Lambda_s(y)$（$\operatorname{otp}\Lambda_s(y)\ge\alpha\ge2$）中取 $z\ne y$ 及其候选 $W'$，令 $P=r_*W,\ Q=r_*W'$：则 $\rho_h(P)=y\ne z=\rho_h(Q)$，$P\ne Q$，$P\cap\mathcal B_*=Q\cap\mathcal B_*$，且 $P,Q\in\mathcal W_h$。 | **已证**（引用 BF，其含 (BK) 的 $\mathcal B_*$ 相等）；见 §1.3 |
| **A1** | 若 $P\triangleleft_h Q$ 由 $w$ 见证，则存在唯一的 $A_w\subseteq h$，$i\in A_w\iff A_w\cap i\notin w_i$，且 $A_w\in P\iff h\setminus A_w\in Q$；特别地 $A_w$ 区分 $P,Q$。 | **已证**（纯 ZF，条件于存在 $w$）；见 §3 |
| **A2** | 若 $P,Q$ 是 BK 候选对（$P\ne Q$ 且 $P\cap\mathcal B_*=Q\cap\mathcal B_*$，且 BF 给 $P\cap\mathcal B_D=Q\cap\mathcal B_D$），则**任何**见证 $P\triangleleft_h Q$（或反向）的 $w$ 都不可能是由 $D$、有限序数、有限个 $V_h$ 参数可定义的对象；更精确地 $A_w\notin\mathcal B_D$（而 $\mathcal B_*\subseteq\mathcal B_D$，故 $A_w\notin\mathcal B_*$），$w\notin\mathrm{HOD}$。 | **已证**（用 BF 的 $\mathcal B_D$ 一致与 A1 的分离）；见 §4 |
| **A3** | BK 候选对之间存在 $P\triangleleft_h Q$ 或 $Q\triangleleft_h P$ 的求和表示。 | **未解决（无来源）**；见 §5、§6 |
| **A4** | 若 A3 成立，再要求 $A_w\in\mathcal B_*$（等价地 $\{m_{A_w}(\xi)<\xi\}\in N$，任一弱正规 $N$；或仅要求 $A_w\in\mathcal B_D$，即 $A_w$ 可由 $D$、有限序数、$V_h$ 参数定义——较弱，也够），即可得矛盾。 | **已证（条件闭合）**；见 §4.2 |
| **A5** | 对 BK 候选的任意分离集合 $A$（含 $A_w$），对每个弱正规 $N$ 有 $\{\xi<h:m_A(\xi)=\xi\}\in N$，故 $\{\xi<h:m_A(\xi)<\xi\}\notin N$。 | **已证**（BP + BO，`ds_B` 定理 5.1）；见 §4.3 |
| **A6** | 「存在弱正规 $N$ 的 大集上 $m_A(\xi)<\xi$」作为独立中间目标。 | **已证为假**（对 BK 分离集合）；见 §4.3 |

### 0.3 四个必须记住的边界

1. **不许把不同右秩升格为可比较**：$\rho_h(P)=y\ne z=\rho_h(Q)$ 只说明 $P\ne Q$；它不推出 $P\triangleleft_h Q$ 也不推出反向。唯一可得的纯序数约束是：**若** $P\triangleleft_h Q$ 则 $y<z$；若 $Q\triangleleft_h P$ 则 $z<y$（因为 $\rho_h$ 是严格比较的秩函数）。
2. **不许把 A3 的否定当成已经证明**：本报告没有构造出「否定的实例」，也没有排除将来某个定理证明 A3。A3 既未证也未否。
3. **不许把逐截段见证升级为全程共同见证**：本报告的 A1 证明根本不用见证，但**任何**试图由「两张见证图的递归」造出 $w$ 的论证都会用到未证明的共同见证（`ds_D_common_witness.md` 的 (CW$_\alpha$)）。这一类论证现在不合格。
4. **不许把「有求和表示」当成「分离 + 矛盾」**：A1 只把 A3 转成分离；没有 A4 的第二步，得到的只是 $\mathcal B_*$ 外的分离集合，而 BP 恰好预测这种情形。

---

## 1　候选的完整定义与全部参数

### 1.1 环境参数（全部是 BK 的前提里已经固定的）

在 $\mathsf{ZF}(j)$ 中：$j:V\to V$ 是非平凡初等类嵌入（初等性只对纯集合语言，允许含 $j$ 的分离和替代）。记

$$
\kappa=\operatorname{crit}(j),\quad \kappa_i=j^i(\kappa),\quad
\delta=\sup_{i<\omega}\kappa_i,\quad j(\delta)=\delta,
$$
$h>\delta$ 为 `AdaptiveCover.md` §2 的最小高度（$h$ 是封闭的极限序数，$j(h)=h$，且对 $\xi<h$ 有 $\Theta(V_\xi)<h$；见第 14 轮勘误后 `work/08_briefing_for_gpt.md` §3、`work/01_Qi_audit.md`）。记
$$
\nu=\operatorname{cf}^V(h),\qquad H:=H(h)=\operatorname{ran}(\rho_h)\ (\text{序数}),\qquad I:=[h,H).
$$
（$\nu$ 满足 (BA)：$\nu<\kappa$ 或 $\nu\ge\delta$，`CofinalityMerge.md` §1。$H\ge h$。）

**第十二轮原子分支的固定数据**（`UniversalTrace.md` 第 5 行、`AtomOracle.md` 开篇）：在 HOD 中
$$
\chi\ \text{正则且强极限},\qquad \delta<h<\tau:=(2^h)^{\mathrm{HOD}}<\chi,
$$
$U$ 为 HOD 中 $\chi$ 上的正规测度，$T$ 为相应该测度的原子，$\mathcal E\subseteq\mathcal D_T$ 为一个序数可定义正族。固定检验公式 $\psi(t,\mathfrak w)$（`MatchedSuccessors.md` §1；可把有限多个检验用标签合并，并包含永真项）。

### 1.2 比较秩、投影与检验代数

- $\pi$：无参数序数定义、按「最大坐标再字典序」给 $h\times h\to h$ 编号的配对，双射；$l,r$ 为其左右投影（`Fibre.md` 第 5 行）。$l,r$ 均为序数可定义。
- $\mathcal W_h=\{D:D\subseteq\mathcal P(h)$ 是超滤子且 $h^h/D$ 良序$\}$（No-Berkeley §3 顶层定义）。对 $i<h$ 记
  $$
  \mathcal W_i=\{D: D\subseteq\mathcal P(i)\text{ 是 $i$ 上超滤子且对所有 }\eta<h,\ \eta^i/D\text{ 良序}\}.
  $$
- $\rho_h:\mathcal W_h\to H$：No-Berkeley §3 的顶层比较秩（$\triangleleft$ 的秩函数）。对 $\eta<H$，记 $X_\eta=\{D:\rho_h(D)=\eta\}$、$W_{u,y}$ 等。
- 对 $W\in\mathcal W_h$：$l_*W,\ r_*W\in\mathcal W_h$ 为投影像（商按与投影复合保序嵌入原商，故仍在 $\mathcal W_h$）。对 $u,y\in I$ 令
  $$
  W_{u,y}:=\{W\in\mathcal W_h:\rho_h(l_*W)=u,\ \rho_h(r_*W)=y\}.
  $$
- 固定检验代数（`FixedTests.md` §2；`SeparatorLimits.md` §3 已给 $\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h)$）：
  $$
  \mathcal B_*=\{R_0[t]:R_0\subseteq V_h,\ \operatorname{FixPar}(R_0),\ t\in V_h\}
        =\mathcal P(h)\cap\mathrm{OD}(V_h).
  $$
  它是集合代数，对序数可定义函数的逆像封闭（`FixedTests.md` 第 33 行），并且 $\mathcal B_*\subseteq\mathcal B_D$，其中
  $$
  \mathcal B_D=\{B\subseteq h: B\text{ 可由 }D,\text{ 有限个序数参数和有限个 }V_h\text{ 参数在 $V$ 中唯一定义}\}
  $$
  是 `ParentTrace.md` §2 的父项相对代数。$r$ 是序数可定义函数，故 $B\in\mathcal B_*\Rightarrow r^{-1}[B]\in\mathcal B_*$。
- **两个待比较的候选**：见 §1.3。

### 1.3 BK 候选对：完整定义与选取

**候选来自的表**（`MatchedSuccessors.md` §1–3，`BoundedProfiles.md` §2）：对状态 $s=(n,u)$ 与 $y\in I$、$\alpha<\chi$ 令
$$
T_{s,y,\alpha}(W)=\{t\in V_h:\exists\mathfrak w\ [v_{\mathfrak w}\in\mathcal E,\ A(v_{\mathfrak w})=\alpha,\ s_n=s,\ E_{n+1}=W,\ \psi(t,\mathfrak w)]\},
$$
$$
P_{s,y}(\alpha)=\{(W,t):W\in W_{u,y},\ t\in T_{s,y,\alpha}(W)\}.
$$
固定 $s,y$ 时 $P_{s,y}(\alpha)$ 在 $U$-大多个 $\alpha$ 上取唯一共同值 $P^*_{s,y}$，记 $K_{s,y}=\{\beta<\chi:P_{s,y}(\beta)=P^*_{s,y}\}\in U$，记 $T^*_{s,y}(W)$ 为共同表的 $W$-行，$\mathcal R^*_{s,y}=\{(l_*W,T^*_{s,y}(W)):W\in W_{u,y}\}$。固定 $s$ 后按 $\mathcal R^*_{s,y}$ 相等把 $I$ 分成右秩类，$y$ 所在类记 $L_s(y)$，它在好步骤满足
$$
\operatorname{otp}L_s(y)\ge\chi
\tag{BK-长类}
$$
（`MatchedSuccessors.md` §4、`UniversalTrace.md` §3）。$K_s\in U$ 为对角交（`MatchedSuccessors.md` §3），$\alpha\in K_s\cap K_{s,y}$ 在好步骤成立。

**BK 结论**（`UniversalTrace.md` §3 定理 BK，第 65–80 行；删去一个小族后逐序列、无穷多步成立）：记真实极限 $\alpha=A(v)$，实际父项 $D=E_n$，完整后继 $W=E_{n+1}$，实际右秩 $y=w_n(v)$；则对**每个** $z\in L_s(y)$ 存在 $W'\in W_{u,z}$ 满足
$$
\begin{gathered}
l_*W'=D,\qquad
\forall\beta\in K_{s,z}\quad B_{s,z,\beta}(W')=B_{s,y,\alpha}(W),\\
\boxed{W'\cap\mathcal B_*=W\cap\mathcal B_*},\qquad
\boxed{(r_*W')\cap\mathcal B_*=(r_*W)\cap\mathcal B_*}.
\end{gathered}
\tag{BK}
$$
其中 $B_{s,y,\alpha}(W)$ 是 `MatchedSuccessors.md` §1/`UniversalTrace.md` §2 的带标签记录，含永真项与两张见证图在 $V_\xi$（$\xi<h$）上的限制。**量词注意**：$W'$ 可以依赖 $W,z$；定理没有同时选取全部 $z$ 的 $W'$，也没有把 (BC §5) 的 $\forall\xi\,\exists\mathfrak w'$ 换成 $\exists\mathfrak w'\,\forall\xi$。

**取哪个好步骤（BK 与 BF 的配合，必须写清）**：本报告还需要 `ParentTrace.md` 定理 BF 的 $\mathcal B_D$-方框（§4）。需注意 BK 的「好步骤」与 BF 的「好步骤」各自由「无穷多个」给出，现有文件没有证明两者交集无穷。为避免使用这个未证的相交，**下文把候选直接取在一个 BF 好步骤上**：BF 是同一 BC 模板的加细（`ParentTrace.md` §3 第 40–56 行），其结论包含 $l_*W'=D$、$\rho_h(r_*W')=z$、$W'\cap\mathcal B_D=W\cap\mathcal B_D$、$(r_*W')\cap\mathcal B_D=(r_*W)\cap\mathcal B_D$；由 $\mathcal B_*\subseteq\mathcal B_D$ 立即得 (BK) 的两个 $\mathcal B_*$-方框。BF 不依赖 BK 那一份「$\operatorname{otp}L_s(y)\ge\chi$」的粗类界；它给自己的加细类 $\Lambda_s(y)$ 序型 $\ge\alpha$，而 $\alpha>h>2$，故类中至少有 $y$ 以外一个右秩。这样候选的每个性质都有出处，且不引入任何「两好集相交」的假设。

**候选对的定义（本报告的 $P,Q$）**：固定一个 BF 好步骤，令 $\Lambda_s(y)$ 为按 (BF) 的加强记录分出的 $y$ 所在右秩类（`ParentTrace.md` §3，其结论给出 $\operatorname{otp}\Lambda_s(y)\ge\alpha\ge2$）。取
$$
y:=w_n(v),\qquad
z:=\min\bigl(\Lambda_s(y)\setminus\{y\}\bigr),\qquad
W:=E_{n+1},\qquad
W':=\text{由 (BF) 对 $z$ 取得的任一 }W'\in W_{u,z},
$$
并定义
$$
\boxed{\ P:=r_*W,\qquad Q:=r_*W'.\ }
\tag{CP}
$$
$z$ 的存在性：$\operatorname{otp}\Lambda_s(y)\ge\alpha\ge2$，所以 $\Lambda_s(y)\setminus\{y\}\ne\varnothing$；取最小元不需要选择（序数集合有唯一最小元）。$W'$ 的存在性只用 (BF) 对一个 $z$ 的实例化；**不需要同时选一列 $W'$**。若只用 `UniversalTrace.md` 的 BK 粗类版本，则把 $\Lambda_s(y)$ 换成 $L_s(y)$、把 BF 换成 BK，可得到相同的 (CP1) 与 (CP2)，只是没有 (BF-r)；§4 的不可定义性必须用 BF 版本。

于是（全部为**已证**，只依赖 (BF)、(BK) 与 $W_{u,\cdot}$ 的定义）：
$$
\rho_h(P)=\rho_h(r_*W)=y,\qquad
\rho_h(Q)=\rho_h(r_*W')=z,\qquad
y\ne z,\qquad
P\ne Q,
\tag{CP1}
$$
$$
P,Q\in\mathcal W_h,\qquad
P\cap\mathcal B_*=Q\cap\mathcal B_*,
\tag{CP2}
$$
其中 $P\cap\mathcal B_*=Q\cap\mathcal B_*$ 由 BF 的 $(r_*W')\cap\mathcal B_D=(r_*W)\cap\mathcal B_D$ 与 $\mathcal B_*\subseteq\mathcal B_D$ 得到（也就是 (BK) 右投影方框，BF 给它的加强版）；$P\ne Q$ 因为若 $P=Q$ 则 $\rho_h$ 同值。

**另一种读法**：若把「候选」取为完整后继 $W,W'$（`SeparatorLimits.md` §5 允许「或相应的完整后继」），上述所有论证逐字重复：$\mathcal B_D$-相等由 BF 的 $W'\cap\mathcal B_D=W\cap\mathcal B_D$ 给出（从而 $\mathcal B_*$-相等），不同由右秩不同。本报告以右投影 $P,Q$ 为主写法。

**全部参数一览**（供复核「候选完整定义和所有参数」）：

| 参数 | 含义 / 来源 |
|---|---|
| $j,\kappa,\kappa_i,\delta$ | 环境，§1.1 |
| $h,\nu,H,I$ | `AdaptiveCover.md` §2；$h$ 封闭、极限、$j(h)=h$ |
| $\chi,\tau,U,T,\mathcal E,\psi$ | 第 12 轮原子分支固定数据，§1.1 |
| $s=(n,u)$、$n$、$u$ | 当前状态、实际步数、当前左投影秩 |
| $\alpha$ | 实际极限 $A(v)$ |
| $y$（$=w_n(v)$）、$z$（$=\min(\Lambda_s(y)\setminus\{y\})$） | 实际右秩、被选候选右秩 |
| $\Lambda_s(y)$（BF 加细类；BK 粗类为 $L_s(y)$）、$K_{s,y},K_{s,z},K_s$、$\mathcal R^*_{s,y}$ | 见 §1.2、上段 |
| $D=E_n(v)$、$W=E_{n+1}$、$W'$ | 实际父项、实际后继、BF 匹配候选（$W'\in W_{u,z}$） |
| $\pi,l,r$ | 配对与投影 |
| $\rho_h$、$\mathcal W_h$、$W_{u,y}$ | 比较秩、无穷超滤子类、联合类 |
| $\mathcal B_*$、$\mathcal B_D$ | 检验代数；父项相对代数 |
| $P=r_*W$、$Q=r_*W'$ | 被比较的两个超滤子（本报告主角） |

（$\mathcal B_*$、$\mathcal B_D$、$\Lambda_s(y)$、$L_s(y)$、$K_s$ 的构造本身见 `FixedTests.md`、`ParentTrace.md`、`MatchedSuccessors.md` 的对应段落，引用它们不增加假设。）

---

## 2　求和表示 $w$ 的定义域、$w_i$ 的来源

### 2.1 定义（No-Berkeley §3 第 79–87 行，底数取 $h$）

**（逐字按 No-Berkeley §3，第 79–87 行）** 对 $P,Q\in\mathcal W_h$ 定义
$$
P\triangleleft_h Q
\quad:\Longleftrightarrow\quad
\exists\, w\ \Bigl[w\text{ 是定义域为 }h\text{ 的函数，且}
\quad
\forall i<h\ \bigl(w_i\in\mathcal W_i\ \text{或}\ w_i=\varnothing\bigr),
\quad
\forall A\subseteq h:\ 
A\in P\Longleftrightarrow\{i<h:A\cap i\in w_i\}\in Q\ \Bigr],
\tag{SUM}
$$
其中合法性要求是
$$
\{i<h: w_i\in\mathcal W_i\}\in Q
\tag{VAL}
$$
（上游原文写「$w_i\in\mathcal W_i$ 对 $E$-几乎所有 $i$」，并把不是 $\mathcal W_i$ 成员的 $w_i$ 一律记为 $\varnothing$，$\varnothing$ 视为没有成员，故 $A\cap i\in\varnothing$ 恒假）。

**关于 (VAL) 与 (SUM) 的关系（本报告核对，避免把定义说强）**：
- 若 $w_i$ 是 $i$ 上任一（真）超滤子，则对每个 $A$ 都有 $\{i:A\cap i\in w_i\}\in Q$ 或补集 $\in Q$，故 (SUM) 的右式仍定义出一个 $Q$ 上的超滤子 $\Sigma_Q(w)$，即便 $w$ 不满足 (VAL)。此时 $\Sigma_Q(w)$ 不一定落在 $\mathcal W_h$（No-Berkeley 引理 2 给「$\Sigma_Q(w)\in\mathcal W_h$」用的假设正是 (VAL)，见其第 89–91 行）。
- 所以 (SUM) 的等式**不蕴含** (VAL)；引用「$\triangleleft_h$ 传递、良基、$\rho_h$ 为秩」时必须使用**带 (VAL) 的**上游定义，不能只取等式。
- 本报告其余部分用到等式的两处（§3.1 的分离、§5 表第 5 行）只用了 (SUM) 的等式；用到 (RANK)（§2.2）时才用带 (VAL) 定义的上游引理 2。

**$w$ 的分量、以及每个 $w_i$ 的「来源」（在假设有表示时）**：
- **定义域**：$\operatorname{dom}(w)=h$，即 $w=\langle w_i:i<h\rangle$，$w_i:=w(i)$。
- **$w_i$ 的合法来源**：$i<h$ 且 $w_i\in\mathcal W_i$，即 $w_i$ 是 $i$ 上的（真）超滤子，并满足 $\forall\eta<h$ $\eta^i/w_i$ 良序。特别地 $i=0$ 不可能合法（$\varnothing$ 上没有真超滤子），所以 $0$ 必在非法位置，$w_0=\varnothing$。于是若 $0\in Q$，则 $\{i:w_i\in\mathcal W_i\}\notin Q$（因为 $0$ 在补集里且 $0\in Q$），与 (VAL) 矛盾，故 $P\triangleleft_h Q$ 不可能。**本报告不声称 $0\notin Q$**：BK/BF 没有说 $Q$ 含全部尾段（$Q$ 是 $r_*W'$，尾段性质不沿 $r$ 保持；`AdaptiveCover.md` §4.1 的尾段论证只对 $E_n$ 本身）。这一点只是标出「某些候选对结构上就禁止求和表示」的一种可能，不是结论。
- **非法位置**：$w_i=\varnothing$，且由 §3 的递归约定 $i\in A_w$。
- **在既有项目中，谁提供了 $w_i$？** 逐条检查后答案是：**只有可恢复/退缩函数情形的 $w_i$ 是主超滤子，候选对情形没有来源**：
  - `AdaptiveCover.md` §4.1：$E_n\triangleleft E_{n+1}$，$w_i=$ 集中于 $l(i)$ 的主超滤子（$l(i)<i$ 于 $E_{n+1}$-大集）。这是实际序列的相邻项，不是两个匹配候选。
  - `Fibre.md` 定理 D 的严格比较、$\S2$：$[q]_D<[q']_D\Rightarrow W_q\triangleleft W_{q'}$，同样取集中于 $a(y)=g_q(l(y))$ 的主超滤子。也只覆盖可恢复后继，且其「同一父项下所有可恢复后继的右投影」被 $\triangleleft$ 线性化；BK 候选不是被证明可恢复的（相反 BF/BG 排除可定义的恢复函数）。
  - `Marginal.md` §4：若从某步起全部可恢复，则 $P_i\triangleleft E_m$（$w_i$ 同样是主超滤子型）；这是条件句。
  - `RightMap.md` 定理 P 之后：$y<x$ 且 $y,x$ 有共同固定关系时 $D_y\triangleleft D_x$（退缩函数给主超滤子型表示）。
  - **候选情形：无来源**。BK 的 $(BK)$ 只给出 $\mathcal B_*$ 相等与记录相等，没有给出任何 $w_i$，也没有给出产生 $w_i$ 的筛选条件。
- **不能从 $P$ 或 $Q$ 单独读出一列 $w_i$**：$P\subseteq\mathcal P(h)$、$w_i\subseteq\mathcal P(i)$，类型不同；$w_i$ 只受 (SUM) 的整条等式约束，没有「投影/纤维」那样的自然候选。**也不能假定 $w_i$ 全为主超滤子**：若所有合法 $w_i$ 都是集中于某 $f(i)<i$ 的主超滤子，则由 (SUM) 得 $P=f_*Q$（$f$ 由 $w$ 读出、模 $Q$），这是「退缩函数型」的表示；既有文件里出现过的求和表示（§2.1 上一条列出的 AdaptiveCover/Fibre/Marginal/RightMap 情形）全是这种。但一般 (SUM) 允许 $w_i\in\mathcal W_i$ 非主，所以**不能把「有求和表示」偷换为「存在退缩函数投影」**；后者在所有允许参数下已被 BF/BG 排除（`ParentTrace.md` §4–§5）。

### 2.2 既有文件中可用的必要条件（已证）

由 No-Berkeley 引理 2，$\triangleleft_h$ 在 $\mathcal W_h$ 上**传递、良基**，$\rho_h$ 是其秩函数，故
$$
P\triangleleft_h Q\ \Longrightarrow\ \rho_h(P)<\rho_h(Q).
\tag{RANK}
$$
用在 (CP) 的两个候选上：若 $P\triangleleft_h Q$ 则必须 $y<z$；若 $Q\triangleleft_h P$ 则必须 $z<y$。**反过来不成立**——$\rho$ 不同本身不提供 $\triangleleft$ 的比较。这正是 A 路线缺的第一步。

---

## 3　$A_w$ 的递归定义与分离定理（已证，条件于存在 $w$）

### 3.1 引理 A1（对角递归）

设 $P,Q\in\mathcal W_h$，$w$ 满足 (SUM)（非法位置填 $\varnothing$）。则存在唯一 $A_w\subseteq h$ 使
$$
i\in A_w\quad\Longleftrightarrow\quad A_w\cap i\notin w_i
\qquad(i<h).
\tag{REC}
$$
并且
$$
A_w\in P\quad\Longleftrightarrow\quad h\setminus A_w\in Q\quad\Longleftrightarrow\quad A_w\notin Q,
\tag{SEP1}
$$
故 $A_w$ 区分 $P,Q$：$A_w\in P$ 时 $A_w\notin Q$；$A_w\notin P$ 时由 P 为超滤子得 $h\setminus A_w\in P$，再由 (SEP1) 得 $A_w\in Q$。两者恰取其一。

**证明（纯 ZF）**：由 ZF 的超限递归定理，在良序集 $h$ 上定义唯一的 $A_w\subseteq h$：在阶段 $i<h$，令
$$
i\in A_w\quad\Longleftrightarrow\quad A_w\cap i\notin w_i,
$$
右侧只涉及已经确定的 $<i$ 部分 $A_w\cap i$（$w_i$ 是给定的集合）。这一式子对每个 $i<h$ 给出且只给出一个真值，故 $A_w$ 存在且唯一（分离+替代；$h$ 为极限序数，$\omega\subseteq h$ 使递归可行）。特别地 $w_i=\varnothing$ 时 $A_w\cap i\notin\varnothing$ 真，故 $i\in A_w$。
由 (REC) 的等价式取反，对每个 $i<h$ 有 $A_w\cap i\in w_i\iff i\notin A_w$（在 $w_i=\varnothing$ 的非法位置：$i\notin A_w$ 为假，$A_w\cap i\in\varnothing$ 也为假，两边同为假，仍然一致）。令 $S:=\{i<h:A_w\cap i\in w_i\}$，上式逐点给出 $S=h\setminus A_w$。因此
$$
A_w\in P
\iff S\in Q
\iff h\setminus A_w\in Q
\iff A_w\notin Q,
$$
第二步用 (SUM) 取 $A=A_w$，末步是 Q 为超滤子。$\square$

这个证明**没有**用选择：唯一用到的是 $ZF$ 的超限递归（在良序 $h$ 上）与分离。也没有用任何见证。

### 3.2 附加的形状事实（引用 `ds_B`，用于说明「低秩」不自动来）

由 `work/ds_B_rank_descent.md` 引理 3.1(2)、3.2：对一切 $\xi<h$，
$$
A_w\cap\xi\in\mathrm{OD}(w\restriction\xi),\qquad
\operatorname{rank}(w\restriction\xi)\ge\xi\ \ (\text{无限极限 }\xi\text{ 时 }=\xi),\qquad
\operatorname{rank}(w)=h,\ w\notin V_h .
$$
所以 $A_w$ 的「自然参数」正是秩 $\xi$ 的 $w\restriction\xi$，不能自动给出 $m_{A_w}(\xi)<\xi$。并且 `ds_B` 注 3.4 已指出反向（$A_w\cap\xi$ 低复杂度 $\Rightarrow w\restriction\xi$ 低复杂度）不成立、也不应采取。本报告不重复其证明，只引用。

**还需要的（未证）**是存在一个由允许参数可定义的 $w$——但见 §4，这对 BK 候选对与 BF 直接冲突。

---

## 4　条件闭合、不可定义性障碍与 BP 障碍

### 4.1 已证：候选对的 $\mathcal B_*$ / $\mathcal B_D$ 一致和反对角分离

由 (CP2)：$P\cap\mathcal B_*=Q\cap\mathcal B_*$。由 `ParentTrace.md` 定理 BF 在同一好步骤还得到
$$
P\cap\mathcal B_D=Q\cap\mathcal B_D
\tag{BF-r}
$$
（对右投影；若取完整后继则 BF 的第一方框给 $W\cap\mathcal B_D=W'\cap\mathcal B_D$）。

**命题 A2（不可定义性，已证）**：设 $P,Q$ 如 (CP)。若 $w$ 满足 (SUM) 且 $w$ 可由 $D$、有限个序数、有限个 $V_h$ 参数定义（即 $w\in\mathrm{OD}(D,\vec\alpha,\vec t)$，$t_i\in V_h$），则矛盾。更具体地：由 §3.1 给出 $A_w$ 分离 $P,Q$，而 $w$ 的上述可定义性使 $A_w$ 也可由同一组参数定义，故 $A_w\in\mathcal B_D$，与 (BF-r) 及 $A_w$ 的分离性矛盾。由此得到：

- 任何见证 $P\triangleleft_h Q$ 或 $Q\triangleleft_h P$ 的 $w$ 都**不能**由 $D$、有限序数、有限 $V_h$ 参数定义；
- 等价地：**若这样的 $w$ 存在，则 $A_w\notin\mathcal B_D$，从而（因 $\mathcal B_*\subseteq\mathcal B_D$）$A_w\notin\mathcal B_*$**；
- **若这样的 $w$ 存在且 $w\in\mathrm{HOD}$**，则 $w\in\mathrm{OD}$，$A_w$ 由 $w,h$（以及递归的定义公式，均为序数参数）定义，故 $A_w\in\mathrm{OD}\subseteq\mathrm{OD}(V_h)$，连同 $A_w\subseteq h$ 得 $A_w\in\mathcal B_*$，矛盾；所以这样的 $w$ 不能属于 HOD。
- 上述两条都只对「$w$ 存在」的条件句成立；本报告没有、也不能由此推出「$w$ 不存在」（见 §7.4）。

**这就是为什么 A 路线的「可定义表示」不会发生**：不是我们没找到，而是任何这样的表示都会立即与 BF 冲突（若你真证了它，就完成了 $\mathsf{ZF}(j)$ 的反证）。

### 4.2 条件闭合命题（已证，条件性）

**命题 A4**（把 `work/12_BK_BC_BP_audit.md` §2 的接口写成在这条路线上的形式）：
在 BK 的原子情形假设下，设 $P,Q$ 为 (CP) 的候选对。若存在 $w$ 满足 (SUM)（$P\triangleleft_h Q$ 或反向）并且
$$
A_w\in\mathcal B_*,
\tag{L2}
$$
则矛盾。证明：§3.1 给 $A_w\in P\iff h\setminus A_w\in Q$，特别地在 $A_w$ 上 $P$ 与 $Q$ 给相反答案；而 $A_w\in\mathcal B_*\subseteq\mathcal B_D$ 与 (BF-r) 冲突。$\square$

**较弱但同样够用的条件**（用来核查「有表示 + 低复杂度」的更强形态）：只需
$$
A_w\in\mathcal B_D\quad(\text{即 }A_w\text{ 由 }D\text{、有限序数、}V_h\text{ 参数定义}),
\tag{L2$_{\rm w}$}
$$
因为 $\mathcal B_*\subseteq\mathcal B_D$，所以 (L2) ⇒ (L2$_{\rm w}$) ⇒ 矛盾。(L2) 与 (L2$_{\rm w}$) *不*等价，$\mathcal B_D$ 严格更大（其定义多允许 $D$ 作参数）。另由 `ds_B` 定理 5.1，$A_w\in\mathcal B_*$ 等价于 $\{\xi<h:m_{A_w}(\xi)<\xi\}\in N$（任一弱正规 $N$）；但那是对 $A_w\in\mathcal B_*$，不适用于较弱的 (L2$_{\rm w}$)。

注意 (L2) 与 §4.1 的 (BF-r) 是**同一对命题的正反**：如果真能由「有表示」推出 $A_w\in\mathcal B_*$，就已经推翻了 BK/BF 的设定（即得到不一致）。所以「从表示再推低秩」不是在推进一个可行的中间目标，而是等价于收尾。

### 4.3 BK 分离集合的严格退缩必为假（已证，引用 BP）

**命题 A5**：设 $A\subseteq h$ 是 (CP) 候选对的一个分离集合（$A\in P\triangle Q$），$N$ 为任一弱正规超滤子。则
$$
A\notin\mathcal B_*,\qquad
\{\xi<h:m_A(\xi)=\xi\}\in N,\qquad
\{\xi<h:m_A(\xi)<\xi\}\notin N,\qquad
\sup_{\xi<h}m_A(\xi)=h .
$$
证明：$A\notin\mathcal B_*$ 否则 $P,Q$ 在 $\mathcal B_*$ 上同值（(CP2)）与 $A$ 分离矛盾；再用 `ds_B_rank_descent.md` 定理 5.1（= [BP] + [BO] 的等价形式）：对任意弱正规 $N$，$A\in\mathcal B_*\iff\{\xi:m_A(\xi)<\xi\}\in N\iff\{\xi:m_A(\xi)=\xi\}\notin N$；最后由 [BO] 得 $\sup m_A=h$。$\square$

**推论 A6**：任务书里以「在某弱正规 $N$ 的 大集上 $m_A(\xi)<\xi$」为目标的提法，对 BK 候选的分离集合（包括任何可能的 $A_w$）**是假命题**；因此 A 路线不能把这一断言当作「尚待证明」的中间结论。要走它，只能直接证明 (L2) 里的 $\mathcal B_*$-归属，而那已经与 (BF-r) 冲突——等于完成反证。这一点与 `work/15_deepseek_merge.md` §1（`ds_B` 已合并结论）一致。

---

## 5　逐行前提表

### 5.1 条件分离（§3，已证）的逐行前提

| # | 断言 | 依据 | 用选择？ | 用未证共同见证？ |
|---|---|---|---|---|
| 1 | $P,Q\in\mathcal W_h$ | (CP) 定义；投影保 $\mathcal W_h$ | 否 | 否 |
| 2 | 给定 $w$ 满足 (SUM)、非法位置填 $\varnothing$ | 求和表示的定义（假设存在，§2） | 否 | 否 |
| 3 | 存在唯一 $A_w\subseteq h$，(REC) | ZF 超限递归（在 $h$ 上） | 否 | 否 |
| 4 | $\{i:A_w\cap i\in w_i\}=h\setminus A_w$ | (REC) 的逐点否定；含非法位置 | 否 | 否 |
| 5 | $A_w\in P\iff\{i:A_w\cap i\in w_i\}\in Q$ | (SUM) 取 $A=A_w$ | 否 | 否 |
| 6 | $\iff h\setminus A_w\in Q\iff A_w\notin Q$ | Q 为超滤子 | 否 | 否 |
| 7 | $A_w$ 区分 $P,Q$（即 (SEP1)） | 5,6 | 否 | 否 |
| 8 | $A_w\cap\xi\in\mathrm{OD}(w\restriction\xi)$、$\operatorname{rank}(w\restriction\xi)\ge\xi$ | `ds_B` 引理 3.1(2)、3.2（纯 ZF） | 否 | 否 |

### 5.2 候选选取（§1.3，已证）的前提

| # | 断言 | 依据 | 用选择？ | 用未证共同见证？ |
|---|---|---|---|---|
| 9 | 存在 BF 好步骤、$\operatorname{otp}\Lambda_s(y)\ge\alpha$ | BF（`ParentTrace.md` 定理 BF）；其证明只用到逐截段 $\exists$（`MatchedSuccessors.md` §5 已写明不能交换） | 否 | **否**（BF 本身不用 $\exists\mathfrak w\forall\xi$） |
| 10 | $z\ne y$ 存在，取 $z=\min(\Lambda_s(y)\setminus\{y\})$ | BF 的类序型 $\ge\alpha$，$\alpha>h>2$；序数集有最小元 | 否 | 否 |
| 11 | 对所选 $z$，存在 $W'\in W_{u,z}$ 满足 (BF) 的 $l_*W'=D$、$\rho_h(r_*W')=z$、两个 $\mathcal B_D$-方框 | BF 的「对每个这样的 $z$ 存在 $W'$」；只实例化一个 $z$ | 否（单个存在实例化） | 否 |
| 12 | $\rho_h(P)=y,\rho_h(Q)=z,\ y\ne z,\ P\ne Q$ | (CP1)；$W_{u,\cdot}$ 定义 | 否 | 否 |
| 13 | $P\cap\mathcal B_*=Q\cap\mathcal B_*$ | (BK) 的右投影方框 | 否 | 否 |
| 14 | $P\cap\mathcal B_D=Q\cap\mathcal B_D$ | BF（`ParentTrace.md` 定理 BF，右投影方框） | 否 | 否（BF 的全部证明也只用逐截段，见 `ds_D` §2.1） |

### 5.3 未证 / 冲突的行（A 路线的真实缺口）

| # | 断言 | 依据 | 用选择？ | 用未证共同见证？ |
|---|---|---|---|---|
| 15 | 存在（或可选）$w$ 使 $P\triangleleft_h Q$ 或 $Q\triangleleft_h P$ | **无**（A3）。No-Berkeley 引理 2 只给良基、传递；BK/BF/BG 无 $\triangleleft$ 结论 | — | 若试图由「两张图 + 逐截段见证」构造 $w$：**是**（需 $\exists\mathfrak w\forall\xi$，见 §6.1 F3） |
| 16 | 由 (CP)+(BK) 可得 $y<z$ 或 $z<y$ 以决定方向 | 只能由 (RANK) 得「若有比较则方向由 $y,z$ 定」；方向本身无来源 | — | — |
| 17 | $A_w\in\mathcal B_*$ | **与 (CP2)/(BF-r) 冲突**（命题 A2） | — | — |
| 18 | $\{m_{A_w}(\xi)<\xi\}\in N$ | **被 BP 否定**（命题 A5）：对 BK 分离集合为假 | — | — |
| 19 | 「$\xi$ 以下的递归只用 $w\restriction\xi$，因此在 $m_{A_w}=\xi$ 的集合上 $w\restriction\xi$ 不能由低秩参数定义」 | **反向不成立**；只能由「$w\restriction\xi$ 可低秩定义」推出「$A_w\cap\xi$ 可低秩定义」（`ds_B` 引理 3.3），不能由后者反推前者（`ds_B` 注 3.4）。作为「$w$ 低秩不可得」的论据，这只是循环 | — | — |

**结论性读法**：5.1 与 5.2 的行（1–14）完全合格且不用未证共同见证；5.3 的行（15–19）是 A 路线的实质缺口，其中 17、18 已被证为不可能（在 BK 假设下），所以真正剩下的只有行 15 的 **A3**。

---

## 6　缺口、精确失败点、所需新引理

### 6.1 精确失败点

1. **F1（主缺口）**：从 BF/BK 的「对每个 $z\in\Lambda_s(y)$（BK 的粗类为 $L_s(y)$）存在 $W'$，$W'\cap\mathcal B_D=W\cap\mathcal B_D$（从而 $\mathcal B_*$-方框），$(r_*W')\cap\mathcal B_D=(r_*W)\cap\mathcal B_D$，右秩 $z\ne y$」到「$P\triangleleft_h Q$ 或 $Q\triangleleft_h P$」**没有任何中间定理**。No-Berkeley 引理 2 只给
   $$W_h\models\text{$\triangleleft_h$ 良基、传递},\qquad \rho_h\text{ 为秩}$$
   而没有 totality；BK/BF/BG 讨论的是 $\mathcal B_*$ / $\mathcal B_D$ 上的一致性以及「不可恢复」，全篇没有 $\triangleleft$ 的构造。`ParentTrace.md` §5 末尾明说：结论「没有排除任意函数投影或任意超滤子求和比较，尤其没有把秩的严格次序当作投影函数的存在定理」。
2. **F2（第二段的伪目标）**：即便 F1 被某天证明，所得 $A_w$ 是 BK 分离集合，命题 A5 给 $\{m_{A_w}(\xi)=\xi\}\in N$（每个弱正规 $N$），所以「在 $N$-大集上严格退缩」不成立；该目标不是独立中间命题，而是与 $A_w\in\mathcal B_*$ 等价、并且（在 BK 下）为假。见 §4.3。
3. **F3（由见证图造 $w$ 的路径被共同见证挡住）**：若尝试用 (BK §5) 的
   $$\forall\beta\in K_{s,z}\ \forall\xi<h\ \exists\mathfrak w'\ \{v\in\mathcal E,\ A=\beta,\ E'_{n+1}=W',d'\restriction V_\xi=d\restriction V_\xi,e'\restriction V_\xi=e\restriction V_\xi\}$$
   去得到整个 $h$ 长的 $w$，需要先在 $\forall\xi$ 之前取出一个见证（同一个 $\mathfrak w'$ 服务所有 $\xi$）。这是未证的共同见证（`ds_D` §6.3 的 (CW$_\alpha$)），且 `MatchedSuccessors.md` §5 已明说不能交换。**不得**把「每段存在见证」升级为「一对全程见证」。
4. **F4（定义性障碍）**：由允许参数定义的 $w$ 会给出 $A_w\in\mathcal B_D$ 与 (BF-r) 冲突（命题 A2）。因此任何「用现有图递归定义一个 $w$」的方案都先验被排除——这同时解释了为什么 A 路线不能给出「低秩表示」：它连「可定义的表示」都不可能。

### 6.2 所需新引理（精确写法）

**（L1）（求和存在；未证）**
$$
\begin{aligned}
&\text{在 BK 的原子情形与任一 BF 好步骤中，取 (CP) 的 }P,Q，\\
&\exists\,w\ \Bigl[w\text{ 满足 }(SUM)\ \text{且}\ \bigl(P\triangleleft_h Q\text{ 或 }Q\triangleleft_h P\bigr)\text{ 由 }w\text{ 见证}\Bigr].
\end{aligned}
$$
（等价地：$\bigl(P\triangleleft_h Q\ \vee\ Q\triangleleft_h P\bigr)$。）这是 A 路线的最小新引理；本报告既未证也未否。

**（L2）（可定义表示 / $\mathcal B_*$-可定义；未证且一旦成立即矛盾）**
$$
\exists\,w\ \bigl[w\text{ 见证 }(L1)\ \text{且}\ A_w\in\mathcal B_*\bigr]
\quad\Longleftrightarrow\quad
\exists\,w\ \bigl[w\text{ 由 }D,\text{有限序数},\text{有限 }V_h\text{ 参数定义}\bigr].
$$
由命题 A4，(L2) ⇒ 矛盾，所以它是「收尾命题」而不是中间引理。
**（L2$'$）（等价形式）**：$\exists N$ 弱正规及 $w$ 见证 (L1)，使 $\{\xi<h:m_{A_w}(\xi)<\xi\}\in N$（由 `ds_B` 定理 5.1，等价于 $A_w\in\mathcal B_*$）。同样一成立即矛盾。

**（L3）（被反证排除的方向，可作对照）**：若对某一对 BK 候选证明「对每个弱正规 $N$，$m_{A_w}$ 严格退缩」**是假的**（命题 A5 已证假），所以 A 路线只能以 (L1)/(L2) 的形式走，不能以「先分离再证下降」的形式走。

### 6.3 为什么这些新引理不能从现有计数/小性估计得到

现有小性界（`FixedRanks.md` §6 $\Theta(X_\alpha)<\delta$；`AtomOracle.md` AT 的迭代幂集；`FixedTests.md` 的计数事实）全部是「固定秩超滤子族及其有限/可数幂集」的 $\Theta$ 界，用来给表分类、给秩分类；它们对「同一父项下，$\triangleleft$ 是否把两个给定候选连起来」没有入口。$\triangleleft$ 是超滤子间的运算关系，它的见证 $w$ 是一个 $h$-长序列，$\operatorname{rank}(w)=h$，不在任何 $V_h$ 参数域里（`ds_B` 引理 3.2）。把 $w$ 压到可定义参数中正是 (L2)，而 (L2) 被 BF 拒绝。

---

## 7　反例优先：最小反例 / 失败模型

### 7.1 抽象最小反例（对「不同秩 + 同子代数 ⇒ 可比较」这个推理形式）

取 $X=\{a,b,c\}$，关系 $R=\{(a,b)\}$（只有 $a$ 到 $b$ 一条），令 $\rho(x)$ 为 $R$ 的秩函数（$\rho(x)=\sup\{\rho(y)+1:(y,x)\in R\}$）：$\rho(a)=0,\rho(b)=1,\rho(c)=0$。则 $\rho(b)=1\ne0=\rho(c)$，但 $b,c$ 在 $R$ 下不可比。若再取「观测代数」$\mathcal B=\{\varnothing,X\}$（任意两个 $\mathcal B$-超滤子在其上处处同值），则 $(X,R,\rho,\mathcal B)$ 满足：
- $R$ 良基、传递（只有一条边）；
- 有秩函数；
- 两个对象的秩不同；
- 在 $\mathcal B$ 上一致（所有元素都一致）；
但没有 $\rho$-不同推出的可比性。

**地位**：这是对「良基 + 秩函数 + 子代数一致 $\Rightarrow$ 可比较」这一**纯推理形式**的最小反例，不是 $\mathsf{ZF}(j)$ 的模型，不是「BK 候选存在不可比对」的证明。它说明：如果 (L1) 要成立，必须用上超滤子的具体结构、或 $\mathcal B_*$ 的具体内容；现有的 BK/BF 数据（抽象化后即上述四条）不够。

### 7.2 超滤子层面：不可比确实会发生（ZFC 事实，但**不**是本 $\triangleleft_h$ 的结论）

AMS Notices 2015 年 6 月号的一篇超滤子综述指出：Rudin–Keisler 与 Rudin–Frolík 序都不是全序——在 ZFC 中存在非主 $\mathcal U,\mathcal V\in\mathbb N^*$ 使 $\mathcal U\not\le_{RK}\mathcal V$ 且 $\mathcal V\not\le_{RK}\mathcal U$（从而也不在 RF 序中可比）；并引用 Shelah–Shelah 得到任意无限 $\kappa$ 上 $2^\kappa$ 个两两不可比的超滤子（[来源](https://community.ams.org/journals/notices/201506/201506-full-issue.pdf?adat=June/July%202015&trk=&cat=none&type=.pdf#5)）。

**与我们的关系（必须打折扣，不能当定理用）**：
- 该文的 RF 序是通常的 Fubini 和（块可以是无限集），本项目的 $\triangleleft_h$ 是「初始段块」版本：$w_i$ 是 $i$ 上的超滤子；当 $h=\omega$ 时 $i$ 有限，$w_i$ 必为主超滤子，于是 $P\triangleleft_\omega Q\Rightarrow P=f_*Q$ 对某个退缩 $f$，故 $\triangleleft_\omega$ 包含于 RK 序。因此 ZFC 的 RK-不可比对在 $h=\omega$ 时给出 $\triangleleft_\omega$-不可比对。
- **但这不构成 BK 语境的反例**：$h=\omega$ 不满足本项目 $h>\delta$ 及 $h$ 封闭等要求；$h=\omega$ 时 $A=\omega$ 上 $B_*$ 的情形也不适用；而且这些对**没有**验证「右秩不同」与「在 $\mathcal B_*$ 上一致」。尤其，若像 ZFC 那样 $V=\mathrm{HOD}$，则 $\mathcal B_*=\mathcal P(h)$，任意两个不同的 BK 候选都不能在 $\mathcal B_*$ 上一致——所以「BK 候选对」本质上是非 OD 现象，ZFC 模型里根本不存在这种反例。
- 结论：7.2 只支持「不可比不是不可想象」；它**不是**「BK 候选不可比」的模型。本报告没有构造后者，也不声称它存在。

### 7.3 对「严格退缩目标」的最小反例（已证为假）

取 (CP) 候选对；任取分离集合 $A\in P\triangle Q$（存在性：$P\ne Q$，作为集合两个不同子集，必有 $A\subseteq h$ 属于对称差；这是分离+单个存在，不用选择）。由 `ds_B` 定理 5.1（BP+BO）与 (CP2)，对每个弱正规 $N$：
$$
\{\xi<h:m_A(\xi)=\xi\}\in N,\qquad \{\xi<h:m_A(\xi)<\xi\}\notin N .
$$
所以「存在弱正规 $N$ 使 $m_A(\xi)<\xi$ 在 $N$-大集成立」在 BK 候选的**任意**分离集合上为假（不仅仅是 $A_w$）。这是把 A 路线第二段当作独立目标时的最小反例。

### 7.4 若要真反例（$\mathsf{ZF}(j)$ 内）

本报告未构造。和 `work/12` §3 一样：要在 $\mathsf{ZF}(j)$ 内给出「两个 BK 候选不可比」的真反例，需要同时做到（i）在某一 BF 好步骤取到两个不同右秩的候选；（ii）证明不存在 $\triangleleft_h$ 表示；（iii）与所有已证的 BF/BG/BP 兼容。这不是本报告能完成的；且即使构造出来，也只是说明 A 路线不可能，不会给出不一致性证明。

---

## 8　依赖清单

| 文件·定理 | 用途 | 是否用选择 |
|---|---|---|
| `02_覆盖与正规理想分支/UniversalTrace.md` §2、定理 BK（第 65–80 行） | 候选 $W'$ 的存在、$\mathcal B_*$ 相等、长类 $\operatorname{otp}L_s(y)\ge\chi$ | 其证明用既有 HOD 完备性/计数；不用对 $V$ 的 AC |
| `02_覆盖与正规理想分支/MatchedSuccessors.md` §1–§3、定理 BC、§5 | $T_{s,y,\alpha}$、$P_{s,y}$、$T^*$、$K_{s,y}$、$L_s(y)$、$K_s$；逐截段量词（不能交换） | 否（HOD 内部良序为 HOD 的 ZFC） |
| `02_覆盖与正规理想分支/BoundedProfiles.md` §2–§4 | $P^*$、$K_{s,y}$、$L_s(y)$ 的来源；定理 AZ | 否 |
| `02_覆盖与正规理想分支/ParentTrace.md` 引理 BD、§2 $\mathcal B_D$、定理 BF、定理 BG | $\mathcal B_D$ 一致（BF-r）、无定义函数投影 | 否 |
| `02_覆盖与正规理想分支/FixedTests.md` 引理 BH、§2 $\mathcal B_*$、§3 BI、§4 闭包 | $\mathcal B_*$ 定义、代数闭包、$\mathcal B_*\subseteq\mathcal B_D$ | 否 |
| `02_覆盖与正规理想分支/SeparatorLimits.md` §3 BN、§4 BO、§5 BP、§6 | $\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h)$、$m_A$ 性质、BP（弱正规 $N$）、§6 的求和表示讨论 | 否（§5 的 $N$ 存在性依赖 $h^h/D$ 良序；见 `work/13`） |
| `02_覆盖与正规理想分支/AtomOracle.md` 引理 AR、AT | BK 证明链的输入 | 否 |
| `01_主线/AdaptiveCover.md` §2、§4.1 | $h$ 的性质；$E_n\triangleleft E_{n+1}$ 的已证求和表示（主超滤子型） | 否 |
| `01_主线/Fibre.md` 定理 D 与证明（严格比较段） | 可恢复后继的线性比较（主超滤子型 $\triangleleft$）；说明「只对可恢复情形有表示」 | 否 |
| `03_辅助/Marginal.md` §4 | 可恢复情形 $P_i\triangleleft E_m$ 的条件结论 | 否 |
| `01_主线/RightMap.md` 定理 P 后文 | 共同固定关系下的 $D_y\triangleleft D_x$（主超滤子型） | 否 |
| `large-cardinal-research/berkeley/No-Berkeley.md` §3、引理 2（第 79–115 行） | $\triangleleft_h$ 定义、良基+传递、$\rho_h$ 为秩（无 totality） | 否（其证明为 ZF 内的秩递归） |
| `work/08_briefing_for_gpt.md` §3.2 | 第 14 轮定理 T（$Q_i$ 最终固定）；本报告不直接使用其细节，只用 $h$ 的既有性质 | 否 |
| `work/ds_B_rank_descent.md` 引理 3.1–3.3、注 3.4、定理 5.1 | $A_w$ 的递归/参数秩、[BP] 等价形式 | 否 |
| `work/ds_D_common_witness.md` §6.3 (CW$_\alpha$) | 说明「由见证造 $w$」所需共同见证未证 | — |
| `work/12_BK_BC_BP_audit.md` §2–§4、`work/15_deepseek_merge.md` §1 | 条件闭合接口与已在排版上确认的缺口 | 否 |
| `work/13_weak_normal_BP_audit.md` | BP 中弱正规 $N$ 存在性需 $h^h/D$ 良序（$D\in\mathcal W_h$）——本报告的 BP 使用以此为条件 | — |

**本报告新增的证明**（都只用 ZF 递归与上面引用的定理）：
- §3.1 的引理 A1（唯一 $A_w$ 的存在与分离）；
- §4.1 命题 A2（不可定义性 / $A_w\notin\mathcal B_D$）；
- §4.2 命题 A4（条件闭合）；
- §5 的逐行表。

**本报告的结论中不含**任何对 $\mathsf{ZF}(j)$ 不一致性的证明；也不把「将来能证明 (L1) 或 (L2)」当作已成立。

---

## 9　下一步（≤3 条，可执行）

1. **登记 A3 为最小待证命题（不要改名成「不同右秩自动有表示」）**：把 (L1) 的精确量词写进下一轮正文的「剩余问题」，并同时写明 (L2) ⇒ 矛盾的闭合式（命题 A4）与命题 A5（严格退缩对 BK 分离集合为假）。这样下一轮若有人声称得到表示，流程会立即检查它是否给出 $A_w\in\mathcal B_*$（若是，则完成反证；若否，则它只是又造了一个 $\mathcal B_*$ 外分离集合）。本报告不修改项目文件，仅作建议。
2. **做一次「可比较性」的否证实验（不预设答案）**：固定 (CP) 的候选对，尝试证明 $\neg(L1)$，或尝试从 $\triangleleft$ 的传递性/良基性在长类 $\Lambda_s(y)$ 中做反链计数（例如：若 $\Lambda_s(y)$ 中有 $2$ 个不同右秩被 $\triangleleft$ 比较，会不会与 BF/BG 的「无定义函数投影」冲突）。若两条都不通，就把 (L1) 的**不可判定性**写成缺口——这比继续堆叠条件推导更有价值。
3. **把「由两张见证图构造 $w$」的尝试形式化到 (CW$_\alpha$)**：任何试图用 (BK §5) 的 $\forall\xi\,\exists\mathfrak w'$ 造出单个 $w$ 的证明，必须在正文中显式引用 `ds_D` 的 (CW$_\alpha$)（或给出它的证明——目前是阻塞项）。同时建议把 `SeparatorLimits.md` §6 中「因为递归只用 $w\restriction\xi$，所以在等号集上 $w\restriction\xi$ 不能低秩定义」一句改成两条分开的、只保留正确方向的引理（`ds_B` 引理 3.3）：$w\restriction\xi$ 低秩可定义 ⇒ $A_w\cap\xi$ 低秩可定义；及 $A_w\cap\xi$ 低秩可定义 ⇏ $w\restriction\xi$ 低秩可定义。

---

## 附：本报告的检查清单（按任务书）

- **候选的完整定义和所有参数**：§1.1–§1.3（含表）。
- **求和表示 $w$ 的定义域、每个 $w_i$ 的来源**：§2.1（$h$；合法 $w_i\in\mathcal W_i$、非法填 $\varnothing$；既有文件里只有主超滤子型来源、候选情形无来源；不能把一般 (SUM) 的 $w_i$ 偷换为主超滤子）。
- **$A_w$ 的递归定义及分离证明**：§3.1（引理 A1，含证明）。
- **逐行前提、是否使用尚未证明的共同见证**：§5（表 5.1–5.3，第 15 行标出）。
- **未走通时的精确失败点、所需新引理、最小反例**：§6、§7。
- **不把「有求和表示」「逐截段可匹配」「每段存在见证」升级为「已有一对全程共同见证」**：§5.3 第 15 行、§6.1 F3、`ds_D` 的 (CW$_\alpha$) 未证。
