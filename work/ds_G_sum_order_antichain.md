# G　支线 L1 清算：$\triangleleft_h$ 在 BK/BF 候选类上的反链与可比性

日期：2026-12-27　作者：ds-g-antichain（子任务 G）
唯一写文件：`work/ds_G_sum_order_antichain.md`（未修改任何其它文件）

> **边界声明**：本报告**没有**证明 $\mathsf{ZF}(j)$ 不一致，也**没有**证明它一致。
> 文中「已证」均相对于本报告列出的既有定理/定义；标「未决」的命题不得当作已证使用。
> 本报告严格区分三类对象：**(i) 纯 ZF 的抽象序结构结论**；**(ii) ZFC 中的反例/类比（仅给直觉）**；
> **(iii) $\mathsf{ZF}(j)$ 内的结论（本报告几乎全部是未决）**。第 (ii) 类**不是** $\mathsf{ZF}(j)$ 的反例，不能当结论用。
>
> **skill 检查**：本会话可用 skill 目录中无与集合论/超滤子/本项目相关的 skill，未加载 skill。

---

## 1　结论（已证 / 条件成立 / 已否 / 未决）

### 1.1 分条状态

| 编号 | 内容 | 状态 |
|---|---|---|
| **G1** | No-Berkeley §3 引理 2 对 $\triangleleft_h$ 只给出**传递性**与**良基性**（因而 $\rho_h$ 是秩函数、且 $\triangleleft_h$ 严格 ⇒ $\rho_h$ 严格增），**没有**给出线性性/全序性。 | **已证**（照抄上游引理 2 的内容；上游证明为 ZF 内秩递归，不用选择） |
| **G2** | 抽象序结构反例：存在良基严格偏序 $(X,\lhd,\rho)$、一个"检验代数" $\mathcal A$ 与"父项"数据，使 $\rho(x)\ne\rho(y)$、$x,y$ 不可比、且 $x,y$ 在 $\mathcal A$ 上一致。故从「良基＋秩函数＋子代数一致」这些**抽象数据**推不出「不同秩 ⇒ 可比」。 | **已证**（纯 ZF 的有限结构；见 §4.1） |
| **G3** | ZFC 类比（**非 $\mathsf{ZF}(j)$ 结论**）：ZFC 中 No-Berkeley 的 $\triangleleft$（初段和型）与 Goldberg 的 Ketonen 序是同一构造；Goldberg：Ketonen 序良基，且**线性性 $\Longleftrightarrow$ Ultrapower Axiom（UA）**；UA 独立于 ZFC。并且在适当的 ZFC 模型（G4）中线性性确实失败。 | **已证（外部 ZFC 事实）**；**不可搬到 $\mathsf{ZF}(j)$**。见 §5 与 §4.3 |
| **G4** | ZFC 条件句（**非 $\mathsf{ZF}(j)$ 结论**）：**若**某 ZFC 模型有最小可测基数 κ 且 κ 上有两个正规测度 $U_1\ne U_2$（该模型存在性按 Friedman–Magidor 一类强迫的文献转述，§4.3 (a) 来源注），则 $U_1,U_2$ 在 Ketonen 序不可比（正规测度上 Ketonen = Mitchell），故线性性失败；且二者 Ketonen 秩都等于 κ（**同秩**）。 | **已证（条件于该 ZFC 模型）**；见 §4.3、§7。**不是 $\mathsf{ZF}(j)$ 反例** |
| **G4′** | 「不同秩 + 不可比」在 ZFC 的真实超滤子层：本报告**未证**。诱人的构造（$V=e_*(U\otimes U)$ 非正规，取 $\bar U,\bar V$）反而不是反例：§7 (Z7) 证出 $\bar U\triangleleft_h\bar V$。故此加强版在 ZFC 层**未决**；抽象层 (G2) 已否。 | **未决（ZFC 层）**；**抽象层已否** |
| **G5** | 对 BK/BF 候选的附加约束（同父 $l_*W'=D$、$\mathcal B_D$ 与 $\mathcal B_*$ 上一致、无允许参数函数投影）：**它们既不推出可比，也不排除不可比**。若 $P\triangleleft_h Q$ 成立，A1 给出分离集 $A_w$，A2 给出 $A_w\notin\mathcal B_D$，所以与 $\mathcal B_D$ 一致**不矛盾**；BG 的「无允许参数函数投影」也不排除和表示（和被看去是一个不可定义的 $w$，不是函数投影）。反向同理：现有文件没有一条定理从这些约束推出可比性。 | **已证（相对现有文件，为"约束中立"的检查结论）**；见 §3 |
| **G6** | 在 $\mathsf{ZF}(j)$ + BK/BF 假设下，对 (CP) 的候选对 $P,Q$（$\rho_h(P)=y\ne z=\rho_h(Q)$），是否必有 $P\triangleleft_h Q$ 或 $Q\triangleleft_h P$：**既未证也未否**。 | **未决** |
| **G7** | （裁决）**L1 是新的实质缺口**，不是「可证」，也不是「已否（可关闭求和路线）」。它是「在 BF 长类上的局部线性性/可比性原理」，在 ZFC 类比中对应 UA 级别的原理，不是现有引理的推论；但 $\mathsf{ZF}(j)$ 内没有反例，不能宣布路线已死。 | **裁决**（见 §1.3、§4.6） |

### 1.2 一句话

**「不同比较秩 ⇒ 可比」在抽象序结构层为假（G2）；在 ZFC 的真实超滤子结构层，$\triangleleft$ 的*线性性本身*也失效（G3/G4，只能在 ZFC 中用）；但「不同秩 + 不可比」在 ZFC 真实超滤子层本报告没有构造（G4′，未决）。在 $\mathsf{ZF}(j)$ 的 BK/BF 候选类上，既没有证明也没有反例（G6），因此 L1 应当被登记为一条新的、与 (CW_α) 同级的独立缺口，而不是把它当作「尚待补的技术步骤」或「已经否掉」。

### 1.3 对任务书三选项的明确回答

- **不是「可证」**：No-Berkeley 引理 2 的证明只到「传递＋良基＋秩」，证明中对每个 $E$ 定义 $r_E(D)$ 取最小只是良基性的辅助，并没有比较任意两项；从「秩不同」到「可比」缺少任何一步（G1）。抽象反例说明这一步不能从序＋代数的抽象数据推出（G2）。ZFC 类比说明这一层次实质上是 UA 级别的线性性（G3）。
- **不是「可否（整条求和路线应关闭）」**：要关闭求和路线，需要在 $\mathsf{ZF}(j)$ 内给出「存在一对 BF 候选不可比」的反例，或要给出「$\triangleleft_h$ 在候选类上允许不可比对」的 ZF(j) 定理。本报告**没有**这样的反例；G3/G4 的反例明确只在 ZFC，不能算数。因此不能宣布「求和路线已被否掉」。另外，即便只看 ZFC 类比，本报告也只证到「线性性失败（同秩不可比）」，没证到「不同秩不可比」；所以连类比层面的「不同秩」加强也不足（G4′）。
- **是「等价于新的实质缺口」**：L1（§2 的 (L1)）既非现有引理的推论，也未被现有文件否证；它等价于一句关于 $\triangleleft_h$ 在 BF 长类上的**局部可比性原理**的独立假设。即使接受它，A1 只给出 $\mathcal B_D$ 外的分离集（A2），并不能直接收尾（A4/A5）。故它是**新缺口**，而不是「收尾命题」或「现成推论」。

---

## 2　精确命题与量词

以下「环境 $(\dagger)$」全部取自 `ds_A_sum_representation.md` §1.1–§1.3（引用，不重复证明）：

- $\mathsf{ZF}(j)$：$j:V\to V$ 非平凡初等（初等性只对纯集合语言，允许含 $j$ 的分离和替代）；
  $\kappa=\operatorname{crit}(j)$，$\delta=\sup_{i<\omega}j^i(\kappa)$，$h>\delta$ 为 `AdaptiveCover.md` §2 的最小高度（$h$ 封闭、极限、$j(h)=h$、$\forall\xi<h\,\Theta(V_\xi)<h$）。
- $\mathcal W_h=\{D:D\subseteq\mathcal P(h)\text{ 是超滤子且 }h^h/D\text{ 良序}\}$；对 $i<h$，
  $\mathcal W_i=\{D:D\subseteq\mathcal P(i)\text{ 是超滤子且 }\forall\eta<h,\ \eta^i/D\text{ 良序}\}$。
- 对 $\lambda\le h$ 与 $D,E\in\mathcal W_\lambda$：
  $$D\triangleleft_\lambda E:\Longleftrightarrow \exists w\Bigl[\operatorname{dom}(w)=\lambda\ \wedge\ \forall i<\lambda\ (w_i\in\mathcal W_i\vee w_i=\varnothing)\ \wedge\ \{i<\lambda:w_i\in\mathcal W_i\}\in E\ \wedge\ \forall A\subseteq\lambda\ \bigl(A\in D\Longleftrightarrow\{i<\lambda:A\cap i\in w_i\}\in E\bigr)\Bigr].$$
  （No-Berkeley §3，第 79–87 行；非法位置填 $\varnothing$。）
- $\rho_\lambda:\mathcal W_\lambda\to\mathrm{Ord}$ 为引理 2 的秩函数；$\triangleleft_\lambda$ 严格，且（引理 2 的秩函数性质）
  $$D\triangleleft_\lambda E\ \Longrightarrow\ \rho_\lambda(D)<\rho_\lambda(E). \tag{RANK}$$
- $H:=\operatorname{ran}(\rho_h)$，$I=[h,H)$；$\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h)$，$\mathcal B_D$ 如 `ParentTrace.md` §2。
- BF 好步骤（`ParentTrace.md` 定理 BF）：固定一个 BF 好步骤，$\Lambda_s(y)$ 为按 (BF) 加强记录分出的 $y$ 所在右秩类，$\operatorname{otp}\Lambda_s(y)\ge\alpha\ge2$。取
  $$y=w_n(v),\quad z=\min(\Lambda_s(y)\setminus\{y\}),\quad W=E_{n+1},\quad W'=\text{(BF) 对 }z\text{ 取到的任一 }W'\in W_{u,z},$$
  $$P:=r_*W,\qquad Q:=r_*W'. \tag{CP}$$
  已知（A 的 A0，(CP1)(CP2)）：$P,Q\in\mathcal W_h$，$\rho_h(P)=y\ne z=\rho_h(Q)$，$P\ne Q$，$P\cap\mathcal B_*=Q\cap\mathcal B_*$，$P\cap\mathcal B_D=Q\cap\mathcal B_D$。

### 2.1 被清算的主命题

**(Q$_{\rm all}$)（任务书第 1 问的字面形式）**
$$\forall \lambda\le h\quad\forall D,E\in\mathcal W_\lambda\ \Bigl[\rho_\lambda(D)\ne\rho_\lambda(E)\ \Longrightarrow\ \bigl(D\triangleleft_\lambda E\ \vee\ E\triangleleft_\lambda D\bigr)\Bigr].$$

**(L1)（A 报告的未决主缺口，精确化）**
$$\text{在 }(\dagger)\text{ 与任一 BF 好步骤中取 (CP) 的 }P,Q:\qquad P\triangleleft_h Q\ \vee\ Q\triangleleft_h P. \tag{L1}$$

由 (RANK)，(L1) 的**方向完全由 $y,z$ 决定**：
$$(L1)\quad\Longleftrightarrow\quad \bigl(y<z\ \Rightarrow\ P\triangleleft_h Q\bigr)\ \wedge\ \bigl(z<y\ \Rightarrow\ Q\triangleleft_h P\bigr). \tag{DIR}$$
因为 $y\ne z$，两者恰有一个前件成立。把 (L1) 写成一个全称命题（这才是可用来证明/否证的形态）：
$$\forall \text{（环境 }(\dagger)\text{、BF 好步骤与 (CP) 候选）}\quad\text{（DIR）}. \tag{L1-}\forall$$

### 2.2 辅助命题

- **(A1)**（`ds_A` §3.1 引理 A1，纯 ZF）：若 $w$ 见证 $P\triangleleft_h Q$，则存在唯一 $A_w\subseteq h$ 满足
  $i\in A_w\iff A_w\cap i\notin w_i$，且 $A_w\in P\iff h\setminus A_w\in Q$；特别 $A_w$ 区分 $P,Q$。
- **(A2)**（`ds_A` §4.1 命题 A2）：若 $P,Q$ 为 BK/BF 候选对且 $w$ 见证 $P\triangleleft_h Q$（或反向），而 $w$ 由 $D$、有限序数、有限 $V_h$ 参数定义，则矛盾；更一般地 $A_w\notin\mathcal B_D$（从而 $A_w\notin\mathcal B_*$）。
- **(A4)**（`ds_A` §4.2）：若 (L1) 的见证 $w$ 还满足 $A_w\in\mathcal B_*$（或仅 $\mathcal B_D$），则矛盾（与 BF 的 $\mathcal B_D$-一致冲突）。
- **(A5)**（`ds_A` §4.3，= `ds_B` 定理 5.1 的 BP 形式）：对 BK 候选对的**任意**分离集合 $A$、**任意**弱正规 $N\in\mathcal W_h$，有 $\{\xi<h:m_A(\xi)=\xi\}\in N$、$\{\xi<h:m_A(\xi)<\xi\}\notin N$。
- **(BF-G)**（`ParentTrace.md` 定理 BG）：在 BF 好步骤，对任何两个不同表项，无论在完整超滤子间还是右投影间，都不存在由 $D$、有限序数与 $V_h$ 参数定义的函数 $h\to h$ 把一个推到另一个。

### 2.3 报告要判定的三个问题

1. **(Q$_{\rm all}$)？** 结论：**否**。抽象层有反例（§4.1，纯 ZF，且是不同秩）；ZFC 层只证到「线性性失败（同秩不可比）」（§4.3），不同秩的 ZFC 例子本报告**未构造**（G4′）。$\mathsf{ZF}(j)$ 内本报告**不声称** (Q$_{\rm all}$) 的反例（见 §4.5）。
2. **BK/BF 的附加约束能否阻止反链？** 结论：**不能，且有约束中立的证明（§3）**；但也不能由它们推出可比。它们是 $\triangleleft$-中立的。需要强调「不能阻止」不等于「$\mathsf{ZF}(j)$ 中已经存在反例」：只是说**没有已证定理**把可比性从这些约束推出来，同样也**没有已证定理**与不可比性冲突。
3. **裁决**：见 §1.3，**L1 = 新的实质缺口**。

---

## 3　BK/BF 附加约束与 $\triangleleft_h$ 的关系（任务书第 2 问）

**命题 G-BF（约束中立，相对现有文件）.** 设 $(\dagger)$ 与一个 BF 好步骤给出 (CP) 的 $P,Q$。则：

**(a) 「$\mathcal B_D$/$\mathcal B_*$ 上一致」与「存在和表示」相容。**
若 $P\triangleleft_h Q$ 由 $w$ 见证，则
- A1 给出 $A_w$ 区分 $P,Q$（$A_w\in P$、$A_w\notin Q$）；
- A2 给出 $A_w\notin\mathcal B_D\supseteq\mathcal B_*$。
$\mathcal B_D$ 一致只说 $P,Q$ 在每个 $B\in\mathcal B_D$ 上同值；$A_w\notin\mathcal B_D$ 与之一致（分离集合必须在代数外，这是 A2 的结论而不是矛盾）。**所以「一致」不排除和表示。**
反之，「不存在和表示」也与「一致」相容：存不存在 $w$ 谈的是 $\triangleleft_h$，一致性谈的只是 $\mathcal B_D$ 迹，两者属于不同的数据层。

**(b) 「无允许参数函数投影」(BF-G/BG) 与「存在和表示」相容。**
BG 排除的是「存在由 $D$、有限序数、$V_h$ 参数定义的函数 $f:h\to h$ 使 $f_*P=Q$（或完整超滤子间）」。而 $\triangleleft_h$ 的见证一般**不是**函数投影：
- 当所有 $w_i$ 都是主超滤子且集中于一函数值时，和才退化为 $f_*$（`Fibre.md` §1 的可恢复情形）；
- 一般的 $w_i\in\mathcal W_i$ 非主，和 $Q\text{-lim}_i w_i$ 不是任何 $f_*$；
- 若 $w$ 恰好由允许参数定义的函数投影给出（可恢复情形），则 A2 说这不可能发生（否则 $A_w\in\mathcal B_D$ 与 (BF-r) 冲突）；所以**任何存在的 $w$ 都落在 BG 与 A2 的排除范围之外（不可定义）**。
因此 BG 既不排除 $P\triangleleft_h Q$，也不从 $P\triangleleft_h Q$ 推出矛盾。

**(c) 「同父项 $l_*W'=D$」与可比性。**
现有文件中唯一把「同一父项下的比较」与 $\triangleleft$ 联系起来的定理是 `01_主线/Fibre.md` 定理 D：
$$[q]_D<[q']_D\ \Longrightarrow\ W_q\triangleleft W_{q'},\qquad W_q=(i\mapsto\pi(i,q(i)))_*D,$$
以及 `RightMap.md` 定理 P 之后的共同固定关系情形。两者都要求**可恢复**（存在截面函数 $q$）或**共同固定关系**；BF/BG 恰好说明长类候选**不能**用允许参数恢复（BG），也未被证明由任何（不可定义）函数恢复。**故「同父项」在 BF/BK 文件中不提供任何 $\triangleleft$ 比较。**千万不要把定理 D 的「同父项 ⇒ 线性可比」误搬到 BF 候选（那正是 `work/14_fibre_projection_boundary.md` §2 说的事）。

**(d) 长类序型 $\operatorname{otp}\Lambda_s(y)\ge\alpha$ 与反链。**
现有计数定理（BC/BD/BJ、BB）只限制等价的记录类/表的个数（在 HOD 中小于 $\chi$），并不限制 $\triangleleft$ 的链/反链宽度；没有一条定理说「$\geq\chi$ 个不同秩里必有两个可比」。在外部文献中，反链大小问题正是 Goldberg 的 Question 5.21（在 $I_0$ 下、$L(V_{\lambda+1})$ 中问 $\lambda$-长的 $\lambda^+$-完备超滤子列是否必有可比对），公开未决。因此不能拿类的大小当可比性的论证。

**小结**：BK/BF 的附加约束全是「检验代数上的答案一致」「左投影相同」「不存在特定可定义函数投影」，它们**在 $\triangleleft$-关系上完全中立**：既不推出可比（缺定理），也不与不可比矛盾（无定理）；若真有和表示，A1/A2 表明它自动规避代数并落在不可定义的区域，恰是现有文件允许的。这与 A 报告 §6.1 F1 的判断一致，本报告确认并加细：**中立性可以逐条对四类约束核实**。

---

## 4　精确缺口或反例

### 4.1 抽象反例（纯 ZF，最小，可用于否定「纯序数据 ⇒ 可比」）

取 $X=\{a,b,c\}$，$\lhd=\{(\langle a,b\rangle)\}$（只有一条边），
$$\rho(a)=0,\qquad \rho(b)=1,\qquad \rho(c)=0 .$$
取检验代数 $\mathcal A=\{\varnothing,X\}$（所有元素在 $\mathcal A$ 上取值相同），父项映射 $\ell:X\to\{D_0\}$ 取常值（「同父」），允许函数族 $\Phi=\varnothing$（「无允许参数函数投影」的抽象占位）。则：
- $\lhd$ 良基、传递，$\rho$ 是秩函数（$\rho(x)=\sup\{\rho(y)+1:y\lhd x\}$）；
- $\rho(b)=1\ne0=\rho(c)$，但 $b,c$ 不可比（既无 $b\lhd c$ 也无 $c\lhd b$）；
- $b,c$ 在 $\mathcal A$ 上一致、左投影同为 $D_0$、没有允许的函数投影。
**最小性**：要让「不同秩」与「不可比」同时出现，秩至少取 0 和 1，秩 1 需要一条下方边，故至少 3 个元素；这个例子用 3 个元素达到。

**地位**：这是对**推理形式**「良基 + 秩 + 代数一致（+ 同父 + 无投影） ⇒ 不同秩必可比」的反例；它**不是** $\mathsf{ZF}(j)$ 的模型，也**不是**关于 $\mathcal W_h$ 的陈述（在有限结构里一切都可定义，没有真正的「不可定义投影」概念；$\Phi=\varnothing$ 只是占位）。它说明：要从 (Q$_{\rm all}$) 的否证走到 $\mathsf{ZF}(j)$，必须用上超滤子的**具体结构**（而本报告 §4.3 显示那种结构在 ZFC 里也不支持线性性）。同 `ds_A` §7.1 的例（$R=\{(a,b)\}$ 的 3 元例），此处进一步加了「同父/代数/无投影」的占位。

### 4.2 为什么 (Q$_{\rm all}$) 不能由 No-Berkeley 引理 2 的证明「顺手」得到

No-Berkeley 引理 2 的证明：
1. 对 $\lambda<k$ 证「和仍是 $\mathcal W_\lambda$ 的成员」；
2. 对 $E$ 用 $\rho_i$ 的临时秩 $r_E(D)$：取 $[i\mapsto\rho_i(w_i)]_E$ 在某个序数商中的位置的**最小**值；
3. 「每个非空子族有极小元」（良基），从而 $\triangleleft_\lambda$ 传递、良基，$\rho$ 为秩。

**关键**：$r_E(D)$ 是「对所有表示取**最小**、在 $<E$ 的下方取极小」的构造。它只保证**下方**的良基性；它从不比较 $D$ 与某个**不在同一表示里**的 $E'$。要得 (Q$_{\rm all}$)，需要一种把任意两个 $D,E$ 都塞进同一条 $\triangleleft$-链的「比较装置」。上游文件（No-Berkeley）根本没有这东西；引理 2 **没有**任何形如「对任意 $D,E$, one of $D\triangleleft E$, $E\triangleleft D$, or ...」的结论。因此 (Q$_{\rm all}$) 更不是引理 2 的推论。这是本报告对 A 报告 F1 的加固：F1 不只是「没找到」，而是「从引理 2 给出的数据在逻辑上推不出」（G2）。

### 4.3 ZFC 里的实情（**仅 ZFC，不是 $\mathsf{ZF}(j)$ 反例**）

**先确认关系就是 Goldberg 的 Ketonen 序。** Goldberg 的 Ketonen 序（arXiv:1810.04284 定义 4.5；亦见 arXiv:2006.01084 定义 5.5）：对 $\delta$ 上可数完备（均匀）超滤子 $U,W$，$U<_E W$ 当且仅当存在在 $0<\alpha<\mathrm{sp}(W)$ 上定义的可数完备超滤子 $U_\alpha$，使对所有 $X$，$X\in U\iff$ 对 $W$-几乎所有 $\alpha$ 有 $X\cap\alpha\in U_\alpha$。No-Berkeley 的 $\triangleleft_\lambda$（初始段和：$w_i$ 是 $i$ 上的超滤子，$i<\lambda$）在 ZFC 中就是这一构造的层级写法（把 $w_i$ 视为集中在 $i$ 的 $\bar w_i$：$A\in\bar w_i\iff A\cap i\in w_i$）。在 $\lambda=h$ 时，$\mathcal W_h$ 的「所有商良序」条件对可数完备超滤子自动成立（选择 + 可数完备 ⇒ 超幂良基）。**这个等价（及以下的全部内容）用到了 ZFC，$\mathsf{ZF}(j)$ 里没有，不能搬。**

**(a) 线性性在 ZFC 的模型中确实失败（条件于一个 ZFC 模型事实）。**
**假设** ZFC 模型中 κ 是**最小**可测基数，且 κ 上有**两个**正规测度 $U_1\ne U_2$。则：
- $U_1,U_2$ 在 Mitchell 序中不可比：若 $U_1\in \mathrm{Ult}(V,U_2)$，则 $M_{U_2}=\mathrm{Ult}(V,U_2)\models$「$U_1$ 是 κ 上的正规测度」，故 $M_{U_2}\models$「κ 可测」；由 Łoś 得 $\{\alpha<\kappa:\alpha\ \text{可测}\}\in U_2$，与 κ 最小可测矛盾。
- 同理 $U_2\notin\mathrm{Ult}(V,U_1)$。
- Goldberg：**Ketonen 序限制在正规测度上等于 Mitchell 序**（Ketonen 序扩张种子序；在正规测度上 Mitchell = Ketonen = 种子序 = Lipschitz）。
故 $U_1,U_2$ 在 Ketonen 序中不可比。这也是 UA 失效（Ketonen 线性性 ⇔ UA）在该模型中的体现。
> **来源注（按文献转述，未逐字核对原文）**：Friedman–Magidor, *The number of normal measures*, JSL 74 (2009) 摘要称「用一个可测基数、统一论证处理所有情形」；其所引他处提到 Friedman–Magidor 可给出恰有两个正规测度的可测基数。**「κ 为最小可测且恰有两个正规测度」这个组合的存在性**，本报告按上述摘要与常见转述采纳，未逐字核对 Theorem 1 的表述；若审计要引用，请以原文为准。本报告的结论只用到「假设有这样的 ZFC 模型」这一条件句形（下称 (*)）。

**(b) 但这两个的 Ketonen 秩相同（都等于 κ）。** 理由同 §7 (Z4) 的计算：正规测度 $U$ 之下只有主超滤子 $p_\gamma$（$\gamma<\kappa$），故 $\rho_h(\bar U)=\kappa$ 对两个都一样。所以 (a) 只否定「线性性」，**没有**回答「两个**不同秩**的是否必可比」。

**(c) 一个想造「不同秩」的诱人构造反而失败（必须记录）。** 取 $V=e_*(U\otimes U)$ 为 κ 上 κ-完备非正规超滤子（$e:\kappa\times\kappa\to\kappa$ 是满足 $e(\alpha,\beta)\ge\alpha$ 的双射），令 $\bar U,\bar V$ 为它们在 h 上的提升。直觉上 $\bar V$「更大」应不可比，但 §7 (Z7) 直接验证

$$\bar U\ \triangleleft_h\ \bar V$$

（取 $w_i=p_{g(i)}$，$g(e(\alpha,\beta))=\alpha$；$g$ 是模 $V$ 的回归函数，合法；求和公式给 $\bar U$）。**因此「从正规 $U$ 造非正规 $V$ 得不可比」的简单企图是错的**，不能拿它当不同秩反例。

**(d) 结论（ZFC 层，诚实标注）**：本报告在**真实超滤子**（ZFC）层证明了「线性性失败」（同秩不可比，(a)），**没有**证明「存在不同秩且不可比的 $\mathcal W_h$ 成员」（加强版）。任务书第 1 问的加强版在 ZFC 层本报告**未决**（G4′）；纯逻辑形式的否证仍由 §4.1 提供。

**地位与警告（必读）**：
- 以上 (a)–(c) **只能在 ZFC 中使用**（用到可测基数、正规测度、Fubini 积、良基超幂、UA 的独立）；**不是 $\mathsf{ZF}(j)$ 的反例**，不能写进 $\mathsf{ZF}(j)$ 的推理，也不能据此宣布 L1 已否。
- 特别地，在 $\mathsf{ZF}(j)$ 中不能假定有「最小可测基数」、正规测度存在、$\mathcal W_h$ 中元素可数完备可分等；$\mathsf{ZF}(j)$ 的世界里 $h$ 是「封闭高度」，$\mathcal W_h$ 的元素由嵌入/序列给出，情况完全不同。
- 还要注意：**ZFC 例子不能同时模拟「$\mathcal B_*$ 上一致」**。在 ZFC 中若 $V=\mathrm{HOD}$（如 $L[U]$，UA 成立，Ketonen 线性），则 $\mathcal B_*=\mathcal P(h)$，两个不同超滤子绝不可能在 $\mathcal B_*$ 上一致。BK/BF 候选对本质上是「非 OD 现象」，ZFC 模型里根本不存在。故 §4.3 只给「不可比不是不可想象」的直觉，绝不是 BK 候选的模型。
- 另注：Goldberg 的 *Even ordinals and the Kunen inconsistency* (arXiv:2006.01084) 定理 5.12 在无选择大基数语境下只说 Ketonen 序「几乎线性」（每个 rank 的集合小），Prop 5.13 则说**真线性性与 $\kappa_\omega(j)$-DC 不相容**；该文 Question 5.21 把「$I_0$ 下 $\lambda$-长 $\lambda^+$-完备超滤子列是否必有可比对」列为未决问题。可见即便在无选择大基数世界，「线性性/反链大小」也不是可用的现成事实。**这些同样不构成 $\mathsf{ZF}(j)$ 的结论。**

### 4.4 $\mathsf{ZF}(j)$ 内的精确缺口

**缺口陈述.** 在 $(\dagger)$ 与 BF 好步骤下取 (CP) 的 $P,Q$：
$$\underbrace{y<z\ \Rightarrow\ P\triangleleft_h Q}_{\text{未证；也无反例}},\qquad
\underbrace{z<y\ \Rightarrow\ Q\triangleleft_h P}_{\text{同上}}.$$

**精确失败点（可在正文逐条核对）**：
- **F1'（秩差前提不够）**：唯一已证的序关系是 (RANK)：$\triangleleft$ ⇒ 秩严格增。其**逆**在现有文件中没有任何依据（No-Berkeley 引理 2 无线性性；抽象反例 G2 说明不可由序数据推出）。
- **F2'（约束不救）**：BK/BF 的四类约束在 $\triangleleft$ 上中立（§3）。$A_2$ 甚至指出：若有和表示，它的分离集自动排除在 $\mathcal B_D$ 之外，故「$\mathcal B_D$ 一致」排斥不了它。
- **F3'（具体超滤子结构不可搬）**：§4.3 的 ZFC 事实用到了可测基数/正规测度/Fubini 积/选择（可数完备 ⇒ 良基超幂）；这些**在 $\mathsf{ZF}(j)$ 里都不被假设**，且 $\mathsf{ZF}(j)$ 的 $\mathcal W_h$ 是「封闭高度上的超滤子」而非可测基数上的测度。把 ZFC 反例搬到 (CP) 类上是非法外推。
- **F4'（cannot 否证）**：要否 (L1)，需在 $\mathsf{ZF}(j)$ 内造出「BF 好步骤 + $y<z$ + $P\not\triangleleft_h Q$」；这需要 (a) 一个 $\mathsf{ZF}(j)$ 的模型（一致性未知），(b) 证明对**所有**长度 $h$ 的和序列 $w$ 都不表示，这是 $\Pi$ 型断言。本报告没有、也不声称有。

### 4.5 「不同秩」这一加强在 ZFC 的真实超滤子层的状态（诚实标缺）

- 本报告在 ZFC 层证明的是**较弱**结论：**线性性失败**（同秩不可比，见 §4.3 (a)、(b)）。**没有**在 ZFC 层构造出「不同秩 + 不可比」的 $\mathcal W_h$ 成员：§4.3 (c) 的诱人构造其实是可比的（$\bar U\triangleleft_h\bar V$），§7 (Z7) 是它的逐步验证。
- 因此对第 1 问的**加强版**（两个比较秩不同的 $\mathcal W_h$ 成员是否必可比）：
  - **纯逻辑/抽象层**：**已否**（§4.1，3 元反例，ZF 可表达）；
  - **ZFC 真实超滤子层**：**本报告未决**（没有构造）；
  - **$\mathsf{ZF}(j)$ 层**：**未决**。
- 说明：一个反驳「不同秩 ⇒ 可比」的 ZFC 例子，需要同时做到 (i) 两枚 $\mathcal W_h$ 成员秩不同，(ii) $\triangleleft_h$ 两向都不成立。本报告只有 (§4.3 (a)) 中「同秩不可比」的一枚。二者不能互相替代，不能含糊其辞。

### 4.6 裁决的精确表述

- **作为 $\mathsf{ZF}(j)$ 的命题**：(L1) **未决**（G6）；本报告没有把 (L1) 证成，也没有否证。
- **作为关于现有文件可推导性的命题**：(L1) **不可由现有定理推出**（G1/G2）；且现有文件也无反例（G6/F4'）。
- **因此**：按任务书的三选项，**裁决 = 「等价于新的实质缺口」**。建议把 (L1) 作为与 (CW_α)、第八/九轮分支同级的独立未决命题登记；**不要**把它写进主线作为「可推进的中间目标」，也**不要**据此宣布求和路线关闭。
- **附带**：即使将来证出 (L1)，A1 得到的分离集 $A_w$ 仍满足 $A_w\notin\mathcal B_D$（A2），A4/A5 说明「再推低秩」这一步与矛盾等价，而不是可独立推进的中间命题。所以（L1）不是收尾命题。

---

## 5　依赖清单（逐条，含是否用选择）

| # | 文件·定理 | 用途 | 是否用选择 |
|---|---|---|---|
| 1 | `large-cardinal-research/berkeley/No-Berkeley.md` §3 第 73–115 行（$\mathcal W_\lambda,\triangleleft_\lambda$、引理 2、引理 3、$\rho$） | $\mathcal W_h$ 与 $\triangleleft_h$ 的定义、引理 2 的传递+良基、$\rho$ 为秩 | **否**（原证明用 ZF 的秩递归、$\Theta(V_\xi)$ 界、序数最小化） |
| 2 | `large-cardinal-research/berkeley/No-Berkeley.md` §2 引理 1 | 封闭高度 $h$ 的存在与 $\Theta(V_\xi)<h$ | 否 |
| 3 | `ds_A_sum_representation.md` §1.1–1.3（A0、(CP)、(CP1)、(CP2)） | 候选对的定义与已证性质 | 否（引用其结论；其证明见 BF/BK） |
| 4 | `ds_A_sum_representation.md` §3 A1 | 若 $P\triangleleft_h Q$ 则有唯一 $A_w$ 分离 | 否（ZF 超限递归） |
| 5 | `ds_A_sum_representation.md` §4.1 A2 | 若存在，则 $A_w\notin\mathcal B_D$、不可由允许参数定义 | 否 |
| 6 | `ds_A_sum_representation.md` §4.2 A4、§4.3 A5（= `ds_B_rank_descent.md` 定理 5.1） | 条件闭合；BK 分离集不满足严格退缩 | 否（A5 依赖 BO、BP 的既有用法，见 `work/13` 的 $h^h/D$ 良序提醒） |
| 7 | `02_覆盖与正规理想分支/ParentTrace.md` §2 $\mathcal B_D$、定理 BF、定理 BG | 候选存在、$\mathcal B_D$ 一致、无可定义函数投影 | 否（原文：测度计数/HOD 内部） |
| 8 | `02_覆盖与正规理想分支/UniversalTrace.md` §3 定理 BK | 候选与 $\mathcal B_*$ 一致 | 否 |
| 9 | `01_主线/Fibre.md` 定理 D | **正例**：可恢复同父后继线性可比（$[q]_D<[q']_D\Rightarrow W_q\triangleleft W_{q'}$） | 否（原文用 $Q_i$ 固定性） |
| 10 | `01_主线/RightMap.md` 定理 P 之后 | 共同固定关系下的比较 | 否（原文用 $Q_i$ 固定性） |
| 11 | `work/12_BK_BC_BP_audit.md` §3.2（另有 §5 三条最小待证命题） | 指出「求和表示仍是独立缺口」、与 A 报告一致 | —（审计文件） |
| 12 | `work/14_fibre_projection_boundary.md` §2 | 可恢复 $W_q$ 路线不能用于 BF/BK 长类 | —（审计文件） |
| 13 | **外部（ZFC）** Goldberg, *The Ketonen order*, JSL 85 (2020) 585–604：Ketonen 序良基；**线性性 $\leftrightarrow$ UA** | 说明「线性性」是 UA 级别，不是 ZFC 定理；给 ZFC 类比 | **是**（ZFC 内部，且用选择；仅作类比，不进 $\mathsf{ZF}(j)$ 推理） |
| 14 | **外部（ZFC）** Goldberg, *The Ultrapower Axiom from Determinacy*（摘要：UA independent of ZFC） | 佐证 UA 非 ZFC 定理 | 是（外部） |
| 15 | **外部（ZFC）** Goldberg, *Even ordinals and the Kunen inconsistency*：Def 5.5（Ketonen 序）、Thm 5.12（choiceless 大基数下「almost linear」）、Prop 5.13（真线性性与 $\kappa_\omega(j)$-DC 不相容）、Q 5.21（反链大小问题） | 说明「线性性」在无选择大基数语境下也不是可用的；反链结构仍未解决 | 是（内部假设含 DC 等） |
| 16 | **外部（ZFC）** Friedman–Magidor, *The number of normal measures*, JSL 74 (2009)：从一可测基数可强迫最小可测上恰有两个正规测度 | 给出 ZFC 中正规测度不可比的模型；同秩（κ）不可比 | 是 |
| 17 | **外部（ZFC）** Goldberg, *The seed order*, arXiv:1810.04284，定理 1.3（Ketonen 序线性 $\Leftrightarrow$ UA）、引理 4.7（Ketonen 序 = `W-lim` 形式） | 把 No-Berkeley $\triangleleft$ 认成 Ketonen 序；说明线性性是 UA 级 | 是（外部） |
| 18 | **外部（纯 ZF 逻辑形式）** §4.1 的 3 元抽象反例 | 说明 (Q$_{\rm all}$) 不可由「良基+秩+代数一致+同父+无投影」的抽象数据推出 | **否**（有限结构，ZF 可表达） |
| 19 | 本报告 §7 (Z7) 的 $\bar U\triangleleft_h\bar V$ 验证 | 记一个**失败**的「不同秩不可比」构想（其实是可比的）；同时给出正规测度下方秩 $\rho_h(\bar U)=\kappa$ 的核算 | **是**（可测基数、Fubini 积等；仅 ZFC 类比） |

**选择使用核查.** 本报告一切用于 $\mathsf{ZF}(j)$ 语境的步骤（引理 2 的引用、A1、A2、A4、A5、§4.1 的抽象反例）**都不用选择**；所有对选择的依赖集中在 §4.3、§7 与 §5 表第 13–17、19 行的 **ZFC 类比**，这些已经在正文逐处标注「不可搬到 $\mathsf{ZF}(j)$」。本报告不使用 $\mathrm{AC}$、$\mathrm{DC}$、HOD 良序或外部选择来推 $\mathsf{ZF}(j)$ 的任何结论。

---

## 6　建议：是否需要向 Gemini 申请升级汇报给 GPT

**建议：需要（按「支线裁决」类，非红灯预警）。**

理由：
1. 本报告的结论直接针对 A 报告留下的主缺口 L1，并且是「**不可证、不可否、属新缺口**」的裁决；这会影响主线（若 GPT 仍把「不同右秩 ⇒ 有和表示」当作可推进的中间目标，就会浪费额度）。
2. 报告给出两条可复核的硬边界：
   - **边界一（逻辑形式）**：§4.1 的 3 元抽象反例（ZF 可表达）。
   - **边界二（ZFC 类比）**：Ketonen 序的线性性 $\leftrightarrow$ UA（Goldberg），UA 独立于 ZFC；在 Friedman–Magidor 的 ZFC 模型中，最小可测基数上的两个正规测度在 Ketonen 序不可比（同秩 κ）。此例明确只在 ZFC，不能当 $\mathsf{ZF}(j)$ 反例；且它只否证线性性，不否证「不同秩 ⇒ 可比」。
3. 报告也说明了**不能**宣布求和路线关闭：没有 $\mathsf{ZF}(j)$ 反例。这一「不越界」的措辞需要 Gemini 把关后再决定如何向 GPT 表述。
4. 报告给出**应该怎样处置**：(i) 把 (L1) 作为与 (CW_α) 同级的独立未决命题登记；(ii) 不再把求和路线当「可推进中间目标」，但也不宣布已死；(iii) 若 GPT 想关闭它，需要显式假设「存在 BF 候选不可比」作为新原理，或给出真正的 $\mathsf{ZF}(j)$ 模型构造——两者都不是本报告的内容。

**建议的报送文案（给 Gemini）**：
> G 支线裁决：L1（BK/BF 候选对之间的 $\triangleleft_h$ 可比性）**不能由现有文件推出**（No-Berkeley 引理 2 只有良基+传递+秩，无线性性；一个 3 元抽象反例说明「良基+秩+$\mathcal B_D$ 一致+同父+无投影」的抽象数据推不出「不同秩 ⇒ 可比」）。ZFC 类比：$\triangleleft$ 即 Ketonen 序，其线性性 $\leftrightarrow$ UA（Goldberg），UA 独立于 ZFC；在 Friedman–Magidor 的 ZFC 模型中两个正规测度同秩（κ）不可比，故线性性失败——但只在 ZFC，**不是 $\mathsf{ZF}(j)$ 反例**，且未给出「不同秩不可比」的 ZFC 例。BK/BF 的附加约束在 $\triangleleft$ 上中立：若真有和表示，A1/A2 说其分离集必在 $\mathcal B_D$ 外，与「$\mathcal B_D$ 一致」不矛盾；BG 的「无可定义函数投影」也不排除和表示（和不是函数投影）。**结论**：L1 是新的实质缺口（不是可证、不是可否）。建议把 L1 作为与 (CW_α) 同级的未决命题登记；不要据此宣布求和路线已关闭，也不要把它当作可推进的中间目标。请决定是否升级给 GPT。

---

## 7　附：§4.3 的细节（ZFC 例的逐步验证）

以下只在 ZFC 中工作；所有式子都**不是** $\mathsf{ZF}(j)$ 的结论。

**(Z1) 记号.** κ 最小可测基数，U 正规测度，$j_U:V\to M_U$，$[id]_U=κ$。$h>\max\{\kappa,\,j_U(\kappa)\}$（如需要可再取大）。对 $D$ 在 h 上的超滤子，记
$$\bar D:=\{A\subseteq h:A\cap\kappa\in D\}\quad(\text{把 }D\text{ 提升到 }h,\ \text{集中在 }\kappa);\qquad p_\gamma:=\{A\subseteq h:\gamma\in A\}\ (\text{主超滤子}).$$

**(Z2) $\bar U,\bar V\in\mathcal W_h$.** 可数完备 ⇒ 每个序数商良序（良基 + 线性），故 $h^h/\bar D$ 良序。$V$ 取 κ-完备（由 $U\otimes U$ 推前），故 $\bar V$ 可数完备。

**(Z3) 主超滤子 $\mathcal W_i$（$i<\kappa$）.** 若 $w\in\mathcal W_i$ 则 $w$ 可数完备（取 $\eta=\omega$：否则在 $\omega^i/w$ 中得下降列）。若 $w$ 非主，则其超幂良基 ⇒ 有可测基数 $\le i$ 或可对 $w$ 集中之有界集作归纳；两者都与 κ 最小矛盾。故 $w$ 主。

**(Z4) 下方计算 $$\rho_h(\bar U)$$.** $D\triangleleft_h\bar U$ ⇒ $D=\bar U\text{-lim}_i w_i$；对 $\bar U$-几乎所有 $i$ 是 $i<\kappa$（因 $\bar U$ 集中 κ）且 $w_i$ 主，$w_i=p_{\alpha_i}$，$\alpha_i<i$。令 $f(i)=\alpha_i$，则
$$A\in D\iff \{i<\kappa:\alpha_i\in A\}\in U\iff [f]_U\in j_U(A).$$
$U$ 正规 ⇒ $f$ 模 U 常值 ⇒ $[f]_U=\gamma<\kappa$。于是 $D=p_\gamma$。反向每个 $\gamma<\kappa$ 都可取常值 $f$ 得到 $p_\gamma$。故 $D\triangleleft_h\bar U\iff D\in\{p_\gamma:\gamma<\kappa\}$。归纳得 $\rho_h(p_\gamma)=\gamma$（下方为 $\{p_\delta:\delta<\gamma\}$），从而
$$\rho_h(\bar U)=\sup_{\gamma<\kappa}(\rho_h(p_\gamma)+1)=\kappa .$$

**(Z5) $\bar V$ 的下方是什么.** 由 (Z3)，对 $i<\kappa$ 有 $w_i$ 主。设 $D\triangleleft_h\bar V$，取表示 $w$。则对 $\bar V$-几乎所有 $i$ 有 $i<\kappa$ 且 $w_i=p_{\alpha_i}$，$\alpha_i<i$。令 $f(i)=\alpha_i$，则
$$A\in D\iff \{i<\kappa:\alpha_i\in A\}\in V\iff \{i:\alpha_i\in A\cap\kappa\}\in V \iff (f_*V)(A\cap\kappa).$$
即 $D=\overline{f_*V}$，其中 $f$ 是模 $V$ 回归的函数（$f(i)<i$）。反向：每个模 $V$ 回归的 $f$ 都给出这样的和表示。故
$$\{D: D\triangleleft_h \bar V\}\;=\;\{\overline{f_*V}: f\text{ 模 }V\text{ 回归}\}.$$

**(Z6) 为什么 $(\bar U,\bar V)$ 不是反例.** 取 $V=e_*(U\otimes U)$，$e$ 满足 $e(\alpha,\beta)\ge\alpha$，$g(e(\alpha,\beta))=\alpha$。$g$ 模 $V$ 回归（$g(i)<i$）。并且对 $B\subseteq\kappa$，$g_*V(B)$ 成立 $\iff\{(\alpha,\beta):\alpha\in B\}\in U\otimes U\iff B\in U$（因为 $\{\beta:\alpha\in B\}$ 要么是 $\kappa$（$\alpha\in B$）要么是 $\varnothing$）。故 $g_*V=U$，$\overline{g_*V}=\bar U$，于是
$$\bar U\triangleleft_h\bar V .$$
**这是一对比可比的超滤子，不是反例。** 这同时说明「从正规 $U$ 出发造非正规 $V$ 得不可比」的直觉是错的；要造不同秩的反例需另想办法（本报告未做到）。

**(Z7) 直接验证 $\bar U\triangleleft_h\bar V$（和表示）.**
取 $w_i:=p_{g(i)}$（$i<\kappa$），$i\ge\kappa$ 处取 $\varnothing$。则 $w_i\in\mathcal W_i$（主超滤子），对 $\bar V$-几乎所有 $i$（即 $i<\kappa$）合法。对 $A\subseteq h$：
$$\{i<h: A\cap i\in w_i\}\in\bar V \iff \{i<\kappa: g(i)\in A\}\in V \iff (g_*V)(A\cap\kappa)\iff A\cap\kappa\in U \iff A\in\bar U .$$
最后一步是 $\bar U$ 的定义。所以 $(A\in\bar U\iff\{i:A\cap i\in w_i\}\in\bar V)$ 对一切 $A\subseteq h$ 成立，$\bar U\triangleleft_h\bar V$ 得证。$\square$

**(Z8) 正规测度同秩.** κ 最小可测，U₁,U₂ 为两个正规测度。由 (Z4) 的同一计算，$\rho_h(\bar U_1)=\rho_h(\bar U_2)=\kappa$；由「Ketonen 序在正规测度上与 Mitchell 序重合」及 $U_1,U_2$ 的 Mitchell-不可比（若 $U_1\in\mathrm{Ult}(V,U_2)$ 则 Łoś 给 $\{\alpha<\kappa:\alpha\text{可测}\}\in U_2$，与最小性矛盾），二者 Ketonen-不可比。这给出**同秩**的 ZFC 反链，但**不**否证「不同秩 ⇒ 可比」。

> 注（诚实标注）。本报告没有在 ZFC 的真实超滤子层构造「不同秩 + 不可比」的 $\mathcal W_h$ 成员；第 1 问加强版的答复是：抽象层已否（§4.1），ZFC 层与 $\mathsf{ZF}(j)$ 层未决（G4′）。

---

## 8　自查表（按任务书）

- **1. 两个不同比较秩的 $\mathcal W_h$ 超滤子是否必然 $\triangleleft_h$-可比？** —— **否**（**抽象层**已证，§4.1 的 3 元反例，ZF 可表达；**ZFC 真实超滤子层**：线性性失败已证（同秩不可比，§4.3(a)），但「不同秩 + 不可比」本报告**未构造**（G4′）；**$\mathsf{ZF}(j)$ 层**：未决）。见 §1、§4.1、§4.3、§4.5。
- **2. BK/BF 额外约束能否阻止反链或与反链相容？** —— 逐条核实为**中立**；与「可比」不矛盾、与「不可比」也不矛盾（无定理）。见 §3。
- **3. 裁决** —— 「等价于新的实质缺口」，不是可证，也不是可否（不可宣布关闭路线）。见 §1.3、§4.6。
- **4. 反例优先 / 不跳量词 / 不误用选择** —— 抽象反例给出；每个「取代表」「取最小」的合法性已检查；所有选择依赖集中在 ZFC 类比并逐处标注。见 §4、§5 选择核查。
- **5. 不越界** —— 全文无 $\mathsf{ZF}(j)$ 不一致或一致的声称；无对 canonical 文档的修改；只写本文件。
- **6. 任务板** —— 先 `team_task_get task-13`，claim，完成后 complete。

---

### 附：本报告与 A 报告的关系（避免重复劳动）

- A 报告 §6.1 F1 说「从 BF/BK 到 $\triangleleft$ 没有任何中间定理」；本报告确认它，并给出两条硬证据：**逻辑形式反例（§4.1）** 与 **ZFC-UA 类比（§4.3）**。
- A 报告 §6.1 F1 末尾说「没有 totality」；本报告把 totality 的失败落实为具体的（ZFC）不可比对（§4.3），并指出其不能搬入 $\mathsf{ZF}(j)$。
- A 报告 §7.1 已有 3 元抽象例；本报告把它升级为同时满足「同父/代数一致/无允许投影」占位的版本（§4.1），并明确其「仅否定推理形式」的地位。
- A 报告 §9 第 2 条建议「做一次否证实验」；本报告即该实验的书面结果：**否证实验在 $\mathsf{ZF}(j)$ 内无法完成**（缺模型），但在抽象形式与 ZFC 类比层给出了否证；因此应把 L1 登记为独立缺口（§4.6）。
