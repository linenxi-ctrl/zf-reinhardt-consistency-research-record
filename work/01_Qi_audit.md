# work/01　Q_i 的精确含义、h 的 δ-可定义性，以及“最终固定”定理

审计人：audit-q（子代理）　日期：2026-12-27
对象：`01_主线/AdaptiveCover.md` §2–§3、`01_主线/TestChain.md` §5–§6 与末尾注记、`04_审计/FixedHeightAudit.md`、`04_审计/ReinhardtBridge.md`、其余出现 `Q_i` 的位置。
只写本文件 `work/01_Qi_audit.md`；未改动其它任何文件。

> **skill 检查**：本会话可用 skill 目录中没有与集合论/数学研究匹配的 skill，故未加载任何 skill。**无匹配 skill**。

> 状态标签：**【已证】**＝从原文定义与 $\mathsf{ZF}(j)$ 出发可写全的纸面推导；**【条件性】**＝明确列出所依赖的原文论证或假设；**【猜想/未完成】**＝尚未证明。本报告**不**声称证明 $\mathsf{ZF}(j)$ 不一致。

---

## 0　给 lead 的结论速览（可直接采用）

1. **【已证·订正审计】$Q_i$ 的正确读法是取值迭代**：令 $F=j\restriction V_\Gamma$（集合），$Q_0=F$、$Q_{i+1}=j(Q_i)$，即 $Q_i=j^i(F)$。它把 $V_\Gamma$ 映到 $V_\Gamma$，是初等自嵌入，且
   $$\operatorname{crit}(Q_i)=\kappa_i=j^i(\kappa),\qquad Q_i(j^i(x))=j^i(j(x))\ (x\in V_\Gamma),\qquad Q_i(\alpha)=j(\alpha)\ (\alpha\in j^i``V_\Gamma).$$
   `04_审计/FixedHeightAudit.md` §1 第 19–21 行的“$Q_i$ 的作用就是 $j^{i+1}$ 的限制，因此 $Q_i(\alpha)=j^{i+1}(\alpha)$”**是错的**；同一文件第 25 行“对 $\alpha<\delta$ 最终固定”恰与它自相矛盾。正确公式是 $Q_i(j^i(x))=j^{i+1}(x)$（作用在 $j^i(x)$ 上）而不是 $Q_i(x)=j^{i+1}(x)$。反例：$Q_1(\kappa)=\kappa$（因 $\kappa<\operatorname{crit}(Q_1)=\kappa_1$），而 $j^2(\kappa)=\kappa_2\neq\kappa$。同一错句也见 `04_审计/ReinhardtBridge.md` 第 34–38 行和 `01_主线/TestChain.md` 第 115 行。

2. **【已证，条件于 `AdaptiveCover` §2 对 $h$ 存在性的归谬】** $h$ 由 $\delta$ 在纯集合语言中一阶可定义（“合格图”的“初等”用集合结构 $V_\tau$ 的满足谓词一阶化；极限基数、无界都一阶可表达）。由 $j(\delta)=\delta$ 与 $j$ 的初等性立即得
   $$j(h)=h,\qquad Q_i(h)=h\quad(\forall i<\omega),$$
   且 $h$ 是 $j$ 的不动点。因此 `FixedHeightAudit` §1 的“除非另证 $j(h)=h$”以及 §3 开头“若把高度改为固定点……”所悬置的那一步可以补上；**实际不需要改高度**。

3. **【已证·主定理：尾引理】** 对任意 $j$ 不动点（极限）$\Gamma$，
   $$\forall\alpha<\Gamma\ \exists N<\omega\ \forall i\ge N\quad Q_i(\alpha)=\alpha . \tag{T}$$
   也就是说，**不只是 $\alpha<\delta$，而是所有 $\alpha<\Gamma$ 都被 $Q_i$ 最终固定**。证明正是 `TestChain` §2 的最小反例论证搬到 $s_i=Q_i$ 上（关键：$j(Q_i)=Q_{i+1}$，故 $j(\langle Q_i\rangle)$ 是尾序列）。因此：
   - `04_审计/FixedHeightAudit.md` §1“已知只保证 $\alpha<\delta$”、§2“$Q_i(\alpha)=j^{i+1}(\alpha)$ 没有理由等于 $\alpha$”、§3“要得到‘所有 $\alpha<h$ 最终固定’还需 $[\delta,h)\subseteq\operatorname{Fix}(j)$”**都不成立**；这些结论建立在一个错误的 $Q_i$ 读法上，并且忽略了本来就写在 `TestChain` §5 的尾列论证。
   - `TestChain` §5 第 91 行“充分晚的 $Q_i$ 固定 $h$……每个 $h$ 以下的序数最终都被固定”**按正确读法是真的**（只要所选 $\Gamma>h$），并**不需要** $h$ 是 $j$ 的不动点。
   - $Q_i$-固定与 $j$-固定**不是一回事**：$\delta+\kappa$ 被 $j$ 移动（$j(\delta+\kappa)=\delta+\kappa_1$），但对 $i\ge1$ 有 $Q_i(\delta+\kappa)=\delta+\kappa$（$Q_i$ 固定 $\delta,\kappa$）。这解释了为什么“$\alpha\in[\delta,h)$ 不是 $j$ 不动点”**不等于**“$Q_i(\alpha)$ 不稳定为 $\alpha$”。

4. **结论：第 13 轮的这道“高度固定性缺口”是假缺口。** `FixedHeightAudit` §4 列出的四项“在修复前不能作为已完成推导”的结果，就它们对 $Q_i$ 固定性的依赖而言**可以保留**（逐条见表 4.1 和第 4.3 节）：`TestChain` §5 的有限测试非空、`AdaptiveCover` §3 的可移动性引理、`FixedRanks`/`CofinalityMerge`/`UniversalTrace` 中依赖“逐点固定 $V_h$ 输入”的计数，都能用 (T) 补足。真正剩下的只是**其它独立问题**（例如 $h$ 的存在性归谬本身、反射高度的选择、以及 `E_n` 的结构——见 §3.7 旁注），不在本报告审计范围。

5. 需要 lead 决策的只有一件事：**把第 13 轮审计的这几句判错，并撤回“$Q_i$ 只保证 $<\delta$ 固定”的总体判断**。建议替换文本见 §4.5；在改动之前，本文可作为直接引用的证据。

---

## 1　$Q_i$ 的数学含义（严格判定）

### 1.1　把 $j^i(j\restriction V_\Gamma)$ 读成什么

写
$$F:=j\restriction V_\Gamma=\{\langle x,j(x)\rangle:x\in V_\Gamma\}.$$
这是**集合**。对集合 $A$，$j(A)$ 是 $j$ 在 $A$ 上的取值（元素像，值像）；设
$$Q_0:=F,\qquad Q_{i+1}:=j(Q_i). \tag{1.1}$$
这就是原文记号 $Q_i=j^i(j\restriction V_\Gamma)$ 在集合论里的自然解释：把限制图 $F$ 连续作 $i$ 次 **值像**。

**另两个可能的读法（必须排除）：**

- **读法 B（函数复合）**：$Q_i=j^{i+1}\restriction V_\Gamma$。此时 $\operatorname{crit}(Q_i)=\kappa$ 对所有 $i$ 成立，$Q_i(\kappa)=\kappa_{i+1}\neq\kappa$，所以 $\kappa$ 永不被固定。它与原文“**临界点为 $\kappa_i$**”（`TestChain` 第 91 行）不可能同时成立。
- **读法 C（先限制后复合再限制）**：与 B 相同，不是原文所说的对象。

**判定**：只有读法 A 与原文的“临界点为 $\kappa_i$、临界点趋于 $\delta$”相容，且与 `TestChain` 第 91 行“沿 $j$ 搬运整列得到尾列”相容。下文一律用读法 A。

### 1.2　$Q_i$ 的定义域、初等性和临界点

**【已证】** 对每个 $i<\omega$：

1. $Q_i$ 是函数，且 $\operatorname{dom}(Q_i)=V_\Gamma$、$\operatorname{ran}(Q_i)\subseteq V_\Gamma$。
2. $Q_i$ 是初等自嵌入 $V_\Gamma\to V_\Gamma$。
3. $\operatorname{crit}(Q_i)=\kappa_i=[i]\text{ 的 }j^i(\kappa)$。

证明。(1) 由元素性，$j(V_\Gamma)=V_{j(\Gamma)}=V_\Gamma$（这里 $V_\alpha$ 由秩层级定义，$j(V_\alpha)=V_{j(\alpha)}$）。$F$ 的定义域是 $V_\Gamma$；反复用 $\operatorname{dom}(j(A))=j(\operatorname{dom}A)$ 得 $\operatorname{dom}(Q_i)=V_\Gamma$。值域同理。  
(2) $F:V_\Gamma\to V_\Gamma$ 是初等自嵌入（$j$ 对纯集合语言初等，$V_\Gamma$ 在 $j$ 下不变，且 $V_\Gamma$ 满足关系的满足性绝对）；语句“$F$ 是 $V_\Gamma$ 到自身的初等自嵌入”是纯集合语言语句（$V_\Gamma$ 是集合、满足谓词可定义），把它沿 $j$ 搬运得 $j(F)=Q_1$ 也是初等自嵌入；归纳得每个 $Q_i$。  
(3) $F=j\restriction V_\Gamma$ 的最小移动序数是 $\kappa$（$\kappa<\Gamma$，$j$ 移 $\kappa$ 且固定一切小于 $\kappa$ 的序数）。语句“$\operatorname{crit}(F)=\kappa$”是纯集合语言语句，沿 $j$ 搬运为“$\operatorname{crit}(j(F))=j(\kappa)$”，即 $\operatorname{crit}(Q_1)=\kappa_1$。归纳得 $\operatorname{crit}(Q_i)=j^i(\kappa)=\kappa_i$。 $\square$

### 1.3　$Q_i$ 在 $V_\Gamma$ 内的作用到底是什么

**【已证】** 对 $x\in V_\Gamma$：
$$Q_i(j^i(x))=j^i(Q_0(x))=j^i(j(x))=j^{i+1}(x). \tag{1.2}$$
特别地，对 $\alpha\in j^i``V_\Gamma$ 写成 $\alpha=j^i(x)$，得
$$Q_i(\alpha)=j(\alpha)\qquad(\alpha\in j^i``V_\Gamma). \tag{1.3}$$
对一般 $\alpha\notin j^i``V_\Gamma$ 没有“$Q_i(\alpha)=j^{\text{某}}(\alpha)$”这样的简单公式；只能由初等性知道
$$Q_i(\alpha)=\alpha\quad(\alpha<\kappa_i),\qquad Q_i(\kappa_i)=\kappa_{i+1}. \tag{1.4}$$
(1.4) 的第一式是临界点定义，第二式由 (1.2) 取 $x=\kappa$。对 $j$ 不动点 $\alpha$（$\alpha=j(\alpha)=j^i(\alpha)$）有 $\alpha\in j^i``V_\Gamma$，由 (1.3)：
$$Q_i(\alpha)=\alpha\qquad(\forall i<\omega,\ j(\alpha)=\alpha). \tag{1.5}$$
特别地 $Q_i(\delta)=\delta$（$j(\delta)=\delta$），对一切 $i$。

### 1.4　原文两处公式的自相矛盾（文件＋章节＋原句＋更正）

**错误 1（`04_审计/FixedHeightAudit.md` §1 第 19–21 行）**：
> “在 $V_\Gamma$ 内，$Q_i$ 的作用就是 $j^{i+1}$ 的限制。因此对任意 $\alpha<\Gamma$，$Q_i(\alpha)=j^{i+1}(\alpha)$。”

这是错的。反例：$i=1,\alpha=\kappa$。由 (1.4)，$Q_1(\kappa)=\kappa$（$\kappa<\kappa_1$）；而 $j^2(\kappa)=\kappa_2\ne\kappa$。  
且该句与同一文件第 25 行自相矛盾：若 $Q_i=j^{i+1}\restriction V_\Gamma$，则 $\operatorname{crit}(Q_i)=\kappa$，第 25 行所说的“存在 $m$ 使 $\alpha<\kappa_m$ 后所有 $i\ge m$ 都固定 $\alpha$”就不成立（取 $\alpha=\kappa$ 即反例）。第 25 行的结论是对的，错的是第 19–21 行。

**更正**（可直接改写）：
> “$Q_i=j^i(F)$ 是取值迭代，$\operatorname{crit}(Q_i)=\kappa_i$；对 $x\in V_\Gamma$ 有 $Q_i(j^i(x))=j^{i+1}(x)$，对 $\alpha\in j^i``V_\Gamma$ 有 $Q_i(\alpha)=j(\alpha)$；对一般 $\alpha$ 没有 $Q_i(\alpha)=j^{i+1}(\alpha)$ 这一公式。$Q_i$ 固定所有 $\alpha<\kappa_i$，$Q_i(\kappa_i)=\kappa_{i+1}$，$Q_i(\delta)=\delta$。”

**错误 2（`04_审计/ReinhardtBridge.md` §2 第 34–38 行）**：同样的 $Q_i(\alpha)=j^{i+1}(\alpha)$。更正同上。

**错误 3（`01_主线/TestChain.md` “固定性审计注记”第 115 行）**：
> “则 $Q_i(\alpha)=j^{i+1}(\alpha)$。”

更正同上。该注记中“高次限制最终固定所有 $\alpha<\delta$”本身是对的（由 (1.4)），错在公式，以及由此得出的“第三轮的 $h>\delta$ 只有在另证 $j(h)=h$ 时才会被固定”——见 §2、§3：**$Q_i$ 的最终固定范围比 $\delta$ 大得多**。

**错误 4（`04_审计/FixedHeightAudit.md` §2 第 37 行）**：
> “同样，若 $\alpha\in[\delta,h)$ 不是 $j$ 的固定点，则 $Q_i(\alpha)$ 不会因 $i$ 足够大而稳定为 $\alpha$。”

按 (T)，这是错的：例如 $\delta+\kappa$ 不是 $j$ 不动点，但 $Q_i(\delta+\kappa)=\delta+\kappa$ 对一切 $i\ge1$ 成立。**（$j$-不动点与最终 $Q_i$-不动点是两件事。）**

---

## 2　$h$ 是否由 $\delta$ 一阶可定义

### 2.1　$\delta$ 与 $j(\delta)$

**【已证】** $j(\delta)=\delta$。因为 $\delta=\sup_{i<\omega}\kappa_i$ 且 $j$ 对可数递增序数序列连续（$j(\bigcup_i a_i)=\bigcup_i j(a_i)$ 对集合序列）：$j(\delta)=\sup_i j(\kappa_i)=\sup_i\kappa_{i+1}=\delta$。原文 `TestChain` 第 67 行已写。

### 2.2　把“合格图”与“$h$”写成一阶公式

原文定义（`AdaptiveCover` §2 第 28、30 行）：合格图是某个极限基数 $\tau$ 上 $V_\tau$ 的初等自嵌入 $q$，满足 $q(\delta)=\delta$、$\operatorname{crit}(q)<\delta$；$h$ 是使 $\{q(h):q\text{ 合格图}\}$ 无界的最小序数。

把合格图的定义写进纯集合语言（带参数 $\delta$）：
- $\mathrm{Ord}(\tau)$、$\tau$ 是“极限基数”＝“$\tau$ 是无限初始序数（不存在到更小序数的双射）且是极限序数”：一阶可表达（不需要 AC）。
- $q$ 是函数、$\operatorname{dom}(q)=V_\tau$、$\forall x\in V_\tau\ q(x)\in V_\tau$：一阶可表达（$V_\tau$ 由序数 $\tau$ 定义）。
- “$q$ 初等”＝ $\exists S\,[S\text{ 是 }(V_\tau,\in)\text{ 的满足关系 }\wedge\ \forall\phi\ \forall a\ (S(\phi,a)\leftrightarrow S(\phi,q(a)))]$。$V_\tau$ 是集合，它的满足关系在 ZF 中可由公式编码递归构造（不需要 AC），所以“$q$ 初等”是一个一阶公式，而不是需要逐公式写的外部 schema（若要严格，可写 $\exists S$ 保证存在唯一满足谓词，其余全在该结构内量词化）。这是本项唯一的技术点，但它只是集合论里对集合结构做形式化的标准事实。
- $q(\delta)=\delta$、$\operatorname{crit}(q)<\delta$：一阶（$\operatorname{crit}(q)=\min\{\alpha\in\mathrm{Ord}:q(\alpha)\ne\alpha\}$）。

于是令 $\varphi(h,\delta)$ 为下面这个纯集合语言公式：

> $h$ 是序数，且
> $$\forall\beta\ \exists\tau\ \exists q\ \bigl[\tau>\beta\ \wedge\ \tau>h\ \wedge\ \text{“}\tau\text{ 极限基数”}\ \wedge\ \text{“}q:V_\tau\to V_\tau\text{ 初等”}\ \wedge\ q(\delta)=\delta\ \wedge\ \operatorname{crit}(q)<\delta\ \wedge\ \beta<q(h)\bigr],$$
> 且任何 $h'<h$ 都不满足同样的性质。

（“$\tau>h$”保证 $h\in V_\tau$、$q(h)$ 有定义；加它不改变“无界”的意图，因为合格图在任意高处都有——原文第 28 行已给出：取任意高的 $j$ 不动极限基数 $\tau$ 限制 $j$。）

**【已证】** 只要原文 §2 已证明存在这样的 $h$，则 $h$ 由这个一阶公式在 $V$ 中**唯一**确定（最小；序数线性序）。

### 2.3　$j(h)=h$ 与 $Q_i(h)=h$

**【已证，条件：`AdaptiveCover` §2 的 $h$ 存在性归谬成立（本报告不复核）】**  
设 $h$ 满足 $\varphi(h,\delta)$，且唯一。$j$ 对纯集合语言初等，参数 $\delta$ 被送到 $j(\delta)=\delta$，所以
$$V\models\varphi(h,\delta)\quad\Longrightarrow\quad V\models\varphi(j(h),j(\delta))=\varphi(j(h),\delta).$$
唯一性给出 $j(h)=h$。

于是对任意 $i$（取 $\Gamma>h$，使 $h\in V_\Gamma$）：
$$h=j(h)\ \Rightarrow\ h=j^i(h)\ \Rightarrow\ Q_i(h)=Q_i(j^i(h))=j^i(Q_0(h))=j^i(j(h))=j^i(h)=h. \tag{2.1}$$
所以 **$Q_i(h)=h$ 对一切 $i$ 成立**，远强于“充分晚”。

**备注**：
- 即使用户/审计的前提“只保证 $<\delta$”被搁置，只要 $h<\Gamma$（$\Gamma$ 是 $j$ 不动点极限，通常取 $\Gamma>h+\omega$）且尾引理 (T) 成立，也能推出“**充分晚**的 $Q_i$ 固定 $h$”；(2.1) 是更强的结论，需要 $j(h)=h$。
- 若有人不接受把“初等自嵌入”通过满足谓词一阶化，补救是：在 $\mathsf{ZF}$ 内把 $\varphi$ 写成“存在 $(V_\tau,\in)$ 的满足谓词 $S$”的形式即可；或退而求其次，只使用 (T)（它只需要 $h<\Gamma$，不需要 $h$ 的可定义性）。两条路都足以否定第 13 轮审计的缺口。
- 若“极限基数”在作者的措辞中还有额外含义（如强极限等），只要该概念在纯集合语言中一阶可表达，上述论证不变；原文的用法（“取任意高的 $j$ 不动极限基数 $\tau$，限制 $j$”）对应的就是初始序数极限。

---

## 3　$\alpha\in[\delta,h)$ 的最终固定性——审计的核心错误

### 3.1　主定理（尾引理）

**定理 T（【已证】）** 设 $j:V\to V$ 非平凡初等，$\Gamma$ 是 $j$ 的不动点（不必是基数，只需 $j(\Gamma)=\Gamma$，且为极限序数更好），$Q_i=j^i(j\restriction V_\Gamma)$ 按 (1.1) 定义。则
$$\forall\alpha<\Gamma\ \exists N<\omega\ \forall i\ge N\quad Q_i(\alpha)=\alpha. \tag{T}$$

**证明**。令 $s=\langle Q_i:i<\omega\rangle$（由 (1.1) 与允许含 $j$ 的替代，$s$ 是集合）。由 (1.1)，$Q_{i+1}=j(Q_i)$，而 $j$ 固定自然数（$\operatorname{crit}(j)=\kappa>\omega$），所以
$$j(s)(i)=j(s(i))=j(Q_i)=Q_{i+1}\qquad(i<\omega). \tag{3.1}$$
即 $j(s)$ 是 $s$ 的尾序列 $\langle Q_{i+1}\rangle$。

对 $i<\omega$、$\beta<\Gamma$ 定义
$$P(\beta,s)\ :\equiv\ \forall N<\omega\ \exists i<\omega\ \bigl(i\ge N\ \wedge\ Q_i(\beta)\ne\beta\bigr). \tag{3.2}$$
（这是纯集合语言公式：$s$ 是集合参数，$Q_i=s(i)$、$Q_i(\beta)$ 是集合论中的求值。）注意 $P$ 对 $s$ 与它的尾序列**等价**：
$$P(\beta,\langle Q_{i+1}\rangle)\iff P(\beta,\langle Q_i\rangle), \tag{3.3}$$
因为“无穷多个 $i$ 使 $Q_{i+1}(\beta)\ne\beta$”与“无穷多个 $i$ 使 $Q_i(\beta)\ne\beta$”等价（$\omega$ 去掉一个点不改变无穷性；形式上用 $\forall N\exists i\ge N$ 直接验证）。

反设存在 $\alpha<\Gamma$ 使 $P(\alpha,s)$。取最小的这样的 $\alpha$。语句
$$C(\alpha,s,\Gamma):\equiv\ \alpha\text{ 是满足 }P(\beta,s)\text{ 的最小序数且 }\alpha<\Gamma$$
是纯集合语言语句，参数 $\alpha,s,\Gamma$。沿 $j$ 搬运得 $C(j(\alpha),j(s),j(\Gamma))$。由于 $j(\Gamma)=\Gamma$、$j(s)$ 是尾序列（3.1）、$P$ 对尾不变（3.3），这就是 $C(j(\alpha),s,\Gamma)$。于是 $j(\alpha)$ 也满足 $P(\cdot,s)$ 且是最小的，故 $j(\alpha)=\alpha$。

既然 $j(\alpha)=\alpha$，则 $j^i(\alpha)=\alpha$ 对所有 $i$。由（1.2）取 $x=\alpha$：
$$Q_i(\alpha)=Q_i(j^i(\alpha))=j^i(j(\alpha))=j^i(\alpha)=\alpha,$$
与 $P(\alpha,s)$ 矛盾。故不存在这样的 $\alpha$；即每个 $\alpha<\Gamma$ 只被有限多个 $Q_i$ 移动，等价于 (T)。$\square$

**注（为什么这正是 `TestChain` §2 的论证）**：`TestChain` §2 处理 $t:V_\kappa\to V_\kappa$ 的图列 $s_i=t^i(t)$（同样是值像迭代：$\operatorname{crit}(s_i)=t^i(\operatorname{crit}(t))$），用“最小反例被 $t$ 固定、再从第 0 项固定推出所有项固定”的论证得到 $\kappa=\bigcup_N\bigcap_{i\ge N}\operatorname{Fix}(s_i)$。上面把 $t$ 换成类嵌入 $j$、把 $s_i$ 换成 $Q_i=j^i(F)$，字句一一对应；唯一区别是 $j$ 的初等性用在以集合 $s=\langle Q_i\rangle$ 为参数的公式上，这完全合法（$s$ 是 $\mathsf{ZF}(j)$ 中由替代得到的集合，初等性对纯语言公式与任意集合参数成立）。

### 3.2　由此得到的全部“固定性”事实

**(a) $Q_i$ 最终固定所有 $\alpha<\Gamma$。** 由 (T)；特别地，对任何取好的 $\Gamma>h+\omega$，**所有 $\alpha<h$ 都被最终固定**。这是原文 `TestChain` §5 第 91 行与 `AdaptiveCover` §3 第 59 行所用的事实，现已有完整证明。

**(b) 不存在 $\exists N\forall\alpha<h\forall i\ge N$ 的统一界。** 对固定 $i$，$Q_i(\kappa_i)=\kappa_{i+1}\ne\kappa_i$（(1.4)），所以给定任何 $N$，取 $i\ge N$ 就有 $\alpha=\kappa_i<h$（因 $\kappa_i<\delta<h$）被 $Q_i$ 移动。因此 (T) 的量词次序 $\forall\alpha\exists N$ 不能换成 $\exists N\forall\alpha$。**原文实际用到的只是有限多个 $\alpha$ 的最大 $N$，以及可数完备超滤子的尾交**（见 §3.3），不需要统一界。

**(c) $Q_i$-最终固定 $\ne$ $j$-固定。** 若 $j(\alpha)=\alpha$，由 (1.5) $Q_i(\alpha)=\alpha$（所有 $i$）。反之不成立：取 $\beta=\delta+\kappa$。因为 $h$ 封闭（`AdaptiveCover` 第 32 行）蕴含 $h$ 是初始序数（基数），故 $\delta+1\le\delta+\kappa<h$；而
$$j(\delta+\kappa)=\delta+\kappa_1>\delta+\kappa,$$
所以 $\beta$ 是 $j$ 的移动点；但 $Q_i$ 固定 $\delta$（所有 $i$）并固定 $\kappa$（当 $\kappa<\kappa_i$，即 $i\ge1$），所以 $Q_i(\delta+\kappa)=\delta+\kappa$ 对所有 $i\ge1$。于是
$$\operatorname{Fix}(j)\cap[\delta,h)\ \subsetneq\ [\delta,h)\cap\{\alpha:Q_i(\alpha)=\alpha\ \text{对充分大 }i\}.$$
这直接否定了 `FixedHeightAudit` §2 第 37 行的那句“若 $\alpha$ 不是 $j$ 固定点则 $Q_i(\alpha)$ 不稳定”。

**(d) 如果硬要读法 B（$Q_i=j^{i+1}\restriction V_\Gamma$）**，则 $\alpha=\kappa$ 是永不被固定的反例（$Q_i(\kappa)=\kappa_{i+1}$）。这恰好说明：**审计的错误公式本身会给出一个假反例；错的是读法，不是原定理。** 在正确读法 A 下不存在这种反例。

### 3.3　原文真正需要的固定性形式（逐条对应）

`AdaptiveCover` §3 的证明想用 $Q_i\restriction V_h$ 作为 $Z$ 中的候选 $t$，它需要的不是一句含糊的“$Q_i$ 固定 $h$ 以下全部”，而是下列三类；均可由 (T) 或 (1.4)/(1.5) 给出：

- **（F1）有限多个给定序数的同时固定。** 例如 $B\subset h$ 有限、$\delta,\gamma$、$R$、有限标记 $a$ 等。由 (T) 对每个 $\alpha\in B$ 取 $N_\alpha$，再取 $N=\max_{B}N_\alpha$；取 $i\ge N$（另加 $\kappa_i>\gamma$，$\kappa_i<\delta$ 自动）即有 $Q_i$ 同时固定它们。`AdaptiveCover` §3 第 59 行“最终固定每个给定序数”的“给定”只需按此理解；**不需要**哪些序数 $<j$ 固定点，更不需要 $<\delta$。
- **（F2）“每个可数完备 $E_l$ 包含一个不动点集的尾交”。** 这是 `AdaptiveCover` 第 59 行原句。证明如下（不需要 $E_l$ 主，见 §3.7）：令 $E_l$ 是 $\omega$-完备超滤子（由 $\operatorname{crit}(e_l)>\omega$ 推出，原文用 $E_l$ 可数完备），$F_i:=\{\alpha<h:Q_i(\alpha)=\alpha\}$，$A_N:=\bigcap_{i\ge N}F_i$。由 (T) 对每个 $\alpha<h$ 存在 $N_\alpha$，故
  $$h=\bigcup_{N<\omega}A_N .$$
  若所有 $A_N\notin E_l$，则所有 $h\setminus A_N\in E_l$（超滤子），由可数完备性
  $$E_l\ni\bigcap_{N<\omega}(h\setminus A_N)=h\setminus\bigcup_N A_N=\varnothing,$$
  矛盾。故某个 $A_N\in E_l$。对任意 $i\ge N$，$A_N\subseteq F_i$，由向上封闭性 $F_i\in E_l$。有限个 $l\le n$ 取 $N$ 的最大值即可。最后取 $i\ge N$ 满足 (F1) 与 $\kappa_i>\gamma$，便有 $Q_i\restriction V_h$：$V_h\to V_h$ 初等、固定 $\delta$ 与 $B$、$\operatorname{crit}=\kappa_i\in(\gamma,\delta)$、且 $F_{Q_i}\in E_0,\ldots,E_n$，即 $Q_i\restriction V_h\in Z$。**$Z$ 非空。**
  这也说明：审计说“尾巴论证不能推出”是没有根据的；原文第 59 行“每个可数完备 $E_l$ 包含一个不动点集的尾交”正是上面的论证。
- **（F3）秩层族 $X_\alpha$ 的逐点固定。** 如 `FixedRanks` §6 第 146 行“取固定 $\alpha,h$ 的一张 $Q_i$。由秩保护，它固定 $X_\alpha$ 并逐点固定其中每个对象”，`AtomOracle` 第 47–49 行、`CofinalityMerge` 第 27 行同型。它需要的是：$Q_i$ 固定序数 $\alpha,h$（由 (T) 取 $i$ 足够大即可），然后使用上游引理 3 的**比较秩保护**把“固定秩 $\alpha$”升到“固定整个秩层并对其中每个对象逐点固定”。这一步不是 $Q_i$ 的固定性缺口；只要 $\alpha<\Gamma$，尾引理就提供 $\alpha$ 的固定。

**不需要**的形式：任意 $V_h$ 中**集合**的逐点固定（原文从未声明需要 $V_\xi$ 的逐点固定；`BoundedProfiles` 第 11 行甚至明说“不能假设它逐点固定 $V_\xi$”）；任意 $V_h$ 中可数序列的逐项固定；统一界 $\exists N\forall\alpha$。因此审计把“$\operatorname{Fix}(Q_i)\cap h$ 在 $E_l$ 中测度一”与“$\operatorname{Fix}(Q_i)\supseteq$ 尾段”混在一起谈，容易造成误解：**真正被使用的是 (F1)+(F2)：有限多个点 + 可数完备超滤子中的尾交；这两条都被 (T) 证明。** 而“$\exists N\forall i\ge N\forall \alpha<h\ Q_i(\alpha)=\alpha$”是假的（见 (b)），但原文并没有用它。

### 3.4　另一种错误的“修复条件”

`FixedHeightAudit` §3 第 48–54 行：
> “若把高度改为一个满足 $j(h)=h$ 的固定点，则 $Q_i(h)=h$。并且对每个 $\alpha<h$，只要 $\alpha<\delta$ 就最终固定。要得到‘所有 $\alpha<h$ 最终固定’，还需 $h\le\delta$ 或 $[\delta,h)\subseteq\operatorname{Fix}(j)$，而第三轮要求 $h>\delta$，所以后一条件必须单独证明。”

- 第一句对（且更强的 (2.1) 表明原本的 $h$ 就已经满足）。
- 第二句“只要 $\alpha<\delta$ 就最终固定”对，但**不是全部**。
- 第三句错：由 (T)，所有 $\alpha<\Gamma$（含 $[\delta,h)$）都最终固定，**不需要** $[\delta,h)\subseteq\operatorname{Fix}(j)$，也不需要 $h\le\delta$。反例校正见 §3.2(c)：$\delta+\kappa\notin\operatorname{Fix}(j)$ 但仍最终 $Q_i$-固定。
- “另一种修复：为每个要固定的 $\alpha$ 选临界点大于 $\alpha$ 的高处自嵌入”（第 56 行）与“把参数限制在 $V_\delta$”（第 58 行）在这个问题上都不必做；原 $Q_i$ 已经够用。

### 3.5　对 `FixedHeightAudit` §4 四条受影响结论的判定

原审计说“在修复前以下不能作为已完成推导”：

1. `TestChain` §5 的“每个有限初段都有见证”。**可以恢复**（由 (T)＝就 §5 第 91 行的尾列论证补上细节；$h$ 不需要是 $j$ 固定点）。✔
2. `AdaptiveCover` §3 的可移动性引理。**可以恢复**：其证明只需要 $Z\ne\varnothing$ 与最小临界点（原文第 59–65 行的其余部分不变），而 $Z\ne\varnothing$ 由 (F2)+(F1) 得到。✔
3. `FixedRanks`/`CofinalityMerge`/`UniversalTrace` 中依赖逐点固定 $V_h$ 输入的计数。**就本缺口可以恢复**：它们实际需要的是 (F1)（有限序数标记）和 (F3)（秩保护），其所需的 $\alpha$ 取在 $\Gamma$ 之下即可；不是“逐点固定所有 $V_h$ 元素”。✔（对个别行仍须作措辞上的归位，见表 4.1。）
4. `AdaptiveCover` §2 的最小高度本身仍可能成立。**不是本报告结论**；本报告只复核 $Q_i$ 固定性与 $h$ 的可定义性，不重新证明 §2 的 $h$ 存在性归谬。

### 3.6　为什么这不是“用更强假设掩盖问题”

尾引理 (T) **没有**使用选择公理、没有使用 AC 下的超滤子定理、没有增加新假设；它只用了：
- $Q_i$ 的取值迭代定义、$j(Q_i)=Q_{i+1}$；
- $j$ 对纯集合语言初等（这是 $\mathsf{ZF}(j)$ 的既有设定）；
- $j$ 固定 $\omega$（$\kappa$ 无限）与 $j(\Gamma)=\Gamma$；
- $s=\langle Q_i\rangle$ 是集合（允许含 $j$ 的替代）。
因此它是原文自身框架内的定理。换言之，**第 13 轮审计把“$\operatorname{crit}$ 序列趋近 $\delta$ 只能覆盖 $<\delta$”当成了 $Q_i$ 的全部，而忽略了 $Q_i$ 的序列本身在 $j$ 下是尾不变的，于是最小反例论证给了远强于 $\delta$ 的结论。**

### 3.7　旁注：不要使用 “$e(h)=e``h$ / $E_n$ 是主超滤子” 这类断言

这条与 $Q_i$ 无直接关系，但影响一些对原文的“加强/反例”：
- 对初等 $e$ 且 $\operatorname{crit}(e)\le h$，一般有 $e(h)\ne e``h$：例如 $e=j,h=\kappa$ 时 $j(\kappa)=\kappa_1\ne\kappa=j``\kappa$。所以“$E_n=\{A\subseteq h:b_n\in e(A)\}$ 是集中于某点 $c_n$ 的主超滤子”并不能由 $e(h)=e``h$ 推出；$E_n$ 完全可以是**非主**的 $\omega$-完备超滤子。
- 因此 §3.3(F2) 我特意**没有**用主性；只用 $E_l$ 的可数完备性。若工作笔记（如 `work/03_repair_direction2.md` §1.6 C1–C5）用“$e(h)=e``h$”断言主性并推出 $c_n\ge\delta$ 之类结论，应单独复核，不能作为本项证据。相应地，那篇据此提出的 `AdaptiveCover` §2 的“$s(a)<h$ 矛盾”也站不住（因为 $e(h)\ne e``h$ 一般）。
- 本报告的所有结论（(1.2)–(1.5)、(2.1)、T、(F2)）均不依赖 $E_n$ 是否主。

---

## 4　“$Q_i$ 固定 $h$ 及所有 $h$ 以下序数”的使用位置清单与更正

### 4.1　判定口径

- **✔ 已证**：按正确读法 $Q_i=j^i(F)$ 与尾引理 (T)（或 (1.4)/(1.5)），原文所需结论成立，**不需要** $j(h)=h$（若用到 $h$ 的全体 $i$ 固定，则用 §2.3 的 $j(h)=h$）。
- **△ 需改写措辞**：结论对，但原文的证明句子/公式要更正（多为把 $Q_i(\alpha)=j^{i+1}(\alpha)$ 改成 $Q_i(j^i(x))=j^{i+1}(x)$，或说明 $\Gamma$ 要取在所用参数之上）。
- **✘ 不成立**：按正确读法直接错。

### 4.2　直接出现 $Q_i$ 的位置

| # | 位置（文件:行） | 原文关键句（节选） | 所需固定性形式 | 判定 | 更正/依据 |
|---|---|---|---|---|---|
| 1 | `01_主线/TestChain.md`:91 | “取 $j$ 固定的极限高度 $\Gamma>h+\omega$，令 $Q_i=\cdots$。沿 $j$ 搬运整列得到尾列，最小反例论证同第 2 节，故充分晚的 $Q_i$ 固定 $h$……每个 $h$ 以下的序数最终都被固定。” | 尾列 + (T) | ✔（原句正确） | 正是定理 T；不需要 $j(h)=h$。建议注一句“$j(Q_i)=Q_{i+1}$，$j(s)$ 为 $s$ 的尾列”即可补全引用。 |
| 2 | `01_主线/TestChain.md`:105 | “充分晚的 $Q_i$ 固定所有参数和 $h$，临界点超过该低参数的秩及 $\operatorname{otp}(B)$，因而逐点固定 $B$。” | 有限序数参数 (F1) + $V_\delta$ 参数 | △ | 结论对；证明理由要分清：$V_\delta$ 参数 $x$ 用 $\kappa_i>\operatorname{rank}(x)$（$Q_i\restriction V_{\kappa_i}=\mathrm{id}$），**不是**用“临界点超过参数的秩”推固定 $\alpha\ge\delta$ 的序数；后者由 (T) 给出。 |
| 3 | `01_主线/TestChain.md`:107 | “充分晚的 $Q_i$ 移动每个 $\kappa_m$（$m\ge i$）。” | (1.2) | ✔ | $Q_i(\kappa_m)=j^{i+1}(\kappa_{m-i})=\kappa_{m+1}$（$m\ge i$）。 |
| 4 | `01_主线/TestChain.md`:115（注记） | “则 $Q_i(\alpha)=j^{i+1}(\alpha)$。” | — | ✘ | 改为 §1.4 的更正；注记中“只有另证 $j(h)=h$”一句也删改。 |
| 5 | `01_主线/AdaptiveCover.md`:59 | “$Q_i=j^i(j\restriction V_\Gamma)$ 最终固定每个给定序数……对 $h$ 以下各点最终固定，故每个可数完备 $E_l$ 包含一个不动点集的尾交。” | (F1)+(F2) | ✔（结论） | 由 (T)+(§3.3) 证明。可在原处补“因为 $j(Q_i)=Q_{i+1}$，尾列论证对 $Q_i$ 适用”。 |
| 6 | `01_主线/AdaptiveCover.md`:108（注记） | “对 $Q_i=\cdots$，临界点趋近 $\delta$ 只保证临界点以下的序数最终固定。” | — | ✘ | 与 (T) 矛盾；注记应改写（见 §4.5）。 |
| 7 | `01_主线/FixedRanks.md`:30 | “由第二轮 §§2、5，$Q_i=\cdots$ 最终固定每个给定序数，临界点趋于 $\delta$。选一项固定全部有限标记和 $R,h,\delta$。” | (F1) | △ | 结论对；但“每个给定序数”应为“每个 $\alpha<\Gamma$”（(T)）；并且引用 §2 不准确（§2 是单图尾列；这里是同一论证对类嵌入 $j$ 的应用）。需先取 $\Gamma>$ 全部有限标记与 $R,h$。 |
| 8 | `01_主线/FixedRanks.md`:115（定理 K 证明） | “再取更高的 $j$ 不动极限 $\Gamma$，选一张 $Q_s$ 固定 $\tau$、定义参数及 $h,\delta,\alpha,i$。” | (F1) | △ | 取 $\Gamma$ 在 $\tau,\alpha$ 之上，由 (T) 即可同时固定；原文“固定每个给定序数”的解释同 #7。 |
| 9 | `01_主线/FixedRanks.md`:146 | “取固定 $\alpha,h$ 的一张 $Q_i$。由秩保护，它固定 $X_\alpha$ 并逐点固定其中每个对象。” | (F1)+秩保护 | ✔ | 取 $\Gamma>\alpha,h$，由 (T)；之后用引理 3 的比较秩保护（原文引用）。 |
| 10 | `01_主线/LimitOrder.md`:61–65 | “取 $Q_i=\cdots$，从某个 $i_0$ 起所有 $Q_i$ 固定 $h,\delta$。对 $\xi<\Gamma$ 定义 $N(\xi)=\min\{s\ge i_0:\forall i\ge s\ Q_i(\xi)=\xi\}$。存在性由尾列论证。” | (T) | ✔ | 由 (T) 对每个 $\xi<\Gamma$ 存在 $N(\xi)$；$h$ 的固定用 (T)（或 $j(h)=h$ 得到 $i_0=0$）；δ 由 (1.5)。原文“尾列论证”正是 T 的证明。 |
| 11 | `01_主线/LimitOrder.md`:77 | “若有自然数上界，则某一张 $Q_i$ 固定所有 $u_n$，从而固定所有 $E_n$。” | (T)+(F3) | △ | 与 #10 同；需 $\Gamma$ 取在所用 $u_0$ 等之上。 |
| 12 | `01_主线/RightMap.md`:42 | “后一不等式使用高处的 $Q_i$ 固定枚举。” | 有限参数/集合定义 | △ | 对给定的 $A,B,h,\delta,R$ 取 $\Gamma$ 在其上；由 (T) 固定参数，由初等性固定由参数定义的集合 $\widehat C_B(A)$ 与枚举，再按原文的枚举长度论证。 |
| 13 | `01_主线/RightMap.md`:105 | “照第五轮定理 M 取足够高的 $Q_i$，固定 $u_0,h,\delta$ 并逐点固定 $A$。” | (F1)+定义 | △ | 取 $\Gamma>u_0$；由 (T) 固定 $u_0$、有限参数与 $h,\delta$；$A$ 由固定参数和 $V_\delta$ 参数定义，固定 $A$ 后用其递增枚举与 $\operatorname{otp}(A)<\delta<\kappa_i$ 得逐点。 |
| 14 | `01_主线/RightMap.md`:120 | “否则同一张高处图固定全部 $z_i$……” | 间接（定理 M） | △ | 同上；具体用到 $N(z_i)$ 结构，需按 LimitOrder 的 $N$ 论证核对，不在本报告的固定性缺口内。 |
| 15 | `02_覆盖与正规理想分支/AtomOracle.md`:47–49 | “按第五轮第 6 节取……固定 $h,u$ 的 $Q_i$……由比较秩保护，$Q_i$ 固定 $X_u$ 并逐点固定其中每个超滤子。” | (F1)+秩保护 | ✔ | 取 $\Gamma>u,h$，由 (T) 固定 $u,h$；其余引用秩保护。 |
| 16 | `02_覆盖与正规理想分支/BoundedProfiles.md`:11 | “选取一张足够高的 $Q_i$ 固定 $h,u,\xi$。它逐点固定 $X_u$，但临界点不能预设超过 $\xi$，所以不能假设它逐点固定 $V_\xi$。” | (F1) | ✔ | 由 (T) 可同时固定 $h,u,\xi$（即使 $\xi>\kappa_i$，因为 (T) 是尾引理而不是临界点比较）；“不能假设逐点固定 $V_\xi$”仍对，而且原文也不需要。 |
| 17 | `02_覆盖与正规理想分支/BoundedProfiles.md`:21 | “这里仅用 $Q_i$ 通过引理 AT 保证固定秩层的幂集不能映满 $\delta$。” | 引理 AT | ✔（若 AT 成立） | AT 的固定性由 #15。 |
| 18 | `02_覆盖与正规理想分支/CofinalityMerge.md`:27 | “给定任意 $b<\delta$，可选一张足够高的 $Q_i$，临界点在 $(b,\delta)$，同时固定 $W_z$ 和 $X_u$ 这两个集合并逐点固定其成员。” | (F1)+秩保护 | ✔ | 取 $\Gamma$ 在 $u,y$、定义参数、反射高度之上，由 (T) 固定它们；$W_z,X_u$ 由固定参数定义（初等性）→ 集合固定；逐点固定用引理 G 与秩保护。 |
| 19 | `02_覆盖与正规理想分支/FixedTests.md`:11 | “充分晚的 $Q_i$ 固定 $R,a,\delta,h$，临界点趋于 $\delta$。” | (F1) | △ | 取 $\Gamma$ 在 $R,a$ 之上；由 (T) 成立。注意 $R$、$a$ 是任意序数，不是 $<\delta$。 |
| 20 | `02_覆盖与正规理想分支/FixedTests.md`:39 | “所有充分晚的 $Q_i$ 都固定 $C_b$ 并逐点固定其所有成员。” | (F1)+定义 | ✔ | $C_b$ 由 $b=(R,a,\gamma),h,\delta$ 定义；固定这些参数后用初等性固定 $C_b$；对 $R_0\in C_b$，$Q_i\restriction V_R$ 是定义 $C_b$ 所量化的合格图之一（需 $\kappa_i>\gamma$），故 $R_0$ 固定。 |
| 21 | `02_覆盖与正规理想分支/FixedTests.md`:41 | “共同的逐点固定图”的定义中用“临界点超过 $\sigma$ 的一张 $Q_i$ 同时固定……” | (F1) | ✔ | 由 (T) 取 $i$ 足够大即可。 |
| 22 | `02_覆盖与正规理想分支/MovingCells.md`:13 | “由第二轮 $Q_i$ 尾列，充分晚的 $Q_i$ 固定 $R$ 及上述有限序数参数，临界点超过 $\gamma$。” | (F1) | △ | 取 $\Gamma$ 在 $R,\chi,\beta$（及定义参数）之上；由 (T)。 |
| 23 | `02_覆盖与正规理想分支/TraceIdeal.md`:71 | “取充分晚的 $Q_i$，临界点严格超过 $\beta$ 和低参数的秩，并固定反射高度、全部有限序数参数。” | (F1) | △ | 反射高度取 $\Gamma$ 之上；有限序数参数由 (T)；低参数的秩 $<\delta$ 用 $\kappa_i$ 超过它。 |
| 24 | `02_覆盖与正规理想分支/UniversalTrace.md`:61 | “……可与有限多个 $C_i$ 共用足够晚的 $Q_j$。” | (F1)+定义 | ✔ | 由 (T)+#20 的逐点固定论证。 |
| 25 | `02_覆盖与正规理想分支/SeparatorLimits.md`:72 | “它具有共同的逐点固定图，只需把 $\eta$ 也标记。” | (F1)+定义 | ✔ | 取 $\Gamma>\eta$ 与表参数；由 (T)+FixedTests。 |
| 26 | `02_覆盖与正规理想分支/TraceAtoms.md`:9 | “取充分高的 $j$ 不动极限 $\Gamma$，令 $q=j^i(j\restriction V_\Gamma)$，其临界点是 $\kappa_i$。” | (1.4) | ✔ | 与 $Q_i$ 读法一致；该处只需 $\nu<\kappa_i$ 时 $q$ 固定 $P(\nu)$ 及其元素，由 (1.4) 成立。 |
| 27 | `04_审计/FixedHeightAudit.md`:19–25,35–37,48–58,62–89 | 见 §1.4、§3.4 | — | ✘（多处） | 更正见 §1.4、§3.4、§4.5。 |
| 28 | `04_审计/ReinhardtBridge.md`:34–44 | 同 §1.4 的公式 | — | ✘ | 更正见 §1.4。 |
| 29 | `04_审计/ReinhardtBridge.md`:50 | “第三轮随后需要用高次限制 $Q_i$ 同时固定 $h$、反射高度和 $V_h$ 内的低参数……由于 $h>\delta$，这个固定步骤不能从临界点趋近 $\delta$ 自动推出。” | — | ✘ | 由 (T)（对 $h$ 用 §2.3：(2.1)），不需要 $h\le\delta$。 |
| 30 | `README.md`:10–11、`STATUS.md`:29–33、`HANDOFF.md`:19–29、`HANDOFF.md`:49、`HANDOFF.md`:64 | “只保证最终固定临界点序列以下的序数”“$Q_i(h)=h$ 尚未证明” | — | ✘ | 需按 §4.5 改写。 |

> 说明：`work/04_dependency.md` 等团队内部文件也有依赖判定；本表只列原文（`01_主线`、`02_…`、`04_审计`、顶层文档）的位置。

### 4.3　“间接使用”的波及判定

- **只依赖“$Q_i$ 固定 $h$”** 的步骤（如 `AdaptiveCover` §3 的 $Z$、`TestChain` §5 的见证、`LimitOrder` 的 $N$）——由 (T) 全（$h<Γ$ 的最终固定）或 §2.3（所有 $i$）；✔。
- **只依赖“有限个序数被固定”的步骤**（`FixedRanks`、`FixedTests`、`AtomOracle`、`CofinalityMerge`、`MovingCells`、`TraceIdeal`）——由 (T) 取共同 $N$；✔（需把 $\Gamma$ 提到该有限参数之上；原文都写“充分高”，应补成显式要求）。
- **依赖“秩层逐点固定”的步骤**（`FixedRanks` §6、`AtomOracle` AT、`CofinalityMerge` §2 的 $W_z,X_u$）——由 (F1) 固定秩 $\alpha$ + 上游引理 3 的秩保护；✔，不涉及“集合级 $V_h$ 逐点固定”。
- **依赖“集合定义固定”的步骤**（`FixedTests` $C_b$、`RightMap` 的 $C_B$、`SeparatorLimits` 的 $Y$）——由 $(F1)$ 固定参数 + 初等性固定定义出的集合；✔。
- **真正不能从本项挽救的**（与本缺口无关）：`AdaptiveCover` §2 的 $h$ 存在性论证本身、`E_n` 是否主（不要用）、反射高度是否可被 $Q_i$ 固定前是否已选在 $\Gamma$ 之下等。它们需要在各自文档里另外核对；不能拿本报告的 (T) 自动盖章。

### 4.4　对“审计结论：哪些不能用”的最终回答

| 审计原话（`FixedHeightAudit` §4） | 本报告判定 |
|---|---|
| “`TestChain` §5 中‘每个有限初段都有见证’的证明不能作为已完成推导。” | **不成立**：由 (T)+(F2) 恢复；见 §4.2 #1、#2。 |
| “`AdaptiveCover` §3 的可移动性引理不能作为已完成推导。” | **不成立**：$Z\ne\varnothing$ 由 (T)+(F1)+(F2) 给出，其余证明照旧；见 §3.3。 |
| “`FixedRanks`、`CofinalityMerge`、`UniversalTrace` 中依赖逐点固定 $V_h$ 输入的计数不能作为已完成推导。” | **就本缺口不成立**：这些位置真正需要的是 (F1)+(F3)（有限序数 + 秩保护），不要求 $V_h$ 集合逐点固定；见 §4.2 #7–#21、#24–#25。**但**若原文另外要求“$V_h$ 任意元素”，那属于独立问题，不在本报告证明范围。 |
| “第三轮的最小无界高度本身仍可能成立，但不能替代‘同一高次限制最终固定 $h$’。” | 前半“可能成立”非本报告复核；后半**不成立**：(T) 已给出它，且 (2.1) 强到所有 $i$。 |

### 4.5　建议替换文本（不改动原文；供 lead 采用）

1. `04_审计/FixedHeightAudit.md` §1 第 19–25 行：
   > “$Q_i=j^i(F)$（$F=j\restriction V_\Gamma$）是取值迭代；它把 $V_\Gamma$ 初等地映到自身，$\operatorname{crit}(Q_i)=\kappa_i$，且对 $x\in V_\Gamma$ 有 $Q_i(j^i(x))=j^{i+1}(x)$。$Q_i$ 固定所有 $\alpha<\kappa_i$，$Q_i(\delta)=\delta$。**（订正：原来的 $Q_i(\alpha)=j^{i+1}(\alpha)$ 不成立。）** 进一步，令 $s=\langle Q_i\rangle$，则 $j(s)$ 是 $s$ 的尾序列；最小反例论证给出：对每个 $\alpha<\Gamma$ 都存在 $N$ 使所有 $i\ge N$ 满足 $Q_i(\alpha)=\alpha$（见 `work/01_Qi_audit.md` 定理 T）。因此 $Q_i$ 并非只保证 $\alpha<\delta$ 的最终固定。”

2. `04_审计/FixedHeightAudit.md` §2 第 29–37 行：
   > 删去“$Q_i(h)=j^{i+1}(h)$ 没有理由等于 $h$”与“若 $\alpha\in[\delta,h)$ 不是 $j$ 固定点，则 $Q_i(\alpha)$ 不会稳定为 $\alpha$”。改为：“$Q_i$ 对 $\alpha< h$ 最终固定（定理 T）；若 $h$ 是 $j$ 不动点，则 $Q_i(h)=h$ 对一切 $i$。$Q_i$ 固定与 $j$ 固定不同，例如 $\delta+\kappa$ 被 $j$ 移动却被所有 $i\ge1$ 的 $Q_i$ 固定。”

3. `04_审计/FixedHeightAudit.md` §3 第 48–58 行：
   > 改为：“不必把 $h$ 换成固定点；原 $h$ 已可证 $j(h)=h$（若 §2 存在性成立），且无论 $h$ 是否 $j$ 固定，(T) 已给出所有 $\alpha< h$ 的最终固定。$[\delta,h)\subseteq\operatorname{Fix}(j)$ 不是必要假设。”

4. `04_审计/FixedHeightAudit.md` §4 的四条与 §5、§6：
   > 标题改为“§4 说明（已撤回）”；注明本缺口经 `work/01_Qi_audit.md` 复核不成立，四条可恢复；§6 的“把 $h$ 换成更大固定点”的讨论保留为技术备注但注明原 $h$ 已经是固定点，故不必要。

5. `01_主线/TestChain.md` 末尾注记（第 109–116 行）：
   > 整段替换为：“$Q_i=j^i(j\restriction V_\Gamma)$ 是取值迭代，$\operatorname{crit}(Q_i)=\kappa_i$；$j(Q_i)=Q_{i+1}$ 使尾列论证适用，从而对任意 $\alpha<\Gamma$ 有最终 $Q_i(\alpha)=\alpha$。因此 §5 的‘充分晚的 $Q_i$ 固定 $h$’与‘$h$ 以下序数最终固定’成立（取 $\Gamma>h+\omega$）；原文关于 $Q_i(\alpha)=j^{i+1}(\alpha)$ 的公式是错的，已由 `work/01_Qi_audit.md` 订正。”

6. `04_审计/ReinhardtBridge.md` §2：
   > 同 1–2 的更正；“$Q_i$ 只能固定 $<\delta$”改为“由尾引理，$Q_i$ 最终固定 $<\Gamma$”。

7. 顶层文档（`README.md` 第十三轮第 2–4 条、`STATUS.md` §2、`HANDOFF.md`）：
   > “项目使用 $Q_i=j^i(j\restriction V_\Gamma)$。经 `work/01_Qi_audit.md` 复核：正确读法为取值迭代，满足 $\operatorname{crit}(Q_i)=\kappa_i$；尾引理给出对每个 $\alpha<\Gamma$ 最终 $Q_i(\alpha)=\alpha$。因此第 13 轮提出的‘$Q_i$ 只保证 $<\delta$、$Q_i(h)=h$ 未证’的固定性缺口不成立；原 $Q_i$ 的 $h$ 可由 $\delta$ 一阶定义推出 $j(h)=h$、$Q_i(h)=h$（所有 $i$）。需要更正的只是审计中的错误公式 $Q_i(\alpha)=j^{i+1}(\alpha)$ 及其错误推论。”

### 4.6　本报告**没有**证明的事（重述）

- 未重证 `AdaptiveCover` §2 的 $h$ 存在性归谬（那是 `h` 有定义的源头；本报告用它作为条件）。
- 未处理各分支剩下的、与 $Q_i$ 固定性无关的开缺口（`STATUS.md` 第 3 节列出的正规理想/共尾度/测度原子分支等）。
- 未证明 $\mathsf{ZF}(j)$ 不一致；本报告只是否定了第 13 轮审计中这条具体缺口，并纠正三处错误公式。

---

## 5　一页证据索引（供 lead 抽查）

- $Q_i$ 读法：`01_主线/TestChain.md`:91（“沿 $j$ 搬运整列得到尾列”）、`:67`（$j(\delta)=\delta$）；`01_主线/AdaptiveCover.md`:59；`04_审计/FixedHeightAudit.md`:19–25。
- 错误公式与反例：`04_审计/FixedHeightAudit.md`:19–21（错）对比 `:25`（对）；反例 $Q_1(\kappa)=\kappa\ne j^2(\kappa)$ 出自 (1.4)；错公式另见 `04_审计/ReinhardtBridge.md`:36、`01_主线/TestChain.md`:115。
- $h$ 定义：`01_主线/AdaptiveCover.md`:28–30；$h$ 存在性归谬：`:30`；封闭性：`:32`。
- 尾交论证原文：`01_主线/AdaptiveCover.md`:59；`01_主线/TestChain.md`:41（§2 的尾交），`:91`（§5 的“同第 2 节”）。
- 有限测试/可移动性依赖：`01_主线/AdaptiveCover.md`:44–65；`01_主线/FixedRanks.md`:30、115、146；`01_主线/LimitOrder.md`:61–77；`02_覆盖与正规理想分支/FixedTests.md`:11、39、41；`02_覆盖与正规理想分支/AtomOracle.md`:47–49；`02_覆盖与正规理想分支/CofinalityMerge.md`:27。
- 审计“缺口”宣告：`04_审计/FixedHeightAudit.md`:29–44、62–77；`04_审计/ReinhardtBridge.md`:44–50；`STATUS.md`:28–41；`HANDOFF.md`:17–31、59–64。

---

**最终一句话**：按 $Q_i$ 的**正确**（取值迭代）读法，尾引理 (T) 证明 $Q_i$ 最终固定所有 $\alpha<\Gamma$，从而第 13 轮审计赖以立论的“只保证 $<\delta$”是错的，`FixedHeightAudit` §1 的公式 $Q_i(\alpha)=j^{i+1}(\alpha)$ 以及由它导出的 $Q_i(h)=h$ 未证、$[\delta,h)$ 必须 $j$-固定的说法均须撤回；$h$ 由 $\delta$ 一阶可定义给出 $j(h)=h$、$Q_i(h)=h$（所有 $i$），原第 3–12 轮经由 $Q_i$ 的固定性论证可在本缺口意义上恢复。此报告不涉及其它独立缺口，也不声称 $\mathsf{ZF}(j)$ 不一致。
