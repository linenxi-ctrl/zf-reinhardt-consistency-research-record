# 修复方向二：把有限测试限制到临界点序列以下？

> 性质：**审计/工作稿**（方向二专稿）。
> 作者：repair-low（task-3）。**唯一写入文件**：`work/03_repair_direction2.md`。
> 未修改任何其它文件。所有“已证”均指从项目现有定义出发的纸面推导；未声称完成 $\mathsf{ZF}(j)$ 不一致性证明。
> 记号：$\kappa=\operatorname{crit}(j)$，$\kappa_i=j^i(\kappa)$，$\delta=\sup_{i<\omega}\kappa_i$，$Q_i=j^i(j\restriction V_\Gamma)$（读法见 §1.1），$h$ 为 [AdaptiveCover §2](../01_主线/AdaptiveCover.md) 的“第一处无界外移高度”。
> 文中【已证】【条件】【未证】分别表示无条件纸面推论、依赖未补引理的条件推导、以及尚未建立/只是障碍分析。

---

## 0　结论摘要

**主结论（方向二不可走）：** 按 [TestChain §5–§6](../01_主线/TestChain.md)、[AdaptiveCover §3–§5](../01_主线/AdaptiveCover.md) 现有的证明结构，仅靠“把被固定参数限制在 $\delta$ 以下”**不能**去掉 $Q_i$ 固定 $h$（以及更本质地，固定 $[\delta,h)$ 中的点）这一步。原因是结构性的，不是遗漏了某个技术引理：

1. 测试用的种子 $b_0=\pi(k,d(z))\ge k=d(h)>h>\delta$（[AdaptiveCover.md](../01_主线/AdaptiveCover.md) 第 44 行、[TestChain.md](../01_主线/TestChain.md) 第 84–89 行）。为了让最小临界点反证读回 $k,d(R),d(a),d(u_i)$，$k>h$ 不可去掉。所以 $E_n=\{A\subseteq h:b_n\in e(A)\}$ 的种子永远在 $\delta$ 之上。
2. **测试超滤子其实是主超滤子（§1.6、§4.1）。** 由 $e(h)=e``h$ 与 $b_n<L=e(h)$ 得 $b_n=e(c_n)$（$c_n<h$），于是
   $$
   E_n=\{A\subseteq h:b_n\in e(A)\}=\{A\subseteq h:c_n\in A\}
   $$
   是集中于 $c_n$ 的主超滤子，测试 $F_t\in E_n$ 就是 $t(c_n)=c_n$。再用 $d\restriction\delta=e\restriction\delta$ 与 $b_n\ge k>h>\delta$ 得
   $$
   c_n\ge\delta\qquad(\text{否则 }b_n=e(c_n)=d(c_n)<d(\delta)=\delta,\ \text{矛盾}).
   $$
   所以被测试的是一列 $[\delta,h)$ 中的点 $c_n$，而不是 $h$。原文“每个 $h$ 以下的序数最终都被 $Q_i$ 固定”的实质是断言 $c_n\in\operatorname{Fix}(j)$ 对一切 $n$——这正是没有证明的东西。即使 1.4 的 $j(h)=h$ 成立，只要某个 $c_n\notin\operatorname{Fix}(j)$，$Q_i\restriction V_h$ 就过不了第 $n$ 项测试。
3. 候选 $t$ 的定义要求 $t:V_h\to V_h$ 初等且 $t(\delta)=\delta$。[AdaptiveCover §3 第 59 行](../01_主线/AdaptiveCover.md) 的这个“固定 $\delta$”只有在 $\delta<h$（即 $\delta\in V_h$）时才有意义。这是 $h>\delta$ 被强制的第二个原因。
4. [AdaptiveCover §5 第 90 行](../01_主线/AdaptiveCover.md) 的 $B=\{\xi,\beta\}$ 中，$\beta=\operatorname{otp}(Y_\xi\cap u_n)$ 只在 $\xi<\delta$ 时被证明 $<\delta$；当 $x\in V_h\setminus V_\delta$ 时 $\xi\ge\delta$，$\beta<\delta$ **无法保证**（§2.2、§2.3）。因此“把所有要固定的参数压到 $\delta$ 以下”与“排除全部 $x\in V_h$ 输入”的定理 A 不能同时成立。
5. 只靠 $Q_i$ 的已知固定部分（$\operatorname{crit}(Q_i)=\kappa_i<\delta$ 以下逐点固定）推不出 $\operatorname{Fix}(Q_i)\in E_l$：$E_l$ 既集中于 $c_l$，这不过是问 $Q_i(c_l)=c_l$，即 $c_l$ 是否 $j$-不动（§4.2）。

**同样重要的正面结论：**
- 若接受 lead 的观察（[work/00_lead_notes.md](00_lead_notes.md) §2）——$h$ 按 §2 的定义是由 $\delta$ 一阶可定义的，则 $j(h)=h$ 从而 $Q_i(h)=h$ 对所有 $i$ 成立（§1.4）。这样“$Q_i$ 固定 $h$”这一条可以补上；**但方向二面对的剩余缺口 $[\delta,h)$ 与 $E_l$ 仍然存在**（§1.5、§3）。
- 可移动性引理 [AdaptiveCover §3 (2)](../01_主线/AdaptiveCover.md) 的**证明**（第 61–65 行）实际上只需要一个前提：候选集 $Z$ 非空且有最小临界点；其余部分（$r=e(t)$ 固定 $d(B)$、秩保护、$p$ 固定 $R,a,h$、$p(u_n)>u_n$）只用到 $t(\delta)=\delta$、$t\restriction B=\mathrm{id}$ 和 $d\restriction\delta=e\restriction\delta$。见 §6.3 的**条件性改写**。
- 新引理（“见证存在”何去何从）见 §6.2。

---

## 1　记号与已证事实（含原文两处精确错误）

### 1.1　$Q_i$ 的正确读法

把 $j\restriction V_\Gamma$ 看成集合 $\{(x,j(x)):x\in V_\Gamma\}$，把 $j^i$ 作用在这个集合上：
$$
Q_i=j^i(j\restriction V_\Gamma)=j^i(j)\restriction V_\Gamma
=\{(j^i(x),j^i(j(x))):x\in V_\Gamma\}.
$$
这是 lead 笔记 §1 的读法，也是与项目多处“$\operatorname{crit}(Q_i)=\kappa_i$、临界点趋于 $\delta$”相容的读法【已证；元素性】：
- $\operatorname{crit}(Q_i)=\operatorname{crit}(j^i(j))=j^i(\operatorname{crit}(j))=\kappa_i$（“$\kappa$ 是 $j$ 移动的最小序数”被 $j^i$ 搬到 $\kappa_i$）。
- $Q_i$ 逐点固定所有 $\alpha<\kappa_i$；$Q_i(\kappa_i)=\kappa_{i+1}$；$Q_i(\delta)=\delta$。
- 对每个 $\alpha<\delta$，存在 $m$ 使 $\alpha<\kappa_m$，故 $i\ge m$ 时 $Q_i(\alpha)=\alpha$（“最终固定”，与 [FixedHeightAudit 第 25 行](../04_审计/FixedHeightAudit.md) 一致）。
- 对 $x\in\operatorname{ran}(j^i)$（即 $x=j^i(y)$）有 $Q_i(x)=j^{i+1}(y)$；等价地 $Q_i(j^i(x))=j^{i+1}(x)$ 对一切 $x$。**对一般的 $x$ 没有 $Q_i(x)=j^{i+1}(x)$ 的公式**：$j^2(\kappa)=\kappa_2$ 而 $Q_1(\kappa)=\kappa$ 就是反例（见下）。只有当 $x=j(y)$ 且 $i=1$ 时才有 $Q_1(j(y))=j^2(y)$；$i\ge2$ 时需要 $y\in\operatorname{ran}(j^{i-1})$。

**待纠正的原文（精确位置）：**

1. [04_审计/FixedHeightAudit.md 第 19–21 行](../04_审计/FixedHeightAudit.md)：
   > “在 $V_\Gamma$ 内，$Q_i$ 的作用就是 $j^{i+1}$ 的限制。因此对任意 $\alpha<\Gamma$，$Q_i(\alpha)=j^{i+1}(\alpha)$。”
   
   **错误。** 按 1.1 的读法 $Q_i=j^i(j)$，反例：$j^2(\kappa)=\kappa_2\ne\kappa$，而 $\kappa<\kappa_1=\operatorname{crit}(Q_1)$ 给出 $Q_1(\kappa)=\kappa$。所以 $Q_1(\kappa)\ne j^2(\kappa)$。这两句话在同一篇文件里自相矛盾：第 19–21 行（若成立则 $\operatorname{crit}= \kappa$、$\kappa$ 永不被固定）与第 25 行（“对 $\alpha<\delta$ 所有 $i\ge m$ 都固定 $\alpha$”，这要求 $\operatorname{crit}=\kappa_i$）不能同时真。应改为：
   - “$Q_i$ 逐点固定 $\alpha<\kappa_i$，$Q_i(\kappa_i)=\kappa_{i+1}$；对 $x=j^i(y)$ 有 $Q_i(x)=j^{i+1}(y)$，即 $Q_i(j^i(x))=j^{i+1}(x)$；对一般 $x$ 没有 $j^{i+1}(x)$ 公式。”
   同样错误的公式出现在 [04_审计/ReinhardtBridge.md 第 34–38 行](../04_审计/ReinhardtBridge.md)（“若 $Q_i=j^i(j\restriction V_\Gamma)$ 则 $Q_i(\alpha)=j^{i+1}(\alpha)$”）和 [01_主线/TestChain.md 第 113–115 行](../01_主线/TestChain.md)（“则 $Q_i(\alpha)=j^{i+1}(\alpha)$”）。两处的结论“$Q_i$ 最终固定所有 $\alpha<\delta$”本身是对的（按 1.1 的读法），错在等式。

2. [04_审计/FixedHeightAudit.md 第 23 行](../04_审计/FixedHeightAudit.md)（“特别地，如果 $\alpha>\delta$，临界点序列趋近 $\delta$ 并不能推出 $Q_i(\alpha)=\alpha$”）结论正确，但其依据“$Q_i(\alpha)=j^{i+1}(\alpha)$”应改为“$\alpha\ge\kappa_i$ 时 $Q_i(\alpha)$ 没有一般公式”。第 48–54 行关于 $h$ 固定与 $[\delta,h)\subseteq\operatorname{Fix}(j)$ 的讨论方向正确。

3. [01_主线/TestChain.md 第 91 行](../01_主线/TestChain.md)：“……故充分晚的 $Q_i$ 固定 $h$。它们全固定 $\delta$，临界点为 $\kappa_i$。截到 $V_h$ 得到实际候选，且每个 $h$ 以下的序数最终都被固定。”——末句“每个 $h$ 以下的序数最终都被固定”只在 $h$ 以下的 $\alpha<\delta$ 成立。对 $\alpha\in[\delta,h)$ 没有任何通常的固定性保证：
   - 若 $\beta\in[\delta,h)$ 被 $j$ 移动，则 $\beta'=j(\beta)\in[\delta,h)$（因 $j(\delta)=\delta\le j(\beta)<j(h)=h$），且 $Q_1(\beta')=j^2(\beta)>j(\beta)=\beta'$，所以 $\beta'$ 不被 $Q_1$ 固定；对其它 $i$ 未给出结论（1.1 的公式只在 $\operatorname{ran}(j^i)$ 上有效）。
   - 是否存在这样的 $\beta$ 不是已证事实（见 §1.5），所以这句话至多只能是条件陈述，应删去或标条件。

### 1.2　已证的“$\kappa_i$ 封闭，故 $\delta$ 封闭”

称序数 $a$ 封闭，若没有 $V_\xi$（$\xi<a$）的子集可满射到 $a$（[No-Berkeley §2 第 27 行](../../large-cardinal-research/berkeley/No-Berkeley.md)）。**引理 D1（已证）：** 对每个 $i$，$\kappa_i$ 封闭；进而 $\delta$ 封闭。

*证明。* 取 $Q_i$（$V_\Gamma$ 的初等自图，$\operatorname{crit}(Q_i)=\kappa_i$，$\Gamma$ 足够高使一切用到的集合都在 $V_\Gamma$ 内）。设 $f:X\to\kappa_i$ 满射，$X\subseteq V_\xi$，$\xi<\kappa_i$。则 $X\subseteq V_{\kappa_i}$，由 $\operatorname{crit}(Q_i)=\kappa_i$ 的标准性质 $Q_i\restriction V_{\kappa_i}=\mathrm{id}$，故 $Q_i$ 逐点固定 $X$ 和 $f(x)<\kappa_i$；又 $Q_i(f)$ 是 $Q_i(X)=X$ 到 $Q_i(\kappa_i)=\kappa_{i+1}$ 的满射（元素性给出 image$(Q_i(f))=Q_i(\operatorname{ran} f)=Q_i(\kappa_i)=\kappa_{i+1}$）。但对 $x\in X$：$Q_i(f)(x)=Q_i(f(Q_i^{-1}(x)))=Q_i(f(x))=f(x)$，故 $Q_i(f)=f$，其像是 $\kappa_i\ne\kappa_{i+1}$，矛盾。$\kappa_i$ 封闭。对 $\delta$：若 $f:X\subseteq V_\xi\to\delta$ 满射（$\xi<\delta$），取 $\kappa_i>\xi$，则 $X'=\{x\in X:f(x)<\kappa_i\}$ 满射到 $\kappa_i$，与 $\kappa_i$ 封闭矛盾。$\square$

**推论 D2（已证）：** 对 $\xi<\delta$ 与任意由集合函数 $G$ 给出的 $Y_\xi=\{G(\bar y):y\in V_\xi\}\subseteq\mathrm{Ord}$，有
$$
\operatorname{otp}(Y_\xi)<\delta.
$$
*证明。* $Y_\xi$ 是 $V_\xi$ 的满射像。若 $\operatorname{otp}(Y_\xi)\ge\delta$，取 $Y_\xi$ 的前 $\delta$ 个元，得 $V_\xi$（的子集）到 $\delta$ 的满射，与 D1 矛盾。$\square$
（更细地可取 $\Theta(V_\xi)\le\kappa_i<\delta$ 对任一 $\kappa_i>\xi$，同 [No-Berkeley 第 31 行](../../large-cardinal-research/berkeley/No-Berkeley.md) 的论证。）

**推论 D3（已证）：** 在 [AdaptiveCover §5 第 90 行](../01_主线/AdaptiveCover.md) 的记号下，若 $\xi<\delta$，则 $\beta=\operatorname{otp}(Y_\xi\cap u_n)\le\operatorname{otp}(Y_\xi)<\delta$。故只要可以证明 $x\in V_\xi$ 中的 $\xi$ 可取 $<\delta$（即 $x\in V_\delta$），$B=\{\xi,\beta\}\subset\delta$ 成立。

### 1.3　$Q_i$ 对 $\delta$ 以下参数的全部可固定范围

**已证：** 对任意 $x\in V_\delta$，存在 $i_0$ 使 $i\ge i_0$ 时 $Q_i(x)=x$（取 $\kappa_i>\operatorname{rank}(x)<\delta$，用 $Q_i\restriction V_{\kappa_i}=\mathrm{id}$）。对任意序数参数 $\alpha<\delta$ 同理。$\delta$ 本身与 $V_\delta$ 作为集合同样被 $Q_i$ 固定（$Q_i(\delta)=\delta$，$Q_i(V_\delta)=V_\delta$）。

**但：** $\alpha\in[\delta,h)$ 不被保证；$h$ 需要 §1.4；$R>h+\omega$ 见 §2。故“方向二 = 只用 $<\!\delta$ 参数”可固定的真实范围就是 $V_\delta$（含 $\delta$），不包括 $h$ 以上的任何东西。

### 1.4　$h$ 的 $\delta$-可定义性（采用 lead 观察则为已证）

[AdaptiveCover §2 第 30 行](../01_主线/AdaptiveCover.md) 定义
$$
h=\text{使 }\{q(h):q\text{ 合格图}\}\text{ 无界的最小序数}.
$$
“合格图”只说：$\tau$ 极限基数，$q:V_\tau\to V_\tau$ 初等，$q(\delta)=\delta$，$\operatorname{crit}(q)<\delta$。这一性质是带参数 $\delta$ 的**单一**一阶公式：集合结构 $V_\tau$ 的满足关系可定义（用公式码与 Sat；$V_\tau$ 是集合），极限基数与“无界”都可一阶表达。于是若 $h$ 存在且唯一（§2 已用归谬证明存在），则 $j(\delta)=\delta$ 与 $j$ 初等给出 $j(h)=h$。

*说明：* 这不是本报告的新证明，而是 [work/00_lead_notes.md](00_lead_notes.md) §2 的观察；本报告采用它并核对了它对结论的影响：$j(h)=h\Rightarrow h\in\operatorname{ran}(j)$，故 $Q_i(h)=Q_i(j(h))=j^{i+1}(h)=h$ 对一切 $i$ 成立。**所以“$Q_i(h)=h$”不再是缺口**；FixedHeightAudit §2 与 §3 开头“除非另外证明 $j(h)=h$”可由这一步补上。
（要严格化还需把“初等”的 schema 用 Sat 关系做成一个公式；若模型论者认为“$q$ 初等”只能逐公式写，则这个一阶化的正当性要另行核；这一条留给 audit-q。本报告余下部分不依赖它：即使 $j(h)=h$，方向二仍因 §2–§4 的障碍而不可走。）

### 1.5　剩余的真缺口：$[\delta,h)$

由 1.1，$Q_i$ 最终固定恰好 $<\delta$ 的序数（加上 $h$ 这个点，若 1.4）。“每个 $h$ 以下序数最终被固定的”断言需要额外假设
$$
[\delta,h)\subseteq\operatorname{Fix}(j)\qquad\text{或}\qquad h\le\delta\quad(\text{不可能，}h>\delta).
$$
**条件性反例（条件：存在被 $j$ 移动的 $\beta\in[\delta,h)$，例如若 $\delta+\kappa<h$ 则 $\beta=\delta+\kappa$ 被 $j$ 移动）：** 此时 $\beta'=j(\beta)\in[\delta,h)$（因 $\delta\le\beta\Rightarrow\delta=j(\delta)\le j(\beta)<j(h)=h$），且 $Q_1(\beta')=j^2(\beta)>j(\beta)=\beta'$，故 $\beta'$ 不被 $Q_1$ 固定。（对其它 $i$ 按 1.1 只有 $\beta'\in\operatorname{ran}(j^i)$ 时的公式，不能断言。）可见原 §2 的“最小反例”论证（把 $\beta'$ 由 $j$ 的固定点解释成固定）不能把它移到 $\delta$ 以下。
**未证：** $[\delta,h)$ 中是否存在这样的 $\beta$。可以确定的是：固定点不必与 $h$ 共尾；但这不是本报告要解决的。审计 §3 已经指出这一点。

### 1.6　测试超滤子 $E_n$ 是主超滤子，测试点 $c_n\in[\delta,h)$

这一条是本报告新查出的、直接决定方向二成败的事实，也是原文 [Fibre.md 第 58 行](../01_主线/Fibre.md)“$E_n$ 确含全部尾段”的反面。

**引理 C1（已证，纯元素性）。** 设 $e$ 初等、$e(h)=L$，$b<L$。则存在唯一的 $c<h$ 使 $b=e(c)$，且对一切 $A\subseteq h$：
$$
b\in e(A)\iff c\in A.
$$
因此 $E:=\{A\subseteq h:b\in e(A)\}$ 是集中于 $c$ 的**主超滤子**，$\bigcup E=\{c\}$。

*证明。* 对序数 $h$，$e(h)=\{e(\alpha):\alpha<h\}=e``h$（$h=\{\alpha:\alpha<h\}$ 是集合，函数像即元素像）。又 $e$ 在序数上严格递增、单射。“$b<L=e(h)$” 给 $b\in e``h$，即唯一的 $c<h$ 有 $e(c)=b$。对 $A\subseteq h$：$e(A)=\{e(a):a\in A\}$，所以 $b\in e(A)\iff\exists a\in A\ e(a)=e(c)\iff c\in A$。$\square$

**引理 C2（已证）。** 设 $d$ 是第二个合格图且 $d\restriction\delta=e\restriction\delta$（$d(\delta)=e(\delta)=\delta$），并设 $b_n\ge k>h>\delta$ 且 $b_n<L=e(h)$（[TestChain §5](../01_主线/TestChain.md) 第 77–88 行与 [AdaptiveCover §3](../01_主线/AdaptiveCover.md) 第 44–48 行的 $b_n$ 满足，因为 $L$ 封闭、$b_n<L$）。则 C1 的 $c_n$ 满足
$$
c_n\ge\delta.
$$
*证明。* 若 $c_n<\delta$，则 $b_n=e(c_n)=d(c_n)<d(\delta)=\delta$（$d$ 在序数上严格递增），与 $b_n\ge k>h>\delta$ 矛盾。$\square$

**推论 C3（已证）。** 在上述设定下，对 $\alpha<h$：$[\alpha,h)\in E_n\iff c_n\ge\alpha$。特别地 $[\alpha,h)\notin E_n$ 对 $c_n<\alpha<h$，且 $\operatorname{otp}$ 意义下 $E_n$ 不含任何 $h$ 的尾段；[Fibre.md 第 58 行](../01_主线/Fibre.md)“$E_n$ 确含全部尾段”**不成立**。（其后果是 Theorem D 的“$D$ 均匀”假设对 $E_n$ 不满足，这属于另一条线，本报告只指出而不修。）

**推论 C4（已证）。** 记 $p_c$ 为 $h$ 上集中于 $c$ 的主超滤子。$c<c'<h\Rightarrow p_c\lhd p_{c'}$（取表示 $w_{c'}=p_c$，其余位置任取），故 $\rho_h(p_c)<\rho_h(p_{c'})$；所以 $c\mapsto\rho_h(p_c)$ 严格递增，特别单射。于是 $u_n=\rho_h(E_n)$ 在 $V_h$ 内可逆地确定 $c_n$：固定 $h$ 与 $u_n$ 等价于固定 $c_n$（对固定 $h$ 的初等图而言）。

**推论 C5（已证）。** 于是各处的“测试”实际是：
$$
F_t\in E_n\iff t(c_n)=c_n,\qquad t\text{ 是 }V_h\text{ 的初等自图}.
$$
而 $c_n\in[\delta,h)$。对 $Q_i$（$\operatorname{crit}=\kappa_i<\delta\le c_n$）：$Q_i(c_n)=c_n$ 当且仅当 $c_n\in\operatorname{Fix}(j)$（“若”由 $Q_i(c_n)=Q_i(j(c_n))=j^{i+1}(c_n)=c_n$；“仅当”在 $c_n\in\operatorname{ran}(j^i)$ 时给出，一般情形未证）。所以为了用 $Q_i\restriction V_h$ 作见证，**必须**有 $c_n\in\operatorname{Fix}(j)$ 对一切 $n$。

**对 AdaptiveCover §2 的附带观察（供 audit 复核，不属于方向二）：** §2 第 32 行断言 $s(a)<h$ 对每个 $a<h$（$s=d\restriction V_h=e\restriction V_h$）。对序数 $h$ 有 $e(h)=e``h$，若 $e(\alpha)=s(\alpha)<h$ 对所有 $\alpha<h$，则 $e(h)\subseteq h$，即 $e(h)\le h$，与 §3 第 36 行 $e(h)=L>h$ 矛盾。故 §2 该句（或它导出 $d\restriction V_h=e\restriction V_h$ 的方式）至少有一处需修正。本报告以下不依赖 §2 的这句，只用 [TestChain §5](../01_主线/TestChain.md) 的 $d\restriction\delta=e\restriction\delta$（它在两个设定下都成立，因为 $\delta<h$ 且 $\delta\in V_h$）。

---

## 2　A：被要求固定的参数逐项清单

记号：“固定方”——**T** 指候选/测试图 $t$（$V_h$ 自图，$\operatorname{crit}\in(\gamma,\delta)$，固定 $\delta$），**r** 指 $e(t)$ 或 $Q_i$，**p** 指可移动性引理 (2) 的高处图，**d/e** 指两合格图。
“$<\delta$？”列问的是该参数是否属于 $V_\delta$ 的序数（即 $\delta$ 以下）。
“$Q_i$ 可否固定？”按现在的已证范围回答：对 $\alpha<\delta$ 最终可；对 $\ge\delta$ 一般不可。

### 2.1　[TestChain §5](../01_主线/TestChain.md)（第 65–97 行）

| # | 参数 | 位置 | 谁必须固定它、用来做什么 | $<\delta$？ | $Q_i$ 固定？ | 判断 |
|---|---|---|---|---|---|---|
| T1 | $\delta$ | 67, 78 | d,e,t 都固定；$d\restriction\delta=e\restriction\delta$ 用于 $d(c)=e(c)$（93–95） | 否（等号端点） | **是**（$Q_i(\delta)=\delta$） | 已证 |
| T2 | $h$ | 75, 91 | 底集；候选 $t:V_h\to V_h$；$t(\delta)=\delta$ 需要 $\delta<h$ | 否 | **是（若 1.4）** | 1.4 可补 |
| T3 | $k=d(h)$, $L'=e(h)$ | 77 | $b_0$ 中编码 $k$；$e(t)$ 解码 $k$ 供反证 | 否（$>h$） | 不靠 $Q_i$；$e(t)$ 固定 $b_0$ 后解码 | 构造性，不需 $Q_i$ |
| T4 | $b_0=k$, $b_{l+1}=\pi(b_l,\rho_k(d(E_l)))$ | 82–89 | 测试种子；要读回 $k$ 和 $d(E_i)$ | 否（$b_0=k>h$） | 否（$b_l>\delta>\kappa_i$） | **只能由 $e(t)$ 固定**，见 T9 |
| T5 | $E_n$ | 84, 89 | 测试超滤子（底集 $h$）；候选要 $F_t\in E_n$ | 非序数 | 主超滤子在 $c_n\in[\delta,h)$（C1–C2）；测试 $=$ 固定 $c_n$ | 见 §1.6、§4.1 |
| T5′ | $c_n$（$e(c_n)=b_n$） | — | $E_n$ 的集中点，真正被测试的对象 | **否**（$c_n\ge\delta$，C2） | 只当 $c_n\in\operatorname{Fix}(j)$ | **方向二的核心障碍** |
| T6 | $b_{n+1}$ 中的 $\rho_k(d(E_n))$ | 85 | 编码 | 否 | — | 由 $e(t)$ 固定 $b_{n+1}$ 后解码 |
| T7 | $u_n=\rho_h(E_n)$ | 101 | §6 的固定短集反证以 $u_n$ 为对象 | 未知（$\rho_h$ 值域 $\le H$，$H\ge h$）；由 C4 与 $c_n$ 一一对应 | 需 $u_n<\kappa_i$ 才固定；若 $u_n$ 上 $\delta$ 则不 | 见 §4 |
| T8 | 秩图 $\rho_h$（及 $H$、$V_h$ 的满足关系） | 95–105 | 定义依赖 $h$；$Q_i$ 需固定它才能从 $u_n$ 推 $E_n$ | 否（秩 $\sim h+\omega$） | 若 1.4 + 秩保护的绝对性 ⇒ 可固定 | 条件地可 |
| T9 | $e(t)$ 要固定的 $b_0,\ldots,b_n$ 与 $d(E_i)$ | 89 | 反证的最小临界点 | — | — | 只需求 $t$ 通过前面的测试；不需 $Q_i$ |
| T10 | §6 的 $B$（“有限个序数参数与一个 $V_\delta$ 参数”定义） | 101 | 短集论证 | 序数参数**未必** $<\delta$（“有限个序数参数”未限定）；$V_\delta$ 参数∈$V_\delta$ | 对 $<\delta$ 的参数与 $V_\delta$ 中元素最终可；否则不可 | **需补限定** |
| T11 | §6 的额外反射高度 $\tau$ | 105 | “纯 ZF 反射取正确的 $V_\tau$，将 $\tau$ 当额外序数参数” | 否（$\tau>h$ 一般） | 无保证（除非取 $j$-不动点，见 §2.3 对 $R$ 的讨论） | 需补限定 |
| T12 | §6 中 $\langle u_n\rangle$ 本身 | 107 | 结论“$\langle\kappa_i\rangle$ 已经最终避开短集” | — | — | 5 节的结论要建立后才可用 |
| T13 | 序数 $\alpha<\delta$（部分函数 $V_\alpha\rightharpoonup\mathrm{Ord}$ 的值域情形） | 105 末 | 短集换成部分函数值域 | **是** | 是 | 唯一真正“只用 $V_\delta$”的段落 |

### 2.2　[AdaptiveCover §3](../01_主线/AdaptiveCover.md)（第 40–65 行）

| # | 参数 | 位置 | 谁固定、做什么 | $<\delta$？ | $Q_i$ 固定？ | 判断 |
|---|---|---|---|---|---|---|
| A1 | $R$ | 42, 50–56, 65 | $p:V_{R+\omega}\to V_{R+\omega}$ 的域/反射高度；$R>h+\omega$ 且 $> \rho_h$ 的秩与值域上界 | 否（$>h>\delta$） | 若取 $R$ 为 $j$-不动点则**是**（$j(R)=R\Rightarrow Q_i(R)=R$，论证同 1.4）；否则无 | **可重选为 $j$-不动点**（正面） |
| A2 | 有限序数元组 $a$（各 $<R$） | 42 | $p$ 固定 $a$ 以固定 $G$ | **可能 $\ge\delta$**（只知 $<R$） | 无一般保证 | **纯方向二障碍** |
| A3 | $z=\pi(R,a)$ | 42 | 打包；$d(z)$ 编入 $b_0$ | 同上 | — | — |
| A4 | $k=d(h)$, $L=e(h)$ | 42, 48 | $b_0$ 编码 $k$；$L$ 封闭 | 否 | — | — |
| A5 | $B\subset h$（有限） | 50–57 (2), 61 | 候选 $t$ 固定 $B$，从而 $r$ 固定 $d(B)$ | **否**（题设只给 $B\subset h$） | 否（$B$ 可含 $\ge\delta$） | §5 实际用 $B=\{\xi,\beta\}$ |
| A6 | $\gamma<\delta$ | 50, 53 | 临界点下界 | **是** | 是 | — |
| A7 | $b_0=\pi(k,d(z))$, $b_{n+1}=\pi(b_n,d(u_n))$ | 44–48 | 递归种子 | 否（$b_0\ge k>h$） | 否 | 同 T4 |
| A8 | $E_n$, $u_n=\rho_h(E_n)$ | 44–55 | 测试/秩 | 非序数/未知 | 见 §4 | — |
| A9 | $d,e$ 及其共同限制 $s=d\restriction_{V_h}=e\restriction_{V_h}$ | 34–38, 61 | $s(V_h)\subseteq V_h$（§2 第 32 行） | — | — | **存疑**：若字面成立则 $e(h)=e``h\subseteq h$，与 $e(h)=L>h$ 冲突（§1.6 末段，附录 A11）；本报告只采用较弱的 $d\restriction\delta=e\restriction\delta$ |
| A10 | $c=\min\operatorname{crit}Z$ | 61–63 | 反证点 | **是**（$c<\delta$） | — | — |
| A11 | $d(\gamma)$, $d(B)$, $d(u_i)$, $d(E_i)$ | 61–63 | $r$ 需固定 | 否 | — | 由 $t$ 固定 $B$、$b_i$ 得出 |
| A12 | $\xi$ 与 $\beta=\operatorname{otp}(Y_\xi\cap u_n)$ | §5 第 90 行 | 取 $B=\{\xi,\beta\}$，得 $p(u_n)=u_n$ | $\xi$ 可 $\ge\delta$；$\beta$ 仅当 $\xi<\delta$ 时 $<\delta$ | 否/未知 | §3 的核心 |

### 2.3　[AdaptiveCover §5](../01_主线/AdaptiveCover.md)（第 82–92 行）、§4（第 67–80 行）

| # | 参数 | 位置 | 角色 | $<\delta$？ | 判断 |
|---|---|---|---|---|---|
| S1 | $G$ 的有限序数参数 $a$（连同反射高度 $R$） | 84 | 在 $V_R$ 内定义 $G$ | 可能 $\ge\delta$ | 与 A2 同 |
| S2 | $\xi<h$（“$x\in V_\xi$”） | 86 | 选 $Y_\xi$ 的高度 | **否**（$h>\delta$） | 需 $x\in V_\delta$ 才能；方向二受阻于此 |
| S3 | $x\in V_\xi\subseteq V_h$ | 86, 90 | $G$ 的输入 | 可能 $\ge V_\delta$ | 定理 A 要排除全部 $x\in V_h$ |
| S4 | $Y_\xi=\{G(\bar E\restriction n,y):y\in V_\xi\}$ | 88 | 像集 | — | $\operatorname{otp}(Y_\xi)<h$，**不保证 $<\delta$**（除非 $\xi<\delta$，D2） |
| S5 | $\beta=\operatorname{otp}(Y_\xi\cap u_n)$ | 90 | 取 $B=\{\xi,\beta\}$ | **不保证 $<\delta$** | §2.2 的关键否证 |
| S6 | §4 的 $C$ 的定义参数 $h,\delta$ | 74 | “定义只用 $h,\delta$ 作参数” | $h$ 否，$\delta$ 否 | 若 1.4，则 $Q_i$ 固定 $C$（定义从 $h,\delta$ 可得）【条件地】 |
| S7 | §4 第 3 项（短集排除整列）所用的 $B$，以及 $h$ | 80 | 借 TestChain §6 | 同 T10 | 受阻于 §4 |

### 2.4　其它被影响文件中的参数（只列主项，参见 work/04_dependency.md）

- [FixedRanks.md 第 30 行](../01_主线/FixedRanks.md)：引理 1 的证明要“选一项固定全部有限标记和 $R,h,\delta$，临界点超过 $\gamma$，再限制到 $V_{R+\omega}$”：$R,h$ 都 $>\delta$；若 1.4 与 A1 的 $R$ 取法成立则可补；有限标记照样不限。
- [FixedRanks.md 第 146 行](../01_主线/FixedRanks.md)：$X_\alpha=\{D:\rho_h(D)=\alpha\}$ 的秩层计数用“取固定 $\alpha,h$ 的一张 $Q_i$”，需要 $Q_i(h)=h$（1.4）且 $Q_i(\alpha)=\alpha$（需 $\alpha<\delta$ 或另证）；$X_\alpha$ 的秩保护还要求 $h$ 固定。**故 1.4 若成立，这一段的可用范围可恢复为“$\alpha<\delta$”**。
- [FixedTests.md 第 11 行](../02_覆盖与正规理想分支/FixedTests.md)：“充分晚的 $Q_i$ 固定 $R,a,\delta,h$”——$R,a$ 是给定 $<R$ 的序数，可能 $\ge\delta$；同上需重选或受限。
- [FixedTests.md 第 39, 41 行](../02_覆盖与正规理想分支/FixedTests.md)：“所有充分晚的 $Q_i$ 都固定 $C_b$ 并逐点固定其所有成员”：$C_b$ 的定义含 $R,a,\gamma$；需要固定 $R,a$。同 A1/A2。
- [CofinalityMerge.md 第 27 行](../02_覆盖与正规理想分支/CofinalityMerge.md)、[AtomOracle.md 第 47 行](../02_覆盖与正规理想分支/AtomOracle.md)、[BoundedProfiles.md 第 11 行](../02_覆盖与正规理想分支/BoundedProfiles.md)：都写“取足够高 $Q_i$ 固定 $h,u,\xi$”——$h$ 问题同 1.4，$\xi$ 可 $\ge\delta$ 时无保证；BoundedProfiles 自己已注意“临界点不能预设超过 $\xi$”，但处理的是另一件事。

**对 A 的结论：** 被固定参数中，真正能保证 $<\delta$ 的只有 $\delta$ 以下的序数、$V_\delta$ 的元素、$\gamma$；$h$（若 1.4）、可取成 $j$-不动点的 $R$ 可补；而 $a$（任意有限序数元组）、$B$（题设 $B\subset h$）、$S1$–$S5$（$x$ 与 $\xi,\beta$）、$b_n$、$E_n$、$u_n$ 都不能在现有定义下压到 $\delta$ 以下。

---

## 3　B：$B\subset h$ 能否改为 $B\subset\delta$？$\beta$ 能否保持 $<\delta$？

### 3.1　$B\subset\delta$ 在一处可行，但不够

[AdaptiveCover §3 可移动性引理](../01_主线/AdaptiveCover.md) 的陈述里 $B$ 只通过“候选 $t$ 固定 $B$ 各项”进入（第 61 行：$r(d(\xi))=r(e(\xi))=e(t(\xi))=d(\xi)$）。若改陈述为 $B\subset\delta$，并取 $\gamma>\sup B$（$\gamma<\delta$ 仍可），则任何 $\operatorname{crit}(t)\in(\gamma,\delta)$ 自动固定 $B$（$B<\gamma<\operatorname{crit}(t)$）——**这一部分不需要 $Q_i$ 固定 $B$**，$Z$ 的定义也可以只对 $\operatorname{crit}>\gamma$ 的候选。故“$B\subset\delta$”本身是可做的局部替代【条件：$Z$ 非空另给】。

但 $Z$ 的非空性证明（第 59 行）本身仍需“$Q_i$ 固定 $h$ 及 $E_l$（或等价物）”；$B$ 的缩小不给这条任何帮助（§4）。

### 3.2　$\beta=\operatorname{otp}(Y_\xi\cap u_n)$ 可以 $\ge\delta$

[AdaptiveCover §5 第 90 行](../01_主线/AdaptiveCover.md)：$u_n=G(\bar E\restriction n,x)$，$x\in V_\xi$，$Y_\xi=\{G(\bar E\restriction n,y):y\in V_\xi\}$，故 $u_n\in Y_\xi$，$\beta=\operatorname{otp}(Y_\xi\cap u_n)$。原文只说 $\beta<h$（由 $h$ 封闭，$\operatorname{otp}(Y_\xi)<h$）。
**若 $\xi\ge\delta$：** $\operatorname{otp}(Y_\xi)$ 可以 $\ge\delta$。理由：$G$ 是任意序数可定义的部分函数，允许 $G(\bar v,y)=\operatorname{rank}(y)$（或 $y\mapsto$ 某序数编码）。取 $\xi\ge\delta$：$Y_\xi\supseteq\{\operatorname{rank}(y):y\in V_\xi\}=V$ 的秩集 $\supseteq$ 前 $\xi$ 个序数，$\operatorname{otp}(Y_\xi)\ge\xi\ge\delta$。再取 $x$ 使 $u_n$ 超过 $Y_\xi$ 的前 $\delta$ 项，则 $\operatorname{otp}(Y_\xi\cap u_n)\ge\delta$，即 $\beta\ge\delta$。**所以 $\beta<\delta$ 不能无条件成立。**

**已证的正面界限（D3）：** 若 $\xi<\delta$，则 $\beta<\delta$。因此“保证 $<\delta$”等价于把 $x$ 限制在 $V_\delta$。

### 3.3　“改小 $Y$”或“截断 $u_n$”能不能把 $\beta$ 压到 $\delta$ 以下？

1. **改 $Y_\xi$ 为 $Y_\xi\cap V_\delta$（或 $Y_\xi\cap\delta$）不行。** 令 $Y'_\xi=\{G(\bar E\restriction n,y):y\in V_\xi\cap V_\delta\}=\{G(\cdots,y):y\in V_{\min(\xi,\delta)}\}$（$V_\xi\cap V_\delta=V_{\min}$）。当 $\xi\ge\delta$ 时这是 $Y_\delta$，仍可能 $\delta$ 大（例如 $G(\cdot,y)=\mathrm{rank}(y)$ 得到 $\operatorname{otp}\ge\delta$），不能保证 $<\delta$。且 $u_n=G(\cdots,x)$ 对 $x\in V_\xi\setminus V_\delta$ 不再属于 $Y'_\xi$，反证断链。
2. **截断 $u_n$ 为 $u_n\cap\delta=\min(u_n,\delta)$ 不行。** $Y_\xi\cap\min(u_n,\delta)$ 若 $Y_\xi=\delta$ 型，仍可有序型 $\delta$（$\delta$ 本身的子集可共尾于 $\delta$，序型 $=\delta$ 而非 $<\delta$）。
3. **把 $\xi$ 换小**：$\xi$ 由 $x$ 的秩决定，$x$ 是 $G$ 的输入（定理 A 量词 $\exists x\in V_h$），不能替 $G$ 换 $x$。
4. **只对 $\xi<\delta$ 论证**：得定理 A 的弱化版本
   $$
   \exists \bar E\ \forall n\ u_n\notin\{G(\bar E\restriction n,y):y\in V_\delta,\ G\text{ 有定义}\}. \tag{A$_\delta$}
   $$
   这不再排除 $x\in V_h\setminus V_\delta$ 的预测器。是否足够支撑后面各轮（第 9–12 轮用的正是全部 $V_h$ 输入）没有核对，暂判“不够”。【未证/未查】

### 3.4　结论

- $B\subset h\Rightarrow B\subset\delta$：**可作为附带改进**（只要 $\gamma>\sup B$），但它不是瓶颈。
- $\beta$ 可以 $\ge\delta$；保证 $<\delta$ 的唯一现成办法是 $\xi<\delta$，即把 $x$ 限制到 $V_\delta$，而这会弱化定理 A（(A$_\delta$)），不能继续支撑现有路线。
- 因此方向二在 §5 这一步就与定理 A 的“全部 $x\in V_h$”量词冲突，除非另证 $Y_\xi$ 的序型 $<\delta$（目前没有相对于 $x$ 的统一界，见 §3.3、§6.2 第 4 项）。

---

## 4　D：不改 $h$，只用 $Q_i$ 的已知固定部分（$<\kappa_i$）能走多远？

### 4.1　测试是“固定 $c_l$”，不是“固定 $h$”

由 §1.6 的 C1–C2，
$$
E_l=\{A\subseteq h:c_l\in A\},\qquad c_l\in[\delta,h).
$$
原文 [Fibre.md 第 58 行](../01_主线/Fibre.md) 依据“$e(\alpha)<h$ 对 $\alpha<h$”推出“$E_n$ 含全部尾段”；按 C3 这是错的：只有 $\alpha\le c_n$ 的尾段 $[\alpha,h)$ 属于 $E_n$。所以“$\bigcup E_l=h\Rightarrow(q(E_l)=E_l\Rightarrow q(h)=h)$”的推理不成立，$E_l$ 既非非主也不含尾段。

那么 $h$ 还要不要固定？要，但只在两处，且都不再是“固定 $E_l$”的问题：

1. **候选的底集**：$t$ 必须是 $V_h$ 的自图。对 $Q_i\restriction V_h$ 而言，$\operatorname{ran}(Q_i)\subseteq V_{Q_i(h)}$，要成为 $V_h\to V_h$ 的自图需要 $Q_i(h)=h$（1.4 可补；HANDOFF 的方向一/审计 §3 一直在讨论这个）。
2. **可移动性引理 (2) 的结论**中 $p(E_i)=E_i$ 现在读作 $p(c_i)=c_i$（$i<n$），而 $p(u_n)>u_n$ 经 C4 也是一句关于 $c_n$ 的陈述。

**所以方向二的真正障碍不是 $h$，而是 $c_n\in[\delta,h)$。** 原文“充分晚的 $Q_i$ 固定每个 $h$ 以下序数”的实质断言是 $c_n\in\operatorname{Fix}(j)$；它对 $c_n<\delta$ 的部分（即 $<\delta$ 的序数）已证，对 $c_n\in[\delta,h)$ 未证。

### 4.2　用 $Q_i$ 已知的 $<\kappa_i$ 部分证明 $\operatorname{Fix}(Q_i)\in E_l$？失败（且变简单）

记 $F_i=\{\xi<h:Q_i(\xi)=\xi\}$。
- **已知：** $\kappa_i\subseteq F_i$；$\delta\in F_i$；若 1.4，则 $h\in F_i$；对 $c\in\operatorname{Fix}(j)\cap\operatorname{ran}(j^i)$ 也有 $c\in F_i$（$Q_i(c)=j^{i+1}(y)=c$ via $c=j^i(y)$ 与 $j(c)=c$）。
- **想证：** $F_i\in E_l$。由主性，这**就是** $c_l\in F_i$，即 $Q_i(c_l)=c_l$（[No-Berkeley §4 第 163–169 行](../../large-cardinal-research/berkeley/No-Berkeley.md) 的“固定 $D$ 即得不动点集 $\in D$”在这里退化成同一句话）。
- **$<\kappa_i$ 为什么不够：** $c_l\ge\delta>\kappa_i$，所以 $F_i\supseteq\kappa_i$ 与 $F_i\ni c_l$ 毫无关系。超滤子公理帮不上忙：$p_{c_l}$ 下“$F_i\in p_{c_l}$”就是 $c_l\in F_i$，没有别的信息。
- **等价刻画：** $Q_i(c_l)=c_l$ 当且仅当 $c_l\in\operatorname{Fix}(j)$（若 $c_l=j(c_l)$，则 $Q_i(c_l)=Q_i(j(c_l))=j^{i+1}(c_l)=c_l$（C5 的“若”）；反过来若 $Q_i(c_l)=c_l$ 且 $c_l\in\operatorname{ran}(j^i)$，写 $c_l=j^i(y)$，则 $j^{i+1}(y)=c_l=j^i(y)$，由 $j^i$ 单射得 $j(y)=y$）。“仅当”对一般 $c_l$ 未处理，但已足以说明：**任何逐点固定 $<\kappa_i$ 的论证都不可能给出 $c_l\in F_i$，因为 $c_l>\kappa_i$。**
- **用秩保护换 $\operatorname{Fix}(Q_i)\in E_l$：** 若想走 [No-Berkeley 引理 3](../../large-cardinal-research/berkeley/No-Berkeley.md) 的路线（$Q_i$ 固定 $h$ 与 $u_l$ ⇒ 固定 $E_l$），需要先有 $Q_i(u_l)=u_l$。由 C4，$u_l$ 与 $c_l$ 一一对应，$Q_i(u_l)=u_l\iff Q_i(c_l)=c_l$，回到同一问题，循环。

**结论：** 在 $E_l$ 是主超滤子的真实情形下，“用已知固定部分证明 $\operatorname{Fix}(Q_i)\in E_l$”不可能，因为它等价于 $c_l\in\operatorname{Fix}(j)$，而这正是待证的东西（也是方向二的缺口本身）。

### 4.3　“可数完备 + 尾交”还能不能替代？

TestChain §5 第 91 行的尾交：把 $A_N=\bigcap_{i\ge N}F_i$，靠“每个 $\alpha<h$ 最终被固定”得 $h=\bigcup_N A_N$，再用 $E_l$ 的可数完备性得某 $A_N\in E_l$。

现在只有 $\bigcup_N A_N\subseteq U:=\{\alpha<h:\alpha<\delta\text{ 或 }\alpha\in\operatorname{Fix}(j)\}$（若 1.4、且对 $\operatorname{ran}(j^i)$ 的点也加进去）。而 $A_N\in E_l$ 由主性 $=c_l\in A_N=\bigcap_{i\ge N}F_i$，即“所有 $i\ge N$ 固定 $c_l$”。于是尾交论证**也等价于** $c_l\in\bigcup_N A_N$，即 $c_l$ 最终被固定，即 $c_l\in\operatorname{Fix}(j)$（或 $c_l<\delta$，已被 C2 排除）。换句话说：
$$
(\mathrm{TL})\qquad \exists N\ \forall i\ge N\quad Q_i(c_l)=c_l
$$
既推不出，也不比原缺口弱；可数完备性在这里是多余的（因为 $E_l$ 主）。

### 4.4　“用已知固定部分 + $E_l$ 的定义”——具体尝试记录

- **想只用 $E_l$ 的“定义”推出 $c_l$ 小：** $c_l=e^{-1}(b_l)$，$b_l$ 由 $k,d(z),d(E_i)$ 递归而来；没有任何机制迫使 $e^{-1}(b_l)<\delta$。事实上若 $c_l<\delta$，C2 就给出 $b_l=e(c_l)=d(c_l)<\delta$ 与 $b_l>h>\delta$ 的矛盾。**$c_l\ge\delta$ 是结构性的。**
- **把底集 $h$ 换小：** 底集 $h$ 不是自由选的——$b_n\ge k=d(h)>h>\delta$ 的编码要读回 $k$；而 $c_n\ge\delta$ 的证明恰好也用了 $b_n>k>h>\delta$。任何“把 $E_n$ 底集改到 $\lambda<\delta$”的做法都会破坏 $e(\lambda)<\delta$ 与 $b_0>\lambda$ 的搭配（$e$ 合格固定 $\delta$，故 $e(\lambda)<\delta$；若 $b_0<e(\lambda)$ 则 $b_0<\delta$，$k$ 编码读不回来）。**底集不能换成 $<\delta$。**
- **换 $e$ 使 $e(\lambda)$ 很大：** 合格图固定 $\delta$，故对 $\lambda<\delta$ 有 $e(\lambda)<\delta$；不可能大。若用不固定 $\delta$ 的图，$d(\delta)=e(\delta)=\delta$、$d\restriction\delta=e\restriction\delta$、$d(c)=e(c)$（$c<\delta$）全部失去。
- **把 $Q_i$ 换成别的自图来固定 $c_n$：** 要有 $\operatorname{crit}$ 在 $[\delta,h)$ 之外的差……具体说，若要一张自图以 $\alpha\in[\delta,h)$ 为临界点，就必须允许 $\operatorname{crit}\ge\delta$，这与候选 $t$ 的 $\operatorname{crit}<\delta$ 冲突；若要保持 $\operatorname{crit}<\delta$ 而又固定 $c_n$，只能靠 $c_n$ 本身是 $j$-不动点或另有来源。$j$ 的有限迭代给不出（$\operatorname{crit}=\kappa_i<\delta$）。除非另证 $[\delta,h)\subseteq\operatorname{Fix}(j)$，否则不知。
- **让测试避开 $[\delta,h)$：** C2 排除了 $c_n<\delta$。若想改用别的种子使测试点在 $<\delta$：需要 $b$ 的 $e$-原像 $<\delta$，等价于 $b<e(\delta)=\delta$，即把种子编码压到 $\delta$ 以下，这又让最小临界点反证读不回 $k$。
- **让 $x$ 限制在 $V_\delta$（定理 A 的弱化 (A$_\delta$)，§3.3）：** 这条与 $c_n$ 无关，但只把定理 A 的 $x\in V_h$ 量词弱化；**未查**是否够用。

---

## 5　C：把基底高度从 $h$ 换成 $\lambda<\delta$，重写构造

### 5.1　能保住的部分

对任意 $\lambda<\delta$，取 $i$ 使 $\lambda<\kappa_i$，则 $Q_i\restriction V_\lambda=\mathrm{id}$，且 $Q_i(\lambda)=\lambda$（$\lambda<\kappa_i$）。故
$$
\text{对每个 }\lambda<\delta,\ \text{存在 }i_0\ \text{使 }i\ge i_0\Rightarrow Q_i\restriction V_\lambda=\mathrm{id}. \tag{5.1}
$$
这是“$Q_i$ 最终逐点固定 $V_\lambda$”的已证版本。若只关心秩计算与 $V_\lambda$ 内的参数，这一地基稳定。

### 5.2　重写的尝试与失败点

想重走 [AdaptiveCover §2 第 30–38 行](../01_主线/AdaptiveCover.md)：取“使合格图的 $q(\lambda)$ 无界的最小 $\lambda$”，并希望 $\lambda<\delta$。**失败一：任何 $\lambda\le\delta$ 都不是无界高度。** 合格图 $q$ 满足 $q(\delta)=\delta$，且在序数上单调；故
$$
\lambda\le\delta\ \Longrightarrow\ q(\lambda)\le q(\delta)=\delta,
$$
于是 $\{q(\lambda):q\text{ 合格}\}\subseteq\delta+1$ 有界，不能是“无界”。这同时说明了 §2 的“显然 $h>\delta$”：$h\le\delta$ 时 $\{q(h)\}$ 被 $\delta$ 界住。（这里的“无界”按原文是 Ord 无界：$\forall\eta\exists q\,q(\lambda)>\eta$。）

**失败二：候选 $t$ 的“固定 $\delta$”要求 $\delta\in V_\lambda$。** [AdaptiveCover §3 第 59 行](../01_主线/AdaptiveCover.md) 的候选集 $Z$ 是“$V_h$ 上固定 $\delta$ 和 $B$ 各项”的自图 $t$。$V_\lambda$ 只含 $<\lambda$ 的序数，故 $t(\delta)=\delta$ 有意义的前提是 $\delta<\lambda$。取 $\lambda<\delta$ 时 $\delta\notin V_\lambda$，整个 $Z$、以及第 63 行“$r(d(c))=e(t(c))>d(c)$”（$c<\delta$，$d(c)=e(c)$ 依赖 $d\restriction\delta=e\restriction\delta$）都无法表述。

**失败三：两份图“在 $V_\lambda$ 同限制而在 $\lambda$ 处分歧”不够。** [AdaptiveCover §2](../01_主线/AdaptiveCover.md) 第 36–38 行需要
$$
d\restriction V_h=e\restriction V_h=s,\qquad s(V_h)\subseteq V_h,\qquad h<k=d(h)<L=e(h).
$$
若把 $h$ 换成 $\lambda<\delta$：① $s(V_\lambda)\subseteq V_\lambda$ 来自“最小无界高度”的最小性（第 32 行），而 $\lambda$ 不是无界高度（失败一），无此性质；② $d(\lambda),e(\lambda)<\delta$ 但有界，$k,L$ 不封闭（[第 38 行](../01_主线/AdaptiveCover.md) “$k,L$ 封闭”靠初等性把 $\lambda$ 封闭映到 $k,L$ 封闭，$\delta$ 以下可取到封闭序数但 $d(\lambda)$ 未必封闭无保证）；③ 关键等式 $d(c)=e(c)$（$c<\delta$）需要两图在 $\delta$ 以下一致，$V_\lambda$ 上一致只给出在 $\lambda$ 以下一致，$\lambda<c<\delta$ 的 $c$ 无法处置；④ $d(\lambda),e(\lambda)<\delta$ 使“$d(\lambda)$ 无界”失效，无法产生 $k<L$ 分歧至任意高度。
**失败四：$d(z)$ 与 $b_0$ 的规模。** 若底高取 $\lambda<\delta$，则 $E_n=\{A\subseteq\lambda:b_n\in e(A)\}$。$e(A)\subseteq e(\lambda)<\delta$，故须 $b_n<e(\lambda)<\delta$；但 $b_0=\pi(k,d(z))\ge k=d(\lambda)$ 且 $d(z)=d(\pi(R,a))\ge d(a)$，没有 $<\delta$ 的理由（且 $R$ 若保留 $>h+\omega$ 则 $d(z)>h$）。若改小 $b_0$ 去掉 $k$ 编码，又失去最小临界点反证里读回 $k,d(R),d(a),d(u_i)$ 的机制——该机制正是整个矛盾的来源（[第 63 行](../01_主线/AdaptiveCover.md)）。**所以底高 $\lambda<\delta$ 与“编码 $k>h$”不可兼得。**

**失败五：封闭性。** §2 第 32 行同时证明 $h$ 封闭并推出 $\Theta(V_\xi)<h$（$\xi<h$）等，用在许多计数处；换 $\lambda<\delta$ 时若 $\lambda$ 取自 $\delta$ 以下的强极限当然也可封闭，但“最小无界”的最小性全无，$s(V_\lambda)\subseteq V_\lambda$ 等不成立。

### 5.3　结论

把 $h$ 换成 $\lambda<\delta$ 的重写**不能保持 §2 的共同限制、§3 的候选定义、§4 的 $C$ 的绝对计算与 §5 的 $B$ 估计中的任何一条**；其中前两条是被 $\delta$ 的固定性硬性阻止（$\lambda\le\delta\Rightarrow q(\lambda)\le\delta$），后两条被“$\delta\in V_\lambda$ 不成立”与“$k$ 编码需要 $>h$”阻止。**故这条路线失败，且不是技术性缺口。**

---

## 6　E：结论与明确所需的新引理

### 6.1　可走 / 不可走

- **不可走（原结构）**：把“要固定的参数”限制到 $\delta$ 以下（即 $V_\delta$），不足以替代“$Q_i$ 固定 $h$ 及 $h$ 以下”这一步。障碍依次是：(i) 种子 $b_0\ge k>h$，$E_l$ 的底集与种子迫使 $h$ 被固定；(ii) 候选必须固定 $\delta$ 需要 $\delta<h$；(iii) §5 的 $B=\{\xi,\beta\}$ 中 $\xi$ 可 $\ge\delta$、$\beta$ 随之可 $\ge\delta$；(iv) 只知 $Q_i$ 固定 $<\kappa_i$ 不能推 $F_i\in E_l$（需 $Q_i(E_l)=E_l$，又需 $Q_i(u_l)=u_l$）。
- **可走的部分**：$B\subset h$ 可改 $B\subset\delta$（须 $\gamma>\sup B$）；只要 $Z$ 非空，§3 引理 (2) 的其余证明与 $Q_i$ 无关；$R$ 可取 $j$-不动点；若 1.4 成立则 $Q_i(h)=h$（原审计这一点可补）。这些都是边角。
- **“若 1.4 成立”后仍旧的真缺口**：$c_n\in[\delta,h)$ 是否 $j$-不动；等价地 $[\delta,h)$ 的最终固定；等价地尾交引理 (TL)。它们三个由 §4.1–§4.3 证明是**同一件事**。另有定理 A 的 $x\in V_h$ 量词问题（§3.3）。

### 6.2　所需的新引理（按代价从低到高）

1. **【尾交引理 TL ≡ 测试点 $j$-不动】** 由 §4.3，原 TestChain §5 尾交所需的 (TL)$_l$（$\exists N\ \forall i\ge N\ Q_i(c_l)=c_l$）与
   $$
   c_l\in\operatorname{Fix}(j)\qquad(\text{或 }c_l<\delta,\ \text{已被 C2 排除}) \tag{TL}
   $$
   等价；等价地 $[\delta,h)$ 中那列测试点 $c_n$（$n<\omega$）都在 $\operatorname{Fix}(j)$ 里。三者不能互相作为“更弱的替代”，它们是同一命题。现有原文没有证；也不是从 $E_l$ 的可数完备或含尾段推出（$E_l$ 主，可数完备没有用）。
2. **【见证存在引理 L-t】** 对每个 $n<\omega$、$\gamma<\delta$、有限 $B\subset\delta$，存在
   $$
   t:V_h\to V_h\ \text{初等},\quad \operatorname{crit}(t)\in(\gamma,\delta),\quad t(\delta)=\delta,\quad t\restriction B=\mathrm{id},\quad
   t(c_0)=c_0,\ldots,t(c_{n-1})=c_{n-1}. \tag{L-t}
   $$
   （由 C5，$F_t\in E_i$ 就是 $t(c_i)=c_i$。若写 $F_t\in E_i$ 而不写 $c_i$，两者等价。）若此引理成立，[AdaptiveCover §3](../01_主线/AdaptiveCover.md) 第 61–65 行的其余论证（$r=e(t)$、$r$ 固定 $d(B),d(E_i)$、$r(d(u_n))>d(u_n)$、限制到 $V_{d(R)+\omega}$ 沿 $d$ 拉回）可以逐字补完（见 6.3）；$B\subset\delta$ 也因此足够。**这是原来由 $Q_i$ 尾交证的那一步**，现在不能由 $Q_i$ 证（除非 (TL) 成立，即 $c_n\in\operatorname{Fix}(j)$）。
3. **【高临界点自图族】** 对每个 $\alpha<h$，存在某个 $V_\tau$ 的初等自图 $\sigma$ 以 $(\alpha,h)$ 为临界点且固定 $\delta$（从而固定 $V_\alpha$）。若只需固定参数（不是候选 $t$），这能给出 $Q_i$ 之外的高临界点来源；但需注意它与候选的 $\operatorname{crit}<\delta$ 不能同时用；并且它强于 [No-Berkeley 定理](../../large-cardinal-research/berkeley/No-Berkeley.md) 所否定的性质，不能从 $j$ 直接得到。这是 [ReinhardtBridge §4 方向 3](../04_审计/ReinhardtBridge.md) 的另一条。
4. **【弱化定理 A】(A$_\delta$)** 只对 $x\in V_\delta$ 排除预测器 $G$；代价是定理 A 的“$\forall x\in V_h$”量词减弱。需核后续轮（尤其第 8–12 轮）是否只用了 $V_\delta$ 输入（读现有文本看不出：它们写 $x\in V_h$ 或 $V_h$ 参数）。**未查，不建议直接采用。**
5. **【$[\delta,h)\subseteq\operatorname{Fix}(j)$ 或 $h$ 以下全部最终固定】** 即把 $h$ 换成 $j$-固定点之外再要求 $j$ 在 $[\delta,h)$ 上逐点固定；后者显然不对（例 $\delta+\kappa$ 若 $<h$ 被 $j$ 移动）。不可作为修复。

### 6.3　条件性改写（可供后续正式化使用）

把 [AdaptiveCover §3](../01_主线/AdaptiveCover.md) 的引理改成以下形式（**其余证明原样，只把“候选集 $Z$ 非空”列为假设**）：

> **引理 3′（条件版）。** 设 $h,\delta,R,a,d,e$ 如 §2–§3；$n<\omega$，$\gamma<\delta$，有限 $B\subset\delta$ 且 $\sup B<\gamma$。**假设**存在 $t:V_h\to V_h$ 初等，$\operatorname{crit}(t)\in(\gamma,\delta)$，$t(\delta)=\delta$，$t\restriction B=\mathrm{id}$，$F_t\in E_0\cap\cdots\cap E_n$，且取 $c=\min\{\operatorname{crit}(t):t\text{ 如上述}\}$、$t$ 达到 $c$。则
> $$ r=e(t)\text{ 固定 }b_0,\ldots,b_n\Rightarrow r\text{ 固定 }d(R),d(a),d(B),d(\gamma),d(u_0),\ldots,d(u_{n-1}), $$
> 进而 $r(d(u_n))>d(u_n)$，限制并沿 $d$ 拉回后得到
> $$ p:V_{R+\omega}\to V_{R+\omega}\ \text{初等},\quad p\text{ 固定 }\delta,h,R,a,B,\quad p(E_i)=E_i\ (i<n),\quad p(u_n)>u_n,\quad \gamma<\operatorname{crit}(p)<\delta. $$
>
> **证明**逐字照抄原文第 61–65 行；唯一用到“$Z$ 非空且有最小临界点”的是取 $t$ 与 $c$；其余只用 $t(\delta)=\delta$、$t\restriction B=\mathrm{id}$、$d\restriction V_h=e\restriction V_h$、$d\restriction\delta=e\restriction\delta$（后者由 $\delta<h$ 与前者推出）。$\square$

**说明：** 这样写清楚地把“$Q_i$ 固定 $h$ 及所有 $h$ 以下”从“可移动性引理”的证明里隔离出来；剩下的缺口是一个**单独的存在性引理 (L-t)**，而不是散落在多处的固定性断言。这对审计与后续 Lean 形式化都是更干净的接口。

### 6.4　对任务要求的诚实回答

- 方向二**不能**在原文档结构下完成；本报告没有补出 (L-t)、(TL) 或高临界点族，因此**没有**证明 $\mathsf{ZF}(j)$ 不一致，也没有把受影响结论恢复为无条件。
- 若 1.4（$h$ 是 $j$-不动点）被采纳，则 [FixedHeightAudit](../04_审计/FixedHeightAudit.md) 关于“$Q_i(h)=h$ 未证”的部分可以撤销；但 §3 的“所有 $h$ 以下序数最终固定”仍不成立，TestChain §5 的“见证确实存在”仍缺尾交的 (TL) 或 (L-t)。
- 若 1.4 不被采纳（例如对“初等”的一阶化有异议），则连 $h$ 的固定都缺；但这不改变方向二的否定结论。

---

## 附录 A　原文精确错误 / 存疑清单（只记录，未改原文）

| 编号 | 文件:行 | 原文/断言 | 判断 |
|---|---|---|---|
| A1 | 04_审计/FixedHeightAudit.md:19–21 | “$Q_i$ 在 $V_\Gamma$ 内就是 $j^{i+1}$ 的限制。因此 $Q_i(\alpha)=j^{i+1}(\alpha)$ 对任意 $\alpha<\Gamma$” | **错**（按 $Q_i=j^i(j)$）；应为 $\operatorname{crit}=\kappa_i$、$Q_i(\kappa_i)=\kappa_{i+1}$；同一文件第 25 行的“$\alpha<\delta$ 最终固定”是对的，二者不能并存。 |
| A2 | 04_审计/ReinhardtBridge.md:34–38 | 同上公式 | 同 A1 |
| A3 | 01_主线/TestChain.md:113–115 | 同上公式 | 同 A1 |
| A4 | 01_主线/TestChain.md:91 | “每个 $h$ 以下的序数最终都被固定” | **不成立**（只在 $\alpha<\delta$ 成立；$[\delta,h)$ 无保证）。原 §2 的尾列论证不能原样搬到 $h$。 |
| A5 | 04_审计/FixedHeightAudit.md:29–37, 48–54 | “$Q_i(h)=h$ 未证（除非另证 $j(h)=h$）” | 结论方向可保留，但若 $h$ 的 $\delta$-一阶可定义性成立（[work/00_lead_notes.md](00_lead_notes.md) §2），则 $j(h)=h$ 可证，这一条应改写。此由 audit-q 定。 |
| A6 | 01_主线/AdaptiveCover.md:59 | “$Q_i$ 最终固定每个给定序数……对 $h$ 以下各点最终固定” | 前半对（$<\delta$），后半错（$[\delta,h)$）。 |
| A7 | 01_主线/AdaptiveCover.md:90 | “取 $B=\{\xi,\beta\}$” 且只知 $\beta<h$ | 缺 $\beta<\delta$ 的条件；当 $\xi\ge\delta$ 时可 $\beta\ge\delta$（§3.2）。 |
| A8 | 02_覆盖与正规理想分支/FixedTests.md:11,39,41 | “$Q_i$ 固定 $R,a,\delta,h$”“所有充分晚的 $Q_i$ 都固定 $C_b$ 并逐点固定其所有成员” | 依赖 $R,a$ 可固定/$<\delta$；非无条件。 |
| A9 | 01_主线/FixedRanks.md:30,146 | “固定全部有限标记和 $R,h,\delta$”“取固定 $\alpha,h$ 的一张 $Q_i$” | 同 A8；需 $\alpha<\delta$、$h$ 固定（1.4 可补前半，$\alpha$ 无保证）。 |
| A10 | 01_主线/Fibre.md:58 | “$b_n\ge k>h$，而 $e(i)<h$ 对 $i<h$ 成立，故 $E_n$ 确含全部尾段” | **不成立**。按 §1.6 的 C1–C3，$E_n$ 是集中于 $c_n<h$ 的主超滤子，只含 $\alpha\le c_n$ 的尾段 $[\alpha,h)$，不含全部尾段；$\bigcup E_n=\{c_n\}\ne h$。若 $e(h)=e``h$ 与 $e(i)<h$（$i<h$）同时字面成立则 $e(h)\subseteq h$，与 $e(h)=L>h$ 矛盾，故该句至少有一处需修正。 |
| A11 | 01_主线/AdaptiveCover.md:32 | “这里确实有 $s(a)<h$ 对每个 $a<h$” | 若字面成立，则 $e(h)=e``h=\bigcup_{a<h}e(a)\subseteq h$，与第 36 行 $e(h)=L>h$ 冲突。**存疑，需修**（不影响本报告只用的 $d\restriction\delta=e\restriction\delta$）。 |
| A12 | 01_主线/AdaptiveCover.md:48, 59, 90 / TestChain.md:89, 91 | “$E_n\in\mathcal W_h$”“$F_t\in E_n$”“每个 $h$ 以下序数最终固定” | 按 C1–C5，$E_n$ 主于 $c_n\in[\delta,h)$，故这些句子的实质是“$t$ 固定 $c_n$（$n$ 有限）”；$Q_i$ 只能固定 $c_n$ 当 $c_n\in\operatorname{Fix}(j)$，未证。 |

## 附录 B　本文用到的小引理（完整证明）

**B1（$\kappa_i$ 的封闭性）。** 见 §1.2 的引理 D1（$Q_i$ 固定 $V_{\kappa_i}$ 的标准事实 + 满射延拓论证）。要点：若 $f:X\subseteq V_\xi$ 满射到 $\kappa_i$（$\xi<\kappa_i$），则 $Q_i(f)=f$（逐点计算），但元素性给出 $\operatorname{ran}Q_i(f)=\kappa_{i+1}$，矛盾。

**B2（$\xi<\delta\Rightarrow\operatorname{otp}(Y_\xi)<\delta$）。** 见 §1.2 的 D2/D3。要点：取 $\kappa_i>\xi$；$V_\xi$ 的子集不能满射到 $\kappa_i$（B1）；若 $\operatorname{otp}(Y_\xi)\ge\delta\ge\kappa_i$ 则取前 $\kappa_i$ 个得 $V_\xi$ 的子集满射到 $\kappa_i$，矛盾；$\beta\le\operatorname{otp}(Y_\xi)$。

**B3（$j$-不动点可固定）。** 若 $j(\tau)=\tau$ 且 $\tau\in V_\Gamma$，则 $Q_i(\tau)=Q_i(j(\tau))=j^{i+1}(\tau)=\tau$。（用在 1.4 的 $h$ 与 2.2 的 $R$ 上。）【已证】

**B4（测试超滤子是主超滤子）。** 见 §1.6 的 C1–C2：若 $e$ 初等、$e(h)=L$、$b<L$，则 $b=e(c)$（$c<h$ 唯一）且 $\{A\subseteq h:b\in e(A)\}=p_c$；若再有 $b\ge k>h>\delta$ 与 $d\restriction\delta=e\restriction\delta$，则 $c\ge\delta$。

---

## 附录 C　与其它修复方向的关系（仅备注）

- 方向一（把 $h$ 取为 $j$-不动点）：若 $h$ 本来就是 $j$-不动点（见 1.4），则“$Q_i(h)=h$”已成立；但 [FixedHeightAudit §6](../04_审计/FixedHeightAudit.md) 指出的“把 $h$ 换成更高固定点会失去最小性、共同限制要重新证明”仍适用于“想在更大高度测试”的版本。1.4 的 $h$ 不是换来的，是原定义的最小 $h$，所以不受 §6 限制——这一点建议 repair-high 复核。
- 方向三（任意高临界点的集合大小自图）：本报告 §4.4 说明它才能直接固定 $[\delta,h)$；但这不是 $j$ 的有限迭代能给出的（$\operatorname{crit}= \kappa_i<\delta$），需要新定理，且与 [No-Berkeley](../../large-cardinal-research/berkeley/No-Berkeley.md) 所排除的 Berkeley 型假设相邻，须谨慎。
- 方向二剩余的 (L-t)/(TL) 是**唯一**不依赖方向一、方向三的路线；本报告没有能证明它们，只把它精确隔离出来。

---

*本文所有 $Q_i$ 计算均按 §1.1 的读法；若项目最终采用别的读法（$Q_i=j^{i+1}\restriction V_\Gamma$），则 [FixedHeightAudit 第 25 行](../04_审计/FixedHeightAudit.md) 的“$\alpha<\delta$ 最终固定”整句失效，方向二更不可能，需另行重审。*
