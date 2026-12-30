# 任务 B：参数秩严格退缩路线——为什么已有递归只能给出 $m_A(\xi)=\xi$

日期：2026-12-27
范围：第 12 轮测度原子分支，子任务 B（[`work/10_deepseek_parallel_tasks.md`](10_deepseek_parallel_tasks.md) §2.B）
唯一写文件：`work/ds_B_rank_descent.md`

> **边界声明**：本文没有证明 $\mathsf{ZF}(j)$ 不一致，也不声称得到它。
> 文中标「已证」的命题都相对于项目既有定理 BO、BP、BK 的证明（见 §8 依赖清单）；
> 标「条件成立」的命题列出其全部前提；标「未解决」的命题不得当作已证使用。
> 全文不使用选择公理：每一步取像、取最小、取代表都单独说明合法性（§8 末「选择使用核查」）。

---

## 0 结论（摘要）

1. **主线结论：未解决；而且目标命题被证明为与 $A\in\mathcal B_*$ 等价，因而不是一个更弱的充分条件。**
   设 $N\in\mathcal W_h$ 是任意弱正规超滤子（含全部尾段、模 $N$ 退缩 $\Rightarrow$ 模 $N$ 有界）。则对任意 $A\subseteq h$
   $$
   \boxed{\quad A\in\mathcal B_*
   \ \Longleftrightarrow\
   \{\xi<h:m_A(\xi)<\xi\}\in N
   \quad\Longleftrightarrow\quad
   \{\xi<h:m_A(\xi)=\xi\}\notin N .\qquad (\mathrm{T5})}
   $$
   证明只用 [BP] 与 $m_A(\xi)\le\xi$（§5）。所以「在弱正规 $N$ 的大集上严格退缩」**不是**比 $A\in\mathcal B_*$ 更弱的条件，而是恰好等价；[SeparatorLimits §6](../02_覆盖与正规理想分支/SeparatorLimits.md) 把「严格退缩」当作可能独立成立的充分条件，这一读法必须修正。

2. **对 BK 匹配对的每一个分离集合，目标命题为假（已证，模 BO、BP、BK）。**
   BK（以及 BG / ParentTrace §3 关于右投影不同的说明）给出两条不同的右投影 $P\ne Q$，满足 $P\cap\mathcal B_*=Q\cap\mathcal B_*$。任取分离集合 $A\in P\triangle Q$，则 $A\notin\mathcal B_*$（否则 $P(A)=Q(A)$）。由 (T5)，对**每个**弱正规 $N$
   $$
   \{\xi<h:m_A(\xi)=\xi\}\in N,\qquad
   \{\xi<h:m_A(\xi)<\xi\}\notin N .
   $$
   即：任务书要求的「某个弱正规 $N$ 上 $m_A(\xi)<\xi$」对这类 $A$ 是不可能的。若真能证明它，则已直接得到矛盾（与 BK 的 $P,Q$ 在 $\mathcal B_*$ 上相等冲突），也就是完成了 $\mathsf{ZF}(j)$ 不一致性证明。**本路线不是一次可独立推进的归约。**

3. **递归实际给出的定义能力（已证，纯 ZF）。**
   若 $P\triangleleft_h Q$ 由表示 $w$ 见证（$w_i\in\mathcal W_i$ 对 $Q$-几乎所有 $i$），作唯一递归 $i\in A_w\iff A_w\cap i\notin w_i$。则
   $$
   A_w\cap\xi\in\mathrm{OD}(w\restriction\xi)
   \quad(\xi<h),
   \qquad
   \operatorname{rank}(w\restriction\xi)\ge\xi
   \quad(\xi\ \text{无限极限时}\ =\xi),
   \qquad
   \operatorname{rank}(w)=h .
   $$
   因此 $w\restriction\xi$ 本身不是秩 $<\xi$ 的参数；$w\notin V_h$，不能作为 $m_A$ 的参数；$A_w\cap\xi$ 的「自然参数」就落在秩 $\xi$ 上（§3）。

4. **任务书四分法的精确对照（已证，除标注外）。**
   - (1) $A\cap\xi$ 可由 $w\restriction\xi$ 定义：**恒真**，但参数秩 $\ge\xi$，不给出下降。
   - (2) $w\restriction\xi$ 可由秩 $<\xi$ 的参数定义：**蕴含** $m_A(\xi)<\xi$；但对分离集合不能在 $N$-大集上成立；对全部 $\xi$ 成立还会由 (T5) 推出 $A\in\mathcal B_*$，与 BK 矛盾。反向（下降 $\Rightarrow$ (2)）未证明；$A\cap\xi$ 在每个阶段只从 $w_i$ 读取一个比特，因此不能指望从递归得到 (2)（§4、§6）。
   - (3) 只存在逐点参数：**对任意 $A$ 自动成立**（取 $t_i=A\cap i\in V_{i+1}\subseteq V_\xi$ 即可；若 $\xi$ 为极限且 $A=A_w$，还可取 $t_i=w\restriction i\in V_{i+3}\subseteq V_\xi$），它不蕴含 $\xi$ 处的下降；把这些见证打包成 $\langle t_i:i<\xi\rangle$ 的秩 $\ge\xi$（§4）。
   - (4) 存在统一参数或统一代码（落在 $V_h$ 内）：**恰等价于 $A\in\mathcal B_*$**（§4）。若「代码」只在 $V_{h+1}$ 内（如 $C=w$ 或 $C=A$），它总存在但不含秩信息，不能用于 $m_A$。
   - (4$'$) 有界逐点：$\exists\eta<h\,\forall\xi<h\,\exists t\in V_\eta\ (A\cap\xi\in\mathrm{OD}(t))$ 等价于 $\sup_\xi m_A(\xi)<h$ 等价于 $A\in\mathcal B_*$（[BO]）。

5. **反例优先。**
   - 对目标命题的最小反例：BK 匹配对 $P\ne Q$（$P\cap\mathcal B_*=Q\cap\mathcal B_*$）的任意 $A\in P\triangle Q$；由 (T5) 下降在任一弱正规 $N$-大集上失败。
   - 对「逐点参数可打包」的最小反例：任意 $A\notin\mathcal B_*$（BK 分离集合就是）；此时逐点参数 $t_i=A\cap i$ 总在秩 $i$ 上存在，但 $\sup_\xi m_A(\xi)=h$（[BO]）且 $m_A(\xi)=\xi$ 在 $N$-大集上成立（[BP]）。
   - 正例（下降确实发生的情形）：[RightMap](../01_主线/RightMap.md) 定理 P 的主超滤子求和表示，其 $w$ 由序数可定义的退缩函数给出，$w\in\mathrm{OD}(\varnothing)$，于是 $m_{A_w}(\xi)\equiv 0$、$A_w\in\mathcal B_*$，而 $A_w$ 分离对应的两个超滤子——它们因此在 $\mathcal B_*$ 上不同，**不是** BK 匹配对（§6.3）。

---

## 1 记号与约定

未特别说明时在 $\mathsf{ZF}(j)$ 中工作，不使用选择公理。沿用项目既有设定：

- $j:V\to V$ 非平凡初等（初等性只对纯集合语言）；$j$ 的不动点 $\Gamma$ 取足够高；$\delta=\sup_i j^i(\operatorname{crit}(j))$。
- $h>\delta$ 是 [AdaptiveCover](../01_主线/AdaptiveCover.md) §2 的封闭高度：没有 $V_\xi$（$\xi<h$）的子集可满射到 $h$。按 [No-Berkeley §2](../large-cardinal-research/berkeley/No-Berkeley.md)（本地文件）封闭 $h>\omega$ 满足 $\xi+\omega<h$ 对 $\xi<h$。
- $\mathcal W_h$ 是 [No-Berkeley §3](../large-cardinal-research/berkeley/No-Berkeley.md) 的顶层类：$D\subseteq\mathcal P(h)$ 是超滤子且 $h^h/D$ 良序。$D\in\mathcal W_h$ 取作包含全部尾段的（可数完备）超滤子，例如第三轮的任何实际父超滤子。
- 对 $D,E\in\mathcal W_h$：$D\triangleleft_h E$ 表示存在长度 $h$ 的序列 $w$，对 $E$-几乎所有 $i$，$w_i\in\mathcal W_i$（$i$ 上的超滤子，且 $\eta^i/w_i$ 对所有 $\eta<h$ 良序），并且
  $$
  A\in D\quad\Longleftrightarrow\quad
  \{i<h:A\cap i\in w_i\}\in E
  \qquad(A\subseteq h).
  $$
  无效位置按 [No-Berkeley §3](../large-cardinal-research/berkeley/No-Berkeley.md) 的约定填 $\varnothing$；$\varnothing$ 视为没有成员，故 $A\cap i\in\varnothing$ 恒假。见 [No-Berkeley §3](../large-cardinal-research/berkeley/No-Berkeley.md) 第 79–87 行。
- $w\restriction\xi=\{\langle i,w_i\rangle:i<\xi\}$；$w\restriction\xi$ 作为函数参数看待。
- 对 $t\in V_h$，$\mathrm{OD}(t)$ 是可由 $t$ 和有限个**任意序数**参数在 $V$ 中定义（一阶公式）的集合类。序数参数是自由参数，这一点在引理 2.1(iii) 中用到。$\mathrm{OD}(V_h)=\bigcup_{t\in V_h}\mathrm{OD}(t)$（有限个 $V_h$ 参数可打包进一个 $V_h$ 元素，因 $h$ 极限）。
- 固定检验代数（[FixedTests](../02_覆盖与正规理想分支/FixedTests.md) §2、[SeparatorLimits](../02_覆盖与正规理想分支/SeparatorLimits.md) §3）：
  $$
  \mathcal B_*=\{R_0[t]:R_0\subseteq V_h,\ \operatorname{FixPar}(R_0),\ t\in V_h\},
  \qquad
  \mathcal B_*={\mathcal P}(h)\cap\mathrm{OD}(V_h)\quad[\mathrm{BN}].
  $$
- 对 $A\subseteq h$ 与 $\xi<h$（[SeparatorLimits §4](../02_覆盖与正规理想分支/SeparatorLimits.md)）：
  $$
  m_A(\xi)=\min\{\operatorname{rank}(t):t\in V_h,\ A\cap\xi\in\mathrm{OD}(t)\}.
  $$
  由于 $t=A\cap\xi\in V_h$ 可用，集合非空；序数良序给出最小值，无须选择。
- $E_A:=\{\xi<h:m_A(\xi)=\xi\}$，$S_A:=\{\xi<h:m_A(\xi)<\xi\}=h\setminus E_A$（因引理 2.1 有 $m_A(\xi)\le\xi$）。
- $N\in\mathcal W_h$ **弱正规**：$N$ 含全部尾段，且每个模 $N$ 退缩的 $g:h\to h$ 都模 $N$ 有界（即 $\exists\gamma<h$ 使 $\{\xi:g(\xi)<\gamma\}\in N$）。存在性见 [SeparatorLimits §5](../02_覆盖与正规理想分支/SeparatorLimits.md)：在良序 $h^h/D$ 中取最小模 $D$ 无界类，取代表 $f$，$N=f_*D$。

---

## 2 $m_A$ 的结构：已证引理

**引理 2.1（基本界、单调性、后继常值）.** 对任意 $A\subseteq h$ 与任意 $\xi,\eta<h$：

1. $m_A(\xi)\in h$，且 $m_A(\xi)\le\min\{\xi,\operatorname{rank}(A\cap\xi)\}$；
2. $\xi\le\eta\Rightarrow m_A(\xi)\le m_A(\eta)$；
3. $m_A(0)=0$，且 $m_A(\eta+1)=m_A(\eta)$。

**证明.**

1. $A\cap\xi\subseteq\xi$，故 $\operatorname{rank}(A\cap\xi)\le\xi<h$ 且 $A\cap\xi\in V_h$；取 $t=A\cap\xi$ 得 $A\cap\xi\in\mathrm{OD}(t)$，所以定义中的集合非空，最小值存在并 $<h$，且 $\le\operatorname{rank}(A\cap\xi)\le\xi$。最小值的 $<h$ 性来自 $\operatorname{rank}(t)<h$ 对所有 $t\in V_h$。
2. 若 $A\cap\eta\in\mathrm{OD}(t)$，则 $A\cap\xi=\{\alpha<\xi:\alpha\in A\cap\eta\}$ 由 $t$、序数 $\xi$（以及定义 $A\cap\eta$ 的公式与序数参数）定义，故也在 $\mathrm{OD}(t)$。对 $t$ 取最小即得。
3. $A\cap 0=\varnothing\in\mathrm{OD}(\varnothing)$，故 $m_A(0)=0$（取 $t=\varnothing$，秩 0）。为证 $m_A(\eta+1)=m_A(\eta)$：由 (2) 已得 $\ge$。反向：取 $t\in V_h$ 见证 $m_A(\eta)=\operatorname{rank}(t)$，设 $A\cap\eta\in\mathrm{OD}(t)$ 由公式 $\varphi(-,t,\vec\alpha)$ 定义（$\vec\alpha$ 序数）。令 $b=1$ 若 $\eta\in A$，否则 $b=0$；$b$ 是序数（$0$ 或 $1$），属于允许的有限序数参数。则
   $$
   A\cap(\eta+1)=\{\alpha<\eta:\varphi(\alpha,t,\vec\alpha)\}\ \cup\ \{\alpha:\alpha=\eta\ \wedge\ b=1\}
   $$
   由含参数 $t,\vec\alpha,\eta,b$ 的公式定义，故 $A\cap(\eta+1)\in\mathrm{OD}(t)$，从而 $m_A(\eta+1)\le\operatorname{rank}(t)=m_A(\eta)$。$\square$

> 引理 2.1(3) 依赖「序数参数自由」（$b$ 作为序数参数）且只在允许 $t$ 的同时允许——$t$ 未被换掉。这里没有要求 $b$ 能从 $t$ 算出；$m_A$ 的定义本来就在每个 $\xi$ 处允许不同的序数参数。

**推论 2.2.** 记 $\lambda(\xi)$ 为 $\le\xi$ 的最大极限序数（$0$ 计入极限）。则 $m_A(\xi)=m_A(\lambda(\xi))$。从而

- $E_A\subseteq\{0\}\cup\{\text{极限序数}<h\}$；特别地所有非零后继 $\xi$ 都满足 $m_A(\xi)<\xi$（且 $m_A(0)=0$ 只是 $\xi=0$ 的等号）；
- 若 $\xi\in E_A$ 且 $\xi\ne0$，则 $A\cap\xi$ 在 $\xi$ 中**共尾**且 $\operatorname{rank}(A\cap\xi)=\xi$；
- $\sup_{\xi<h}m_A(\xi)=\sup_{\lambda<h,\ \lambda\ \text{极限}}m_A(\lambda)$（$0$ 计入极限），且 $A\notin\mathcal B_*\Rightarrow\sup_{\xi<h}m_A(\xi)=h$（[BO]）。

**证明.** 第一个等式由引理 2.1(3) 对后继步迭代得到。$E_A\subseteq\{0\}\cup$ 极限：若 $\xi=\eta+1$ 则 $m_A(\xi)=m_A(\eta)\le\eta<\xi$，故 $\xi\notin E_A$；而 $m_A(0)=0$。若 $\xi\in E_A$ 为非零极限，则 $m_A(\xi)=\xi\le\operatorname{rank}(A\cap\xi)\le\xi$，故 $\operatorname{rank}(A\cap\xi)=\xi=\sup_{\alpha\in A\cap\xi}(\alpha+1)$，这当且仅当 $A\cap\xi$ 在 $\xi$ 中共尾。最后一条由 [BO]（$A\in\mathcal B_*\iff\sup m_A<h$）与 $\sup m_A\le h$ 得。$\square$

> 检查：推论 2.2 的「所有非零后继都下降」与 [BP] 不冲突，因为 $N$ 可以集中在极限上。事实上由 (T5) 与 BK（$A\notin\mathcal B_*$）得 $E_A\in N$ 且 $E_A\subseteq\{0\}\cup$ 极限；而 $N$ 含全部尾段故 $\{0\}\notin N$（否则 $\{0\}$ 与其补集同在 $N$），于是 $E_A\cap$ 极限 $\in N$，从而 $N$ 含极限集、不含任何非零后继集。这只说明「逐点对每个 $\xi$ 下降」是平凡事实（非零后继承）而非 $N$-大集下降。

---

## 3 递归给出的定义能力

**引理 3.1（对角递归与分离）.** 设 $P,Q\in\mathcal W_h$，$P\triangleleft_h Q$ 由表示 $w$ 见证。则存在唯一 $A_w\subseteq h$ 满足
$$
\xi\in A_w\quad\Longleftrightarrow\quad A_w\cap\xi\notin w_\xi
\qquad(\xi<h).
\tag{3.1}
$$
并且

1. $A_w\in P\iff h\setminus A_w\in Q\iff A_w\notin Q$；特别地 $A_w$ 分离 $P,Q$；
2. 对每个 $\xi<h$，$A_w\cap\xi\in\mathrm{OD}(w\restriction\xi)$，并且这一事实只用 $w\restriction\xi$ 与序数，不需要 $w$ 在 $\ge\xi$ 处的值。

**证明.** 递归定理（ZF，超限递归，不用选择）：对 $\xi<h$ 定义 $F(\xi)=1\iff\{i<\xi:F(i)=1\}\notin w_\xi$。每个 $\xi$ 处 $F\restriction\xi$ 已由 $<\xi$ 阶段唯一确定，故 $F$ 存在且唯一；令 $A_w=\{\xi:F(\xi)=1\}$。由 (3.1) 与求和公式
$$
A_w\in P
\iff \{i<h:A_w\cap i\in w_i\}\in Q
\iff \{i<h:i\notin A_w\}\in Q
\iff h\setminus A_w\in Q,
$$
其中第二步用 $A_w\cap i\in w_i\iff i\notin A_w$（即 (3.1) 取否定，对每个 $i<h$ 成立，包括无效位置 $w_i=\varnothing$：此时 (3.1) 右式 $A_w\cap i\notin\varnothing$ 为真，故 $i\in A_w$）。最后 $Q$ 是超滤子，$h\setminus A_w\in Q\iff A_w\notin Q$。于是 $A_w\in P\iff A_w\notin Q$，故 $P,Q$ 在 $A_w$ 上给出相反答案。第 2 条：在 $V$ 中，「存在唯一的 $f$ 定义域 $\xi$ 满足 $\forall\eta<\xi\,[f(\eta)=1\iff\{i<\eta:f(i)=1\}\notin w_\eta]$」是至多用到 $w\restriction\xi$ 的序数公式（$\xi$ 为序数参数），故 $A_w\cap\xi=\{ \eta<\xi:F(\eta)=1\}$ 由 $w\restriction\xi$ 与序数 $\xi$ 定义。$\square$

**引理 3.2（参数的秩）.** 在引理 3.1 的记号下：

1. 每个 $w_i$ 是 $i$ 上超滤子，$w_i\subseteq\mathcal P(i)\subseteq V_{i+1}$，故 $w_i\in V_{i+2}$、$\operatorname{rank}(w_i)\le i+1$；
2. 对 $0<\xi\le h$，$\xi\le\operatorname{rank}(w\restriction\xi)\le\xi+3$；无限极限 $\xi$ 时 $\operatorname{rank}(w\restriction\xi)=\xi$；
3. $\operatorname{rank}(w)=h$，故 $w\notin V_h$（而 $w\restriction\xi\in V_h$ 对 $\xi<h$，因 $\xi+3<h$）；
4. $\operatorname{rank}(A_w)\le h$；若 $A_w$ 在 $h$ 中无界则 $\operatorname{rank}(A_w)=h$，故 $A_w\notin V_h$。

**证明.** 对 $i<\xi$，$\langle i,w_i\rangle\in w\restriction\xi$ 且 $\operatorname{rank}(\langle i,w_i\rangle)=\max\{i,\operatorname{rank}(w_i)\}+2\ge i+2$，故 $\operatorname{rank}(w\restriction\xi)\ge\sup_{i<\xi}(i+3)=\xi$（$\xi$ 无限；有限 $\xi$ 时 $\operatorname{rank}<\omega\le\xi+3$ 同样成立）。上界：$\operatorname{rank}(\langle i,w_i\rangle)\le i+3$，故 $\operatorname{rank}(w\restriction\xi)\le\sup_{i<\xi}(i+4)$，它在无限极限 $\xi$ 处等于 $\xi$、在后继 $\xi=\eta+1$ 处等于 $\eta+4=\xi+3$。极限 $\xi$ 的下界与上界合得 $=\xi$。$w=w\restriction h$，$h$ 为极限，故 $\operatorname{rank}(w)=h$。$A_w\subseteq h$ 给 $\operatorname{rank}(A_w)\le h$；无界时 $\operatorname{rank}(A_w)=\sup_{\alpha\in A_w}(\alpha+1)=h$。$\square$

**引理 3.3（条件 (2) 蕴含下降）.** 设 $A=A_w$ 如上。若存在 $t\in V_h$ 使 $\operatorname{rank}(t)<\xi$ 且 $w\restriction\xi\in\mathrm{OD}(t)$，则 $m_A(\xi)\le\operatorname{rank}(t)<\xi$。

**证明.** 由引理 3.1(2)，$A\cap\xi$ 由 $w\restriction\xi$ 与序数 $\xi$ 定义；再把 $w\restriction\xi$ 的定义代入（$\mathrm{OD}(t)$ 对定义替换封闭），得 $A\cap\xi\in\mathrm{OD}(t)$。故 $m_A(\xi)\le\operatorname{rank}(t)<\xi$。$\square$

**注 3.4（反向不是显然的，且信息量不对等）.** 反向「$m_A(\xi)<\xi\Rightarrow$ 存在秩 $<\xi$ 的 $t$ 使 $w\restriction\xi\in\mathrm{OD}(t)$」未证明。递归在阶段 $i$ 只用 $w_i$ 的一个比特（$A_w\cap i\in w_i$ 与否）；$A_w\cap\xi$ 只承载 $\xi$ 个比特，而 $w\restriction\xi$ 是 $\xi$ 个 $i$ 上超滤子的整列。因此不能指望从 $A_w$ 的低秩定义反推出 $w\restriction\xi$ 的低秩定义。本文不声称该反向，也不把它当作缺口之外的东西。

**注 3.5（$w\notin V_h$ 的意义）.** $m_A$ 的参数域是 $V_h$；$w$ 以及 $A_w$ 本身（无界时）都有秩 $h$，不在参数域中。这就是 [SeparatorLimits §6](../02_覆盖与正规理想分支/SeparatorLimits.md) 说「不能用 $A_w$ 自身作低秩参数」的秩论理由：$A\cap\xi$ 的小参数只能从 $<\xi$ 的层里来，而 $w\restriction\xi$ 恰好在秩 $\xi$。

---

## 4 四种「低秩」概念的分层（任务书要求的区分）

以下固定 $A\subseteq h$（在 (1)(2) 处 $A=A_w$ 由表示 $w$ 给出），$\xi<h$。

| 概念 | 精确内容 | 与 $m_A(\xi)<\xi$ 的关系 | 现状 |
|---|---|---|---|
| (1) | $A\cap\xi\in\mathrm{OD}(w\restriction\xi)$ | 只给 $m_A(\xi)\le\operatorname{rank}(w\restriction\xi)\le\xi+3$（极限 $\xi$ 时 $=\xi$） | 已证，恒真（引理 3.1(2)、3.2） |
| (2) | $\exists t\in V_h\,[\operatorname{rank}(t)<\xi\ \wedge\ w\restriction\xi\in\mathrm{OD}(t)]$ | $\Rightarrow m_A(\xi)<\xi$ | 蕴含已证（引理 3.3）；对分离集合在 $N$-大集上假（§5）；是否可能对个别 $\xi$ 成立未定 |
| (3) | $\forall i<\xi\,\exists t_i\in V_\xi\ (A\cap i\in\mathrm{OD}(t_i))$ | **不**蕴含 $\xi$ 处下降 | 对任意 $A$、任意 $\xi$ 自动成立（见下） |
| (4) | $\exists t\in V_h\,\exists\varphi\,\exists\vec\alpha\ \forall\xi<h\,\forall\alpha<\xi\ [\alpha\in A\cap\xi\iff\varphi(\alpha,\xi,t,\vec\alpha)]$ | $\iff A\in\mathcal B_*\iff$ 全局有界 $\Rightarrow$ 尾部处处下降 | 等价已证（命题 4.2） |
| (4$'$) | $\exists\eta<h\,\forall\xi<h\,\exists t\in V_\eta\ (A\cap\xi\in\mathrm{OD}(t))$ | $\iff \sup_\xi m_A(\xi)<h\iff A\in\mathcal B_*$ | 已证，[BO] |

**命题 4.1（(3) 是自动的，因而不能推出下降）.** 对任意 $A\subseteq h$、任意 $\xi<h$：

- $\forall i<\xi\ \exists t_i\in V_\xi\ (A\cap i\in\mathrm{OD}(t_i))$ 成立；
- 若 $A=A_w$ 且 $\xi$ 为极限，则还可取 $t_i=w\restriction i\in V_\xi$（因 $i+3<\xi$），仍得 $A\cap i\in\mathrm{OD}(t_i)$；
- 但若 $\xi$ 无限，任何打包 $\langle t_i:i<\xi\rangle$ 的秩都 $\ge\xi$，故不是 $V_\xi$ 的参数。

**证明.** 取 $t_i=A\cap i$：$A\cap i\subseteq i$ 给 $t_i\in V_{i+1}\subseteq V_\xi$（$i<\xi$），而 $A\cap i\in\mathrm{OD}(A\cap i)$。对第二句，引理 3.1(2) 给 $A\cap i\in\mathrm{OD}(w\restriction i)$；引理 3.2(2) 给 $\operatorname{rank}(w\restriction i)\le i+3<\xi$（用 $\xi$ 极限、$i<\xi$），故 $t_i=w\restriction i\in V_\xi$ 可用。**打包**：对 $i<\xi$，$\operatorname{rank}(t_i)\ge i$（$A\cap i\subseteq i$ 且 $t_i$ 有 $i$ 个以下的元素时；一般 $\operatorname{rank}(t_i)\ge\sup_{\alpha\in A\cap i}(\alpha+1)$），于是
$$
\operatorname{rank}(\langle t_i:i<\xi\rangle)=\sup_{i<\xi}(\max\{i,\operatorname{rank}(t_i)\}+2)+1\ \ge\ \sup_{i<\xi}(i+2)=\xi
$$
（$\xi$ 无限），故打包不属于 $V_\xi$。$\square$

> 结论：(3) 对每个 $A$ 都成立，因而**任何**把 (3) 直接升级为「$\xi$ 处下降」的论证都必然是错的。真正的问题只有打包：是否存在一个有秩 $<\xi$ 的统一对象把逐点见证收拢。注意这里的「打包」即使秩为 $\xi$ 也已不是 $V_\xi$ 的参数；要下降，需要的是秩 $<\xi$ 的统一对象，而不仅是把逐点见证合并。

**命题 4.2（(4) 等价于 $\mathcal B_*$）.** 对 $A\subseteq h$，以下等价：

1. $A\in\mathcal B_*$；
2. $\exists t\in V_h\ (A\in\mathrm{OD}(t))$；
3. 存在 $t\in V_h$、公式 $\varphi$ 与有限序数元组 $\vec\alpha$，使对一切 $\xi<h$、$\alpha<\xi$ 有 $\alpha\in A\cap\xi\iff\varphi(\alpha,\xi,t,\vec\alpha)$；
4. $\exists\eta<h\,\forall\xi<h\,\exists t\in V_\eta\ (A\cap\xi\in\mathrm{OD}(t))$；
5. $\sup_{\xi<h}m_A(\xi)<h$。

**证明.** (1)$\Leftrightarrow$(2)：[BN] 给 $\mathcal B_*={\mathcal P}(h)\cap\mathrm{OD}(V_h)$；有限个 $V_h$ 参数打包成一个 $t\in V_h$；反向 $\mathrm{OD}(t)\subseteq\mathrm{OD}(V_h)$。 (2)$\Rightarrow$(3)：$A\in\mathrm{OD}(t)$ 的定义只用到 $A$ 的成员关系，即存在 $\varphi$ 使 $\alpha\in A\iff\varphi(\alpha,t,\vec\alpha)$；对 $\alpha<\xi$ 即得；$\xi$ 出现在公式中作为序数参数。 (3)$\Rightarrow$(2)：取 $\xi=\alpha+1$ 得 $\alpha\in A\iff\varphi(\alpha,\alpha+1,t,\vec\alpha)$，故 $A\in\mathrm{OD}(t)$。 (4)$\Rightarrow$(5)：若 $\forall\xi\exists t\in V_\eta$ 使 $A\cap\xi\in\mathrm{OD}(t)$，则 $m_A(\xi)\le\operatorname{rank}(t)<\eta$，故 $\sup_\xi m_A(\xi)\le\eta<h$。 (5)$\Rightarrow$(4)：取 $\eta=\sup_\xi m_A(\xi)+1<h$（$h$ 极限），则每个 $\xi$ 有 $t\in V_\eta$ 见证 $m_A(\xi)$。 (1)$\Leftrightarrow$(5)：[BO]。$\square$

> 注意 (4) 的「统一 $\eta$」不可去掉：若 $\eta$ 随 $\xi$ 变化，就是 (3) 的逐点情形（自动成立），与 (4) 完全不同。这正是 [BO] 证明中「统一 $\eta<h$」的作用。

**注 4.3（统一代码）.** 若存在 $C\in V_h$ 与统一公式使每个 $A\cap\xi$ 由 $(C,\xi)$ 算出，则 $A\in\mathrm{OD}(C)\subseteq\mathrm{OD}(V_h)$，由命题 4.2 得 $A\in\mathcal B_*$。若「代码」只在 $V_{h+1}$ 内（例如 $C=w$ 或 $C=A$，或任何定义域为 $h$ 的函数），它总存在（$\operatorname{rank}(C)\ge h$），但命题 4.2 的 (2) 不成立，不能给出任何 $m_A$ 的界。$h$ 这个分界是本质的：$w$ 与 $A_w$ 的秩都是 $h$（引理 3.2），恰好差一层。

---

## 5 关键定理：弱正规 $N$ 上的严格退缩 $\iff A\in\mathcal B_*$

**定理 5.1.** 设 $N\in\mathcal W_h$ 弱正规。则对任意 $A\subseteq h$
$$
\boxed{\quad A\in\mathcal B_*
\ \Longleftrightarrow\
S_A:=\{\xi<h:m_A(\xi)<\xi\}\in N
\ \Longleftrightarrow\
E_A:=\{\xi<h:m_A(\xi)=\xi\}\notin N .\quad}
$$

**证明.** [BP]（[SeparatorLimits §5](../02_覆盖与正规理想分支/SeparatorLimits.md)）断言
$$
A\notin\mathcal B_*\quad\Longleftrightarrow\quad E_A\in N .
$$
由引理 2.1，$m_A(\xi)\le\xi$ 对所有 $\xi$ 成立，故 $S_A=h\setminus E_A$。$N$ 是超滤子，所以 $E_A\in N\iff S_A\notin N$。于是
$$
A\notin\mathcal B_*\iff E_A\in N\iff S_A\notin N,
$$
两边取否定（经典逻辑）得 $A\in\mathcal B_*\iff S_A\in N$；再由 $E_A\in N\iff S_A\notin N$ 得第二个等价。$\square$

**推论 5.2（BK 匹配对的分离集合）.**
设 $P,Q\in\mathcal W_h$，$P\ne Q$，且 $P\cap\mathcal B_*=Q\cap\mathcal B_*$（BK 给出的不同右投影即如此；用 [BK] 的两个框与 [BG]/ParentTrace §3 关于右投影不同的说明）。则对任意 $A\in P\triangle Q$：

1. $A\notin\mathcal B_*$；
2. 对每个弱正规 $N$，$E_A\in N$ 且 $S_A\notin N$；即**不存在弱正规 $N$ 使 $\{m_A(\xi)<\xi\}\in N$**；
3. $\sup_{\xi<h}m_A(\xi)=h$（[BO]）；$E_A\subseteq\{0\}\cup$ 极限序数（推论 2.2）；且 $A$ 在 $h$ 中无界。

**证明.** 1. 若 $A\in\mathcal B_*$，则 $P(A)=Q(A)$（$P,Q$ 在 $\mathcal B_*$ 上一致），与 $A\in P\triangle Q$ 矛盾。2. 由 1 与定理 5.1。3. 由 1 与 [BO]；$E_A\subseteq\{0\}\cup$ 极限由推论 2.2。无界性：若 $A\subseteq\gamma<h$，则 $\operatorname{rank}(A)\le\gamma<h$，故 $A\in V_h$；又 $A\in\mathrm{OD}(A)$，于是 $A\in\mathcal B_*$（命题 4.2 的 (2)），与 1 矛盾。故 $A$ 无界，$\operatorname{rank}(A)=h$。$\square$

**推论 5.3（$w\restriction\xi$ 在 $N$-大集上不是低秩可定义的）.** 若 $A=A_w\notin\mathcal B_*$，则对每个弱正规 $N$
$$
\{\xi<h:\forall t\in V_\xi\ (w\restriction\xi\notin\mathrm{OD}(t))\}\in N .
$$
**证明.** 若 $\xi$ 不在左侧集合，则存在 $t\in V_\xi$ 使 $w\restriction\xi\in\mathrm{OD}(t)$，由引理 3.3 得 $m_A(\xi)<\xi$，即 $\xi\in S_A$。故左侧集合的补集包含于 $S_A\notin N$，从而左侧集合 $\in N$。$\square$

**注 5.4（对 [SeparatorLimits §6](../02_覆盖与正规理想分支/SeparatorLimits.md)「剩余问题」的定位）.** §6 说「若能对 BK 中某一对候选给出任意分离集合，使其 $m_A$ 在一个弱正规超滤子的大集上严格退缩，就能排除该原子情形」。由定理 5.1，这个「充分条件」恰好等价于 $A\in\mathcal B_*$；而 BK 匹配的分离集合满足 $A\notin\mathcal B_*$。所以：

- 该条件不是比「$A\in\mathcal B_*$」更弱、可独立攻克的中间目标，而就是它的等价写法；
- 对 BK 的分离集合，该条件**为假**（定理 5.1 + 推论 5.2），因此不能作为「尚未证明」的充分条件来堆叠推导；
- 如果哪天真证明了它，得到的不是「排除原子情形」这一中间进展，而是直接的矛盾（$A\in\mathcal B_*$ 与 $P\cap\mathcal B_*=Q\cap\mathcal B_*$ 冲突），即 $\mathsf{ZF}(j)$ 不一致的完整证明。

---

## 6 反例与实例（反例优先）

### 6.1 目标命题的最小反例：BK 匹配对

由 [BK]（在原子情形、删去一个小族之后），对每条剩余真实序列有无穷多步落在序型至少 $\chi$ 的右秩类 $L_s(y)$ 中；对每个 $z\in L_s(y)$ 存在 $W'$ 满足 $l_*W'=D$、$W'\cap\mathcal B_*=W\cap\mathcal B_*$、$(r_*W')\cap\mathcal B_*=(r_*W)\cap\mathcal B_*$。因 $\operatorname{otp}L_s(y)\ge\chi\ge 2$，可取 $z\in L_s(y)$ 使 $z\ne y$（$y$ 自身属于 $L_s(y)$）。由 $W'\in W_{u,z}$ 与 $W\in W_{u,y}$ 按 $W_{u,z}$ 的定义（[MatchedSuccessors §1](../02_覆盖与正规理想分支/MatchedSuccessors.md)）有 $\rho_h(r_*W')=z\ne y=\rho_h(r_*W)$，秩不同的超滤子不同，故 $P:=r_*W'\ne Q:=r_*W$，且 $P\cap\mathcal B_*=Q\cap\mathcal B_*$。任取 $A\in P\triangle Q$。由推论 5.2：$A\notin\mathcal B_*$，且对每个弱正规 $N$，$E_A\in N$、$S_A\notin N$。

**这就是对「存在弱正规 $N$ 使 $m_A(\xi)<\xi$ 在 $N$-大集上成立」的最小反例**：它的全部假设就是 BK 的原子情形假设；结论是目标命题为假。若想保留目标命题，就必须放弃 BO、BP 或 BK 中至少一个（见 §9 缺口）。

### 6.2 对「逐点参数可打包」的最小反例

取任意 $A\notin\mathcal B_*$（6.1 的 $A$ 即是）。则：

- 对每个 $\xi<h$、每个 $i<\xi$，$t_i=A\cap i$ 给出 $A\cap i\in\mathrm{OD}(t_i)$ 且 $\operatorname{rank}(t_i)\le i<\xi$；即 (3) 在每处都成立；
- 但 $\sup_\xi m_A(\xi)=h$（[BO]），且对每个弱正规 $N$ 有 $E_A\in N$（[BP]）。

所以任何「逐点 $\Rightarrow$ 统一」的推理都必须额外给出打包机制；现有假设不提供任何这样的机制。打包 $\langle t_i:i<\xi\rangle$ 的秩 $\ge\xi$（命题 4.1 证明）。

### 6.3 正例：下降确实发生的情形（RightMap 的序数可定义表示）

[RightMap §3 定理 P](../01_主线/RightMap.md) 中，$y<x$（$x,y\in I_h=[h,H(h))$）时，证明构造 $f$ 并在种子处得 $e(f)(d(x))=d(y)<d(x)$，于是「$f$ 模 $D_x$ 退缩，以相应主超滤子作求和表示得 $D_y\triangleleft D_x$」。这里：

- $f$ 由以下数据序数定义：$h,\delta$，有限序数集 $B$，$x$，以及 $y$ 在 $\widehat C_B(\{x\})$ 中的位置 $\xi$（全是序数或有限序数集）；定义中只用序数参数与 $V_{R(s)}$ 的满足关系（可定义）。故 $f\in\mathrm{OD}(\varnothing)$。
- 取 $w_i=p_{f(i)}=\{A\subseteq i:f(i)\in A\}$ 当 $f(i)<i$，否则 $w_i=\varnothing$。则 $w$ 由 $f$ 与序数定义，$w\in\mathrm{OD}(\varnothing)$；且 $w_i\in\mathcal W_i$（主超滤子商与 $\eta$ 同构）；求和公式给出 $D_y\triangleleft D_x$（$f_*D_x=D_y$，$f(i)<i$ 于 $D_x$-大集）。
- 由引理 3.1 的存在唯一性，$A_w\in\mathrm{OD}(\varnothing)$（对序数可定义的运算作超限递归）；于是 $A_w\cap\xi\in\mathrm{OD}(\varnothing)$ 对所有 $\xi$，$m_{A_w}(\xi)=0$（取 $t=\varnothing$）。下降处处成立。
- 但 $A_w\in\mathrm{OD}(\varnothing)\subseteq\mathcal B_*$，而 $A_w$ 分离 $D_x$ 与 $D_y$，故 $D_x,D_y$ 在 $\mathcal B_*$ 上**不同**。所以 $(D_x,D_y)$ 不可能是 BK 匹配对（BK 要求 $\cap\mathcal B_*$ 相等）。

**这个正例说明**：只要表示 $w$ 是序数可定义的（更一般地，只要 $A_w$ 落在 $\mathcal B_*$），下降是平凡且处处成立的；但此时两个超滤子必然在 $\mathcal B_*$ 上已被分开。**下降与「在 $\mathcal B_*$ 上已经分开」是同一件事**（定理 5.1 的实质内容），因此它在 BK 匹配对处不可能出现。

### 6.4 为什么两图递归不提供 (2) 或 (4)

- 两图递归在阶段 $\xi$ 使用的对象：$d\restriction V_\xi$、$e\restriction V_\xi$（函数定义域 $V_\xi$，秩 $\ge\xi$）、$W\cap V_\xi$ 型的数据（秩 $\xi+O(1)$）、以及 $V_h$ 上的见证限制（$V_{\xi}$ 上的截段秩 $\sim\xi$）。这些都不是 $V_\xi$ 的元素。
- 能放进 $V_\xi$ 的数据是 $d,e,w$ 在 $<\xi$ 层的截段。它们是否决定 $A\cap\xi$ 是「局部性」问题；BK/BF 的记录对 $t\in V_h$ 作全称/存在量化（记录 $T_{s,z,\beta}(W')$ 是 $V_h$ 的子集），不是由有界数据决定的。
- 若对分离集合 $A=A_w$，某个秩 $<\xi$ 的对象（或统一代码）能决定 $A\cap\xi$，则由 (T5) 该现象不能在 $N$-大集上发生。故「两图递归给出低秩参数」不可能是普遍事实；要么它只给出 $N$-零集上的下降，要么它本身就是矛盾（$A\in\mathcal B_*$）。

---

## 7 精确命题（量词与参数域）

以下全部在 $\mathsf{ZF}(j)$ 中，$h$ 为封闭高度，$\mathcal W_h$ 如 §1。

- **P1（引理 2.1）** $\forall A\subseteq h\ \forall\xi,\eta<h$：$m_A(\xi)\in h$、$m_A(\xi)\le\min\{\xi,\operatorname{rank}(A\cap\xi)\}$；$\xi\le\eta\Rightarrow m_A(\xi)\le m_A(\eta)$；$m_A(0)=0$ 且 $m_A(\eta+1)=m_A(\eta)$。已证（纯 ZF）。
- **P2（引理 3.1）** $\forall P,Q\in\mathcal W_h\ \forall w$（$w$ 见证 $P\triangleleft_h Q$）：$\exists!A_w\subseteq h\ \forall\xi<h\,[\xi\in A_w\iff A_w\cap\xi\notin w_\xi]$；并且 $A_w\in P\iff h\setminus A_w\in Q$；$\forall\xi<h\,(A_w\cap\xi\in\mathrm{OD}(w\restriction\xi))$。已证（纯 ZF）。
- **P3（引理 3.2）** 在上述记号下 $\forall\xi\in(0,h]$：$\xi\le\operatorname{rank}(w\restriction\xi)\le\xi+3$；极限 $\xi$ 时 $=\xi$；$\operatorname{rank}(w)=h$；$w\notin V_h$、$A_w\notin V_h$（若 $A_w$ 无界）。已证（纯 ZF）。
- **P4（命题 4.2）** $\forall A\subseteq h$：$A\in\mathcal B_*\iff\exists t\in V_h(A\in\mathrm{OD}(t))\iff$（存在统一公式表出所有 $A\cap\xi$）$\iff\exists\eta<h\forall\xi<h\exists t\in V_\eta(A\cap\xi\in\mathrm{OD}(t))\iff\sup_{\xi<h}m_A(\xi)<h$。已证（模 [BN]、[BO]；[BN]/[BO] 见依赖清单）。
- **P5（定理 5.1）** $\forall A\subseteq h\ \forall N\in\mathcal W_h$（$N$ 弱正规）：$A\in\mathcal B_*\iff\{\xi<h:m_A(\xi)<\xi\}\in N$。已证（模 [BO]、[BP]）。
- **P6（推论 5.2）** $\forall P,Q\in\mathcal W_h$（$P\ne Q$，$P\cap\mathcal B_*=Q\cap\mathcal B_*$）$\forall A\in P\triangle Q\ \forall N$（弱正规）：$A\notin\mathcal B_*$，$\{\xi:m_A(\xi)=\xi\}\in N$，$\{\xi:m_A(\xi)<\xi\}\notin N$。已证（模 [BK]、[BO]、[BP]）。
- **P7（推论 5.3）** $\forall P,Q,w$（$P\triangleleft_h Q$ 由 $w$ 见证）若 $A_w\notin\mathcal B_*$，则 $\forall N$ 弱正规：$\{\xi<h:\forall t\in V_\xi\,(w\restriction\xi\notin\mathrm{OD}(t))\}\in N$。已证（模 [BP]、[BO]）。
- **P8（正例，§6.3）** 在 [RightMap] 定理 P 的 $y<x$ 情形，存在 $D_y\triangleleft_h D_x$ 的表示 $w\in\mathrm{OD}(\varnothing)$，使 $m_{A_w}(\xi)=0$ 对所有 $\xi<h$，且 $A_w\in\mathcal B_*$ 分离 $D_x,D_y$。已证（模 [RightMap 定理 P]）。
- **U1（未解决）** 是否存在 $A\subseteq h$、$A\notin\mathcal B_*$ 使 $S_A$ 共尾（甚或含 club）？[BP] 只给出 $S_A\notin N$。
- **U2（未解决）** 对 $A=A_w$，是否有 $m_A(\xi)<\xi\Rightarrow w\restriction\xi$ 可被某个秩 $<\xi$ 的参数定义？（§3 注 3.4：反向未证。）

---

## 8 依赖清单

| 依赖 | 内容 | 用在哪里 | 是否使用选择 |
|---|---|---|---|
| [SeparatorLimits §4](../02_覆盖与正规理想分支/SeparatorLimits.md) | $m_A$ 定义；定理 BO（$A\in\mathcal B_*\iff\sup_\xi m_A(\xi)<h$） | 推论 2.2、命题 4.2、定理 5.1、推论 5.2 | BO 的证明按原文：只作序数最小化/反射/尾段，无选择 |
| [SeparatorLimits §3](../02_覆盖与正规理想分支/SeparatorLimits.md) | 定理 BN：$\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h)$，且秩界 $<\max(\eta,\delta)+\omega$ | 命题 4.2 | BN 原文：标记/计数，无选择 |
| [SeparatorLimits §5](../02_覆盖与正规理想分支/SeparatorLimits.md) | 弱正规 $N$ 的存在（$f_*D$）；推论 BP | 定理 5.1、推论 5.2/5.3 | 需要 $h^h/D$ 良序（$\mathcal W_h$ 定义的一部分）；在非空集合类中取代表 $f$ 是单次存在实例化，不是 AC |
| [FixedTests §1–§2](../02_覆盖与正规理想分支/FixedTests.md) | BH（$\mathrm{FixPar}$）、$\mathcal B_*$ 定义 | BO/BN 的证明链 | 原文：有限反射、$Q_i$ 固定性（第 14 轮定理 T），不用 AC |
| [UniversalTrace §3](../02_覆盖与正规理想分支/UniversalTrace.md) | 定理 BK：匹配候选的 $W'\cap\mathcal B_*=W\cap\mathcal B_*$、$(r_*W')\cap\mathcal B_*=(r_*W)\cap\mathcal B_*$ | 推论 5.2、§6.1 | 原文：测度/HOD 计数；不引入选择 |
| [UniversalTrace §3](../02_覆盖与正规理想分支/UniversalTrace.md)、[ParentTrace §3](../02_覆盖与正规理想分支/ParentTrace.md) | BG/ParentTrace 的「右投影确实不同」（除至多一个） | §6.1 取 $P\ne Q$ | 原文 |
| [RightMap §2–§3](../01_主线/RightMap.md) | 定理 O/P；$D_y\triangleleft D_x$ 的主超滤子表示 | 命题 P8、§6.3 | 原文：用 $Q_i$ 固定性 |
| [No-Berkeley §3](../large-cardinal-research/berkeley/No-Berkeley.md)（本地） | $\mathcal W_h$、$\triangleleft_h$、表示 $w$、无效位填 $\varnothing$ | §1、引理 3.1 | 原定义 |
| 纯 ZF | 超限递归定理；序数良序；秩；替换/分离 | 引理 2.1、3.1、3.2 | 均不用 AC；每个「取最小」是序数良序，「取代表」是单次存在实例化 |

**选择使用核查.** 全文唯一涉及"从非空族取元素"的地方是 §1 中弱正规 $N$ 的构造（从最小类中取一个代表 $f$）：这是在**一个**非空集合（该等价类，$\subseteq h^h$）中取元素，由一阶逻辑存在实例化给出，不是选择公理，也不形成对族的选择函数。$m_A$ 取最小值用序数良序。递归用 ZF 超限递归定理。$N=f_*D$ 的定义只用分离。**没有**使用 AC、DC、HOD 良序或外部选择。

---

## 9 缺口（不可用「显然」替代）

1. **未解决主线问题**：本文没有证明 $\mathsf{ZF}(j)$ 不一致。定理 5.1 是「目标命题 $\iff A\in\mathcal B_*$」的等价，而不是新的不一致性证明。
2. **定理 5.1 条件性**：它依赖 [BO] 与 [BP]。若 [BO]（其链为 BN、BM、BL、BH 与反射/固定性）或 [BP]（弱正规性与尾段论证）有错，等价就失效。BP 的接口正由子任务 C 审计；若 C 找到反例，需重写 §5。本文按项目既有状态采用它们为已证。
3. **要证的目标对分离集合为假**（推论 5.2）：本文没有、也不能在既有假设下证明它；任何证明必须牺牲 [BO]/[BP]/[BK] 之一，或证明 $\mathsf{ZF}(j)$ 不一致。
4. **表示的存在性**：[SeparatorLimits §6] 的前提「$P\triangleleft_h Q$ 有表示」对 BK 匹配对未证明（子任务 A）。本文的结论不依赖表示存在：定理 5.1 对任意 $A$ 成立，推论 5.2 对任意 $A\in P\triangle Q$ 成立。
5. **反向 U2**（$m_A(\xi)<\xi\Rightarrow w\restriction\xi$ 低秩可定义）未解决；本文只证了 (2)$\Rightarrow$下降。不要把「按递归只用到 $w\restriction\xi$」误写成「下降 $\Rightarrow w\restriction\xi$ 低秩可定义」。
6. **U1**：$S_A$ 对 $A\notin\mathcal B_*$ 能否共尾/含 club，未解决。[BP] 只给 $S_A\notin N$，这不排除共尾。
7. **两图递归的局部性**：本文 §6.4 只是障碍说明，不是定理。没有证明「任何由 $d,e$ 在 $<\xi$ 层的截段定义的参数都不能定义 $A\cap\xi$」；相反，若这种局部性对共尾多 $\xi$ 成立，由 (T5) 会推出 $A\in\mathcal B_*$，所以它本身就是要证的目标。
8. **没有给出 $\mathsf{ZF}(j)$ 的失败模型**（其存在性正是不一致性问题），因此「失败模型」一栏只能给出假设条件下的最小反例（BK 匹配对，§6.1）。
9. **形式化**：本文的引理 2.1、5.1 未在 Lean 中形式化；现有 Lean 文件是抽象命题，不验证 $h$、$j$、$N$、$\mathcal B_*$。

---

## 10 下一步（≤3 条）

1. **改写 [SeparatorLimits §6] 的「剩余问题」（由 lead 合并，别改原文）**：把「若能…严格退缩，就能排除该原子情形」改为定理 5.1 的等价表述——「严格退缩 $\iff A\in\mathcal B_*$；对 BK 分离集合该条件为假」。这能防止后续轮次继续把「严格退缩」当成独立的中间目标，或把它误报为新结果。
2. **与子任务 A 联动，把搜索目标换成「统一低秩代码」**：对 BK 匹配对的候选 $P,Q$，检查是否存在可由 $V_h$ 参数（或由两图递归在 $V_h$ 内可定义的代码）**一致**定义的表示 $w$；若存在，则由命题 4.2/推论 5.2 立刻得 $A_w\in\mathcal B_*$ 与 $P\cap\mathcal B_*=Q\cap\mathcal B_*$ 冲突，这是所需的反证；若不存在，在 A 的报告中写明「任何表示都不能一致低秩定义」，从而 §6 的路线终止。
3. **审计并形式化接口**：与子任务 C 对齐 [BP] 的弱正规性/尾段论证；把引理 2.1（后继常值）与定理 5.1 的抽象版本加入 Lean 回归测试（不声称形式化 $j,h,N$ 的存在性）。

---

## 11 附录：自查与常见误读

**A. 「所有非零后继都下降」为什么不是矛盾.** 引理 2.1(3) 给 $m_A(\eta+1)=m_A(\eta)\le\eta<\eta+1$，所以 $S_A$ 包含全部非零后继（而 $m_A(0)=0$）。但 [BP] 只要求 $E_A\in N$，而 $N$ 可以集中在极限序数上：由 BK 的 $A\notin\mathcal B_*$ 与 (T5) 得 $E_A\in N$，且 $E_A\subseteq\{0\}\cup$ 极限，故这样的 $N$ 含极限集、不含非零后继集。因此「每个非零后继 $\xi$ 都有 $m_A(\xi)<\xi$」与「$N$-大集上 $m_A(\xi)=\xi$」相容。

**B. 「用 $A\cap\xi$ 本身作参数」为什么只给 $m_A(\xi)\le\xi$.** $\operatorname{rank}(A\cap\xi)\le\xi$，取 $t=A\cap\xi$ 给出 $m_A(\xi)\le\operatorname{rank}(A\cap\xi)\le\xi$；要得到 $<\xi$ 需要的是**另一个**秩 $<\xi$ 的参数，这正是问题所在（[SeparatorLimits §4] 已说明）。

**C. 「$\mathcal B_*$ 上一致」的准确含义.** $P\cap\mathcal B_*=Q\cap\mathcal B_*$ 指两个迹（tranc）相等，即 $\forall B\in\mathcal B_*(B\in P\iff B\in Q)$。BK 的第二个框 $(r_*W')\cap\mathcal B_*=(r_*W)\cap\mathcal B_*$ 正是这个。

**D. 关于「$w\restriction\xi$ 定义 $A\cap\xi$」时 $w$ 的无效位置.** 求和表示只要求 $w_i\in\mathcal W_i$ 对 $Q$-几乎所有 $i$；其余位置填 $\varnothing$。递归 (3.1) 在无效位置也成立（$A_w\cap i\notin\varnothing$ 恒真，故 $i\in A_w$），所以「$A_w$ 分离 $P,Q$」的推导不需要修改无效位置（引理 3.1 证明已含此点）。

**E. 关于「$A\in\mathrm{OD}(\varnothing)$ 时 $m_A\equiv 0$」.** 若 $A$ 序数可定义，则对每个 $\xi$，$A\cap\xi$ 由 $A$ 的定义与序数 $\xi$ 定义，属于 $\mathrm{OD}(\varnothing)$；取 $t=\varnothing$（秩 0）得 $m_A(\xi)=0$。§6.3 的 $A_w$ 正是这种情形（$w\in\mathrm{OD}(\varnothing)$，递归是序数可定义的运算）。

**F. 关于「$\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h)$」的使用.** 本文用到的方向是：$A\in\mathrm{OD}(t)$（$t\in V_h$）$\Rightarrow A\in\mathcal B_*$；反向 $A\in\mathcal B_*\Rightarrow\exists t\in V_h\,A\in\mathrm{OD}(t)$ 用 [BN] 的明确秩界（$\max(\eta,\delta)+\omega<h$，需 $h$ 封闭且 $h>\delta$）。若只把 $\mathcal B_*$ 理解为原始定义（FixPar 关系的截面），命题 4.2 的 (2) 方向仍可由 [BN] 得到。

---

### 一句话总结

在项目既有 BO、BP、BK 之下，「存在弱正规 $N$ 使 $m_A(\xi)<\xi$ 在 $N$-大集上成立」与「$A\in\mathcal B_*$」**等价**；BK 匹配对的分离集合满足 $A\notin\mathcal B_*$，所以该目标对它们**可证为假**，若证出即已完成 $\mathsf{ZF}(j)$ 不一致性证明。现有递归能提供的最多是 $A_w\cap\xi\in\mathrm{OD}(w\restriction\xi)$ 与 $\operatorname{rank}(w\restriction\xi)\ge\xi$；逐点参数对任意 $A$ 自动存在但不可打包；统一参数/代码等价于 $\mathcal B_*$ 归属。**本路线不能作为下一步的独立可推进路线；应改写 §6 的剩余问题并把工作集中在「统一低秩代码」或对 BO/BP/BK 的审计上。**
