# C 弱正规超滤子审计

日期：2026-12-27  
审计人：ds-c-weaknormal  
审计对象：[SeparatorLimits.md §5](../02_覆盖与正规理想分支/SeparatorLimits.md) 的弱正规超滤子 $N$ 的构造及推论 BP。  
辅助核对：$f_*D$ 是否仍为含全部尾段的超滤子；最小模 $D$ 无界函数类在 ZF 中是否可用；$m_A$ 的单调性与“模 $N$ 有界 $\Rightarrow$ 全局有界”的尾段论证；是否需要 HOD 良序或外部选择。

> 结论标签：**已证** = 在下列明示前提下给出了 ZF 内证明；**条件** = 引用了本报告未重证的上游命题；**未解决** = 本报告不能给出，或不属于本文范围。  
> 全文不使用选择公理、DC 或外部选择；也不证明 $\mathsf{ZF}(j)$ 不一致。

## 0. 读法、记号与约定

沿用 [SeparatorLimits.md §1 的固定背景](../02_覆盖与正规理想分支/SeparatorLimits.md)：$h$ 是第三轮 [AdaptiveCover.md](../01_主线/AdaptiveCover.md) §2 的封闭高度，$h>\delta$，$h$ 为极限序数；$\mathcal W_h$ 是 [No-Berkeley.md §3](../../large-cardinal-research/berkeley/No-Berkeley.md) 顶层定义：
$$
\mathcal W_h=\{D:D\text{ 是 }h\text{ 上的超滤子且 }h^h/D\text{ 被 }<\text{ 良序}\},
$$
其中
$$
[f]_D<[g]_D\quad\Longleftrightarrow\quad \{\xi<h:f(\xi)<g(\xi)\}\in D,
\qquad
[f]_D=[g]_D\Longleftrightarrow\{\xi<h:f(\xi)=g(\xi)\}\in D .
\tag{0.1}
$$
固定一个含全部尾段的 $D\in\mathcal W_h$（“尾段”取开尾段 $(\gamma,h)=\{\xi:\gamma<\xi<h\}$，$\gamma<h$；换用闭尾段只差端点，结论相同）。下文把“含全部尾段”记为
$$
\forall\gamma<h\quad(\gamma,h)\in D. \tag{0.2}
$$
对 $f:h\to h$，定义推前超滤子
$$
f_*D:=\{A\subseteq h:f^{-1}[A]\in D\} . \tag{0.3}
$$
“$f$ 模 $D$ 无界（强）”指
$$
\forall\gamma<h\quad \{\xi<h:f(\xi)>\gamma\}\in D, \tag{0.4}
$$
这正是原文“超出 $\gamma$ 的点集属于相应超滤子”的读法；下文的反例与备注会说明弱读法不足。

“$N$ 弱正规”按原文的意图取为：对每个 $g:h\to h$，
$$
\{\xi:h:g(\xi)<\xi\}\in N
\quad\Longrightarrow\quad
\exists\gamma<h\ \{\xi<h:g(\xi)<\gamma\}\in N . \tag{0.5}
$$
注意这里是**严格**退缩和**强**无界；若用 $\le$ 或“非有界”的弱读法，见 §6 的边界反例。下文不把 $N$ 要求为 OD 或属于 HOD。

**本文使用 $\mathcal B_*$ 与 $m_A$ 的现有定义：**
$$
\mathcal B_*=\{R_0[t]:R_0\subseteq V_h,\ \operatorname{FixPar}(R_0),\ t\in V_h\}
$$
（[FixedTests.md §2](../02_覆盖与正规理想分支/FixedTests.md)），并对 $A\subseteq h$ 置
$$
m_A(\xi)=\min\bigl\{\operatorname{rank}(t):t\in V_h,\ A\cap\xi\in\mathrm{OD}(t)\bigr\},
\qquad \xi<h, \tag{0.6}
$$
其中 $\mathrm{OD}(t)$ 按 §4 的约定允许有限个序数参数和参数 $t$。下文直接引用
$$
A\in\mathcal B_*\quad\Longleftrightarrow\quad \sup_{\xi<h}m_A(\xi)<h
\tag{BO}
$$
（[SeparatorLimits.md §4 定理 BO](../02_覆盖与正规理想分支/SeparatorLimits.md)）；BO 自身的上游证明不在本报告的独立复核范围，见 §3 的依赖清单。

---

## 1. 结论（按题目四条检查点）

| 检查点 | 判定 | 摘要 |
|---|---|---|
| (i) $f_*D$ 是否仍为含全部尾段的超滤子？ | **已证**（在 $D\in\mathcal W_h$、$D$ 含尾段、$f$ 为最小类代表的前提下） | $f_*D$ 是 $h$ 上超滤子；它含全部尾段 $\Leftrightarrow$ $f$ 强模 $D$ 无界；并且 $f_*D\in\mathcal W_h$。见命题 C1。 |
| (ii) “最小模 $D$ 无界函数类”在无选择的 ZF 中是否可用？ | **已证**，但必须以 $D\in\mathcal W_h$ 给的商良序为条件 | 商 $h^h/D$ 已良序，非空的无界类族有唯一最小元；取代表只是单次存在实例化；类的无界性在 $D$-等价下不变。无需 AC。见命题 C1 的 Step 1–2。 |
| (iii) $m_A$ 的单调性和“模 $N$ 有界 $\Rightarrow$ 全局有界”的尾段论证？ | **已证**（按 §4 的 OD 约定） | $m_A(\xi)\le \xi$ 且 $\xi<\eta\Rightarrow m_A(\xi)\le m_A(\eta)$；若 $N$ 含全部尾段，$m_A$ 模 $N$ 有界（在某个 $\gamma$ 以下）则在所有 $h$ 上 $<\gamma$。见命题 C2、引理 Tb。 |
| (iv) 是否需要 HOD 良序或外部选择？ | **已核：不需要** | §5 的构造只需 $h^h/D$ 这个**集合大小**的给定良序。实际第三轮 $D=E_n$ 的良序性由 $[g]\mapsto e(g)(b_n)$ 映入 $L$ 得到（[Fibre.md §1](../01_主线/Fibre.md)、[AdaptiveCover.md §4](../01_主线/AdaptiveCover.md)），不是 HOD 良序或外部 AC。BP 从 BO 的推导也不使用 HOD。见命题 C5。 |

**总判定：** 在 $D\in\mathcal W_h$ 含全部尾段、并接受 BO 的前提下，§5 的弱正规 $N$ 构造和推论 BP 的推导均**在 ZF 内成立**，不需要选择公理，也不需要 HOD 良序。**不能**据此声称 $\mathsf{ZF}(j)$ 不一致；BP 只给出了 $A\notin\mathcal B_*$ 时等号集在弱正规 $N$ 中的位置，尚未给出 BK 中区分 $P,Q$ 且可用的 $A$。

补充核对（属于 §5 开头“例如取第三轮任何实际父超滤子”的分母）：对 AdaptiveCover §4 的每个 $E_n$，确实有 $(\gamma,h)\in E_n$ 对所有 $\gamma<h$，且 $E_n\in\mathcal W_h$、可数完备。见命题 C4。这是用 $b_n>k$、$d(\gamma)<k$ 的显著步骤，不能只用“$E_n$ 是超滤子”。

---

## 2. 精确命题与证明

### 2.1 命题 C1（由 $D$ 构造弱正规 $N$）

**命题 C1。** 设 $h$ 为极限序数，$D$ 是 $h$ 上含全部尾段 (0.2) 的超滤子且 $D\in\mathcal W_h$。令
$$
\mathcal U_D=\bigl\{[f]_D\in h^h/D:\ \forall\gamma<h\ \{\xi:h:f(\xi)>\gamma\}\in D\bigr\}.
\tag{C1.1}
$$
则：

1. $\mathcal U_D$ 非空，且作为 $h^h/D$ 的（由 (0.1) 良序的）子集有唯一最小元 $c_0$。
2. $c_0$ 的每个代表 $f:h\to h$ 都强模 $D$ 无界；且若 $f,f'$ 均为 $c_0$ 的代表，则 $f_*D=f'_*D$。
3. 记 $N=f_*D$（任取 $f\in c_0$）。则 $N$ 是 $h$ 上的**真超滤子**，含全部尾段，属于 $\mathcal W_h$，并且是弱正规的。
4. 若 $D$ 可数完备，则 $N$ 可数完备；并且 $N$ 是非主的。

**证明。** 全程在 ZF 内，使用 $h^h/D$ 的给定良序和 $D$ 的超滤性质。

**Step 1（无界性在类上良定义，$\mathcal U_D$ 非空）。**  
若 $f=_D f'$，则
$$
\{\xi:f(\xi)>\gamma\}\triangle\{\xi:f'(\xi)>\gamma\}
\subseteq\{\xi:f(\xi)\ne f'(\xi)\}\notin D
$$
（最后一个 $\notin$ 是因为 $f=_D f'$ 的集合属于 $D$，而超滤子为真且 $\{\xi:f\ne f'\}$ 为其补集）。对超滤子，两个集合若对称差不在 $D$，则一个属于 $D$ 当且仅当另一个属于 $D$：否则可把两集合的差与交集分开而违反超滤性。故无界性只依赖 $[f]_D$，$\mathcal U_D$ 由 (C1.1) 是良定义的商集子集。恒等函数 $\mathrm{id}_h(\xi)=\xi$ 满足
$$
\{\xi:h:\mathrm{id}_h(\xi)>\gamma\}=(\gamma,h)\in D
$$
由 (0.2)，故 $[\mathrm{id}_h]_D\in\mathcal U_D$，所以非空。由 (0.1) 的良序，每个非空子集有唯一最小元 $c_0$。**还没有取任何代表**；这一步只用序数的最小元，不用选择。

**Step 2（代表的无界性及 $f_*D$ 的代表无关性）。**  
$c_0$ 是某个等价类，取 $f\in c_0$；由 Step 1 的无界性在类上良定义，$f$ 满足 (0.4)。若 $f'\in c_0$，则 $f'=_D f$。对任意 $A\subseteq h$，有
$$
f^{-1}[A]\triangle (f')^{-1}[A]
\subseteq\{\xi:f(\xi)\ne f'(\xi)\}\notin D,
$$
故 $f^{-1}[A]\in D\Leftrightarrow(f')^{-1}[A]\in D$。因此 $f_*D=f'_*D$，与代表选取无关。特别地，也可用下式无代表地定义：
$$
N=\{A\subseteq h:\forall f\in c_0\ (f^{-1}[A]\in D)\};
$$
由于 $c_0$ 非空且其中函数两两 $D$-等价，这与 $f_*D$ 相同。  
“取其一代表”不是选择公理：从非空等价类中取一个元素只是单次存在实例化；上面已给出完全不取代表的写法。

**Step 3（$N$ 是含全部尾段的超滤子，且属于 $\mathcal W_h$）。**  
- 超滤子：对任意 $A\subseteq h$，$f^{-1}[h\setminus A]=h\setminus f^{-1}[A]$，由 $D$ 的超滤性，$f^{-1}[A]$ 与它的补恰有一个属于 $D$；并且 $h=f^{-1}[h]\in D$，$\varnothing=f^{-1}[\varnothing]\notin D$，故 $N$ 是真超滤子。有限交、上闭由前像保交、保包含直接得到。故 $N$ 是 $h$ 上的超滤子。（这里没有要求 $f$ 满射；推前超滤子的底集仍是陪域 $h$。）
- 含尾段：对 $\gamma<h$，
$$
(\gamma,h)\in N
\iff f^{-1}[(\gamma,h)]\in D
\iff\{\xi<h:f(\xi)>\gamma\}\in D,
$$
正好是 $f$ 的强无界性 (0.4)。故 (0.2) 对 $N$ 成立。
- 属于 $\mathcal W_h$：定义
$$
\Phi:h^h/N\longrightarrow h^h/D,\qquad \Phi([g]_N)=[g\circ f]_D .
$$
若 $g=_N g'$，则 $\{i:g(i)=g'(i)\}\in N$，按 $N=f_*D$ 即 $\{j:g(f(j))=g'(f(j))\}\in D$，故 $\Phi$ 良定义；同理对严格序：
$$
[g]_N<[g']_N
\iff\{i:g(i)<g'(i)\}\in N
\iff\{j:g(f(j))<g'(f(j))\}\in D
\iff \Phi([g]_N)<\Phi([g']_N).
$$
同理
$$
[g]_N=[g']_N
\iff\{i:g(i)=g'(i)\}\in N
\iff\{j:g(f(j))=g'(f(j))\}\in D
\iff \Phi([g]_N)=\Phi([g']_N).
$$
故 $\Phi$ 是严格序嵌入且单射；$h^h/N$ 序同构于 $h^h/D$ 的一个子序。$h^h/D$ 良序，子序良序，故 $h^h/N$ 良序，$N\in\mathcal W_h$。

**Step 4（弱正规性）。**  
设 $g:h\to h$ 模 $N$ 退缩：
$$
S:=\{\xi:h:g(\xi)<\xi\}\in N .
$$
由 $N=f_*D$，$f^{-1}[S]=\{\xi:h:g(f(\xi))<f(\xi)\}\in D$，故
$$
[g\circ f]_D<[f]_D=c_0 \tag{C1.2}
$$
（严格性来自 $f^{-1}[S]\in D$）。反设 $g$ 模 $N$ 强无界，则对每个 $\gamma<h$，$\{\xi:h:g(\xi)>\gamma\}\in N$，取前像得
$$
\{\xi:h:g(f(\xi))>\gamma\}\in D\qquad(\forall\gamma<h),
$$
即 $g\circ f$ 也强模 $D$ 无界，所以 $[g\circ f]_D\in\mathcal U_D$。由 $c_0$ 是 $\mathcal U_D$ 的最小元，必有 $c_0\le[g\circ f]_D$，与 (C1.2) 矛盾。因此 $g$ 不是模 $N$ 强无界。由原文的无界定义（对每个 $\gamma$ 的超出集属于 $N$），其否定给出某个 $\gamma<h$ 使 $\{\xi:h:g(\xi)>\gamma\}\notin N$；$N$ 超滤子，故 $\{\xi:h:g(\xi)\le\gamma\}\in N$，特别地 $\{\xi:h:g(\xi)<\gamma+1\}\in N$。取 $\gamma'=\gamma+1<h$（$h$ 为极限序数）即得 (0.5)。故 $N$ 弱正规。

**Step 5（非主与可数完备）。**  
若 $N$ 主于 $a<h$，则 $\{a\}\in N$，即 $f^{-1}[\{a\}]=\{\xi:f(\xi)=a\}\in D$。取 $\gamma=a$（若需严格超出可取 $\gamma=a$ 并注意 $f=a$ 与 $f>a$ 不交）便与 $f$ 的强无界性矛盾；故 $N$ 非主。若 $D$ 可数完备，且 $A_m\in N$（$m<\omega$），则 $f^{-1}[A_m]\in D$ 对所有 $m$，于是
$$
\cap_m f^{-1}[A_m]=f^{-1}[\cap_m A_m]\in D,
$$
故 $\cap_m A_m\in N$；$N$ 可数完备。此段未使用选择（给定可数族，逐项取前像由定义给出）。∎

**备注（$f_*D$ 是否“仍为”含尾段超滤子）。** (C1) 的证明没有把“$f_*D$”当成原 $D$ 的变形，而是完整验证了三件事：超滤子、尾段、$\mathcal W_h$。其中 $N\in\mathcal W_h$ 实际上对**任意** $f$ 都成立（上述 $\Phi$ 的证明不需无界性）；无界性只用于尾段和最小性。

---

### 2.2 命题 C2（$m_A$ 的定义、值域与单调性）

**命题 C2。** 对任意 $A\subseteq h$，$m_A$ 由 (0.6) 良定义为一个函数 $m_A:h\to h$，并且对所有 $\xi,\eta<h$：

1. $m_A(\xi)\le \xi$；
2. 若 $\xi<\eta$，则 $m_A(\xi)\le m_A(\eta)$（单调不减）；
3. 若 $A\cap\xi$ 由某个 $t\in V_h$ 与有限序数参数定义，则 $m_A(\xi)\le\operatorname{rank}(t)$。

**证明。** 固定 $\xi<h$。  
**非空：** 取 $t=A\cap\xi$。由 $A\subseteq h$，有
$$
\operatorname{rank}(A\cap\xi)
=\sup\{\alpha+1:\alpha\in A\cap\xi\}
\le \sup_{\alpha<\xi}(\alpha+1)\le \xi<h,
$$
故 $t\in V_h$；并且 $A\cap\xi$ 由参数 $t$ 经公式 $z\in t$ 定义（不加或可加有限空序数元组），故 $A\cap\xi\in\mathrm{OD}(t)$。所以 $\{\operatorname{rank}(t):t\in V_h,\ A\cap\xi\in\mathrm{OD}(t)\}$ 是 $h$ 的非空子集，有序数最小元，即 $m_A(\xi)$ 存在且 $m_A(\xi)\le\operatorname{rank}(A\cap\xi)\le\xi$。把这些最小元按 $\xi$ 收集得函数 $m_A$（由替换公理），不需选择。  
**单调性：** 设 $\xi<\eta$。若 $t\in V_h$ 满足 $A\cap\eta\in\mathrm{OD}(t)$，则
$$
A\cap\xi=(A\cap\eta)\cap\xi
$$
由参数 $t$ 及**序数参数 $\xi$**定义。按 §4 的约定 $\mathrm{OD}(t)$ 允许有限个序数参数（这里只用一个 $\xi$），故 $A\cap\xi\in\mathrm{OD}(t)$。于是对每个见证 $t$ 有 $m_A(\xi)\le\operatorname{rank}(t)$，对所有见证取下确界（最小元）得 $m_A(\xi)\le m_A(\eta)$。∎

**说明。** 单调性的关键正是 $\mathrm{OD}(t)$ 中“有限个序数参数”是免费的（只计 $\operatorname{rank}(t)$）；若换成一个不允许额外序数参数、或把秩段高度也计入 $t$ 的相反约定，此证明不自动成立——这是一个表述约定，见 §4 的缺口第 2–3 项。

---

### 2.3 引理 Tb（尾段有界引理）与推论 BP

**引理 Tb。** 设 $N$ 是 $h$ 上的超滤子，含全部尾段；$f:h\to h$ 单调不减。若存在 $\gamma<h$ 使
$$
B:=\{\xi<h:f(\xi)<\gamma\}\in N,
$$
则对所有 $\xi<h$ 都有 $f(\xi)<\gamma$（从而 $\sup_{\xi<h}f(\xi)\le\gamma$）。

**证明。** 先注意：$N$ 的每个成员在 $h$ 中无界。否则若 $B$ 有上界 $\beta<h$（即 $B\subseteq\beta+1$），则尾段 $(\beta,h)\in N$，而 $B\cap(\beta,h)=\varnothing\in N$，与 $N$ 为真滤子矛盾。现在任取 $\xi<h$；由 $B$ 无界，存在 $\eta\in B$ 使 $\eta\ge\xi$（这只是证明 $\forall\xi\exists\eta$ 的断言，不需在所有 $\xi$ 上选出一个函数）。于是 $f(\xi)\le f(\eta)$（单调性）且 $f(\eta)<\gamma$（定义 $B$），故 $f(\xi)<\gamma$。∎

**推论 BP（精确版）。** 假设 (BO)。则对任意 $A\subseteq h$ 和任意满足 (0.2)、(0.5) 的弱正规 $N$（$N$ 不一定是本文构造的 $N$，也不必可数完备或属于 HOD），有
$$
\boxed{\quad A\notin\mathcal B_*
\quad\Longleftrightarrow\quad
E_A:=\{\xi<h:m_A(\xi)=\xi\}\in N.\quad}
\tag{C3.1}
$$
此处 $A\subseteq h$ 任意，$N$ 是 $h$ 上含全部尾段的弱正规超滤子。

**证明（从 (BO) 出发，全在 ZF 内）。**  
记 $m=m_A$。由命题 C2，$m(\xi)\le\xi$ 且单调不减。

**(⇒) 设 $A\notin\mathcal B_*$。** 反设 $E_A\notin N$。因 $N$ 超滤子，$h\setminus E_A\in N$。对 $\xi<h\setminus E_A$，$m(\xi)\ne\xi$，结合 $m(\xi)\le\xi$ 得 $m(\xi)<\xi$。因此
$$
\{\xi<h:m(\xi)<\xi\}\supseteq h\setminus E_A\in N,
$$
即 $m$ 模 $N$ 退缩。由 $N$ 弱正规，存在 $\gamma<h$ 使 $\{\xi<h:m(\xi)<\gamma\}\in N$。引理 Tb（取 $f=m$）推出对所有 $\xi<h$ 有 $m(\xi)<\gamma$，于是
$$
\sup_{\xi<h}m(\xi)\le\gamma<h.
$$
由 (BO)，$A\in\mathcal B_*$，与 $A\notin\mathcal B_*$ 矛盾。故 $E_A\in N$。

**(⇐) 设 $E_A\in N$。** 若 $A\in\mathcal B_*$，则由 (BO) 存在 $\gamma<h$ 使 $\sup_{\xi<h}m(\xi)\le\gamma$（若 (BO) 只给 $<h$，取 $\gamma=\sup m$，$\gamma<h$）。尾段 $(\gamma,h)\in N$。对 $\xi\in(\gamma,h)$，$m(\xi)\le\gamma<\xi$，故 $\xi\notin E_A$，即
$$
E_A\cap(\gamma,h)=\varnothing.
$$
但 $E_A\in N$ 且 $(\gamma,h)\in N$，交集应为 $N$ 的成员，不可能为空。故 $A\notin\mathcal B_*$。∎

**备注。** (⇐) 只用 $N$ 含全部尾段和 (BO)，不用弱正规性；(⇒) 才用到弱正规性。因此 BP 的“弱正规”部分只在“由等号集不在 $N$ 推出全局有界”这一半起作用。

---

### 2.4 命题 C4（第三轮实际父超滤子确实含全部尾段）

**命题 C4。** 按 [AdaptiveCover.md §4](../01_主线/AdaptiveCover.md) 的递归和记法，设 $d,e$ 为满足 $d\restriction V_h=e\restriction V_h$、$d(h)=k$、$e(h)=L$ 的合格图，$h<k<L$，$b_0=\pi(k,\zeta)$、$b_{n+1}=\pi(b_n,\rho_k(d(E_n)))$、$E_n=\{A\subseteq h:b_n\in e(A)\}$。则对每个 $n<\omega$ 和每个 $\gamma<h$，
$$
(\gamma,h)\in E_n. \tag{C4.1}
$$
并且 $E_n\in\mathcal W_h$，$E_n$ 可数完备。

**证明（尾段部分）。** 由 AdaptiveCover §4 的配对性质，$\pi$ 把它所收的对映到严格大于第一坐标的序数；故 $b_0=\pi(k,\zeta)>k$，且 $b_{n+1}>b_n$，从而 $b_n>k$；另一方面 $b_n<L$（AdaptiveCover §4 用 $L$ 的封闭性）。对任意 $\gamma<h$，因 $d$ 初等且 $\gamma<h$，有 $d(\gamma)<d(h)=k$；又 $e\restriction V_h=d\restriction V_h$，故 $e(\gamma)=d(\gamma)<k$。$e$ 初等保持序数区间（区间由 $\gamma,h$ 在集合语言中定义），所以
$$
e((\gamma,h))=(e(\gamma),e(h))=(d(\gamma),L).
$$
由 $d(\gamma)<k<b_n<L$ 得 $b_n\in e((\gamma,h))$，按 $E_n$ 的定义即 $(\gamma,h)\in E_n$。∎

**$\mathcal W_h$ 与可数完备。** $\mathcal W_h$ 的取得见 [AdaptiveCover.md §4](../01_主线/AdaptiveCover.md) 末与 [Fibre.md §1](../01_主线/Fibre.md)：$[g]_{E_n}\mapsto e(g)(b_n)$ 是一个保序嵌入到 $L$，故 $h^h/E_n$ 良序；可数完备来自 $e$ 固定 $\omega$（[TestChain.md §5](../01_主线/TestChain.md) 已断言 $E_n$ 均可数完备）。这一步不依赖本报告的其他结论。

**结论。** 因而 §5 开头的“例如取第三轮任何实际父超滤子”至少对尾部性质和 $\mathcal W_h$ 属性成立；并非仅是一个未经核验的类比。若项目最终只把 $D$ 作为抽象假设，C4 也不是构造 $N$ 的额外前提，只是一个具体实现的存在性核对。

---

### 2.5 命题 C5（不带 HOD 良序、不带外部选择）

**命题 C5（选择审计）。** 命题 C1–C3 的证明只使用了：

1. $h$ 是极限序数、$D$ 是含尾段的真超滤子、$D\in\mathcal W_h$（即 $h^h/D$ 有给定良序）；
2. $D$ 的超滤性质、$V_h$ 的秩层结构、序数的良序、ZF 的分离/替换；
3. (BO)。

没有使用：选择公理、DC、可数选择、$h^h/D$ 的额外外部良序、HOD 的典范良序、$\Theta$ 计数或正规测度 $U$。具体地：

- “取最小无界类”只用 $h^h/D$ 的给定良序（$D\in\mathcal W_h$ 的定义），而该良序在第三轮实际 $D=E_n$ 情形由 $[g]\mapsto e(g)(b_n)$ 映入 $L$ 得到，属于 $e$ 的求值，不是“对整个 $h^h$ 选良序”；
- “取 $c_0$ 的一个代表 $f$”是单次存在实例化；并可用 (C1) Step 2 的 $\forall f\in c_0$ 定义避开代表选择；
- “取 $\gamma$”来自弱正规性的存在量词，单次实例化；
- 引理 Tb 中“对任意 $\xi$ 取 $\eta$”只证明 $\forall\xi\exists\eta$ 的断言，不选取一个横跨所有 $\xi$ 的函数（这不需要 AC）；若想形式化，也可直接由 $B$ 无界对每个 $\xi$ 应用存在量词；
- $m_A$ 的极小元是序数集合（参数秩的值域）的最小元，不需要从一族非空集合里选代表；
- 若引用 $N$ 的可数完备，给定可数多个 $N$-成员取前像、交，也不需要选择。

**关于 BO 上游的说明。** 本报告对 §5 和 BP 推导中的选择使用作了直接核对；但 (BO) 本身的证明引用 [SeparatorLimits.md §1–§4](../02_覆盖与正规理想分支/SeparatorLimits.md) 的 BL、BM、BN（以及 [FixedTests.md](../02_覆盖与正规理想分支/FixedTests.md) 的 BH/BI），其中上游 BL 按 [FixedTests.md §3 的 BI](../02_覆盖与正规理想分支/FixedTests.md) 的标记顺序；BI 的计数在 HOD 中进行，使用的是 HOD 的典范枚举（ZF 内定义的良序，不是 AC）。本报告**没有**独立复证 BI/BB 或 BH 的整条链，故 §3 的依赖表把 BO 及上游标为“条件”。这也说明：**§5 自身与 BP 的推导不需要 HOD；但若有人要求把 BO 连根拔起并对全链做 HOD 审计，那是另一项任务。**

---

## 3. 精确依赖清单

下表按“文件 / 定理或位置 / 本报告使用的内容 / 是否用选择 / 状态”列出。这里的“否”指本报告审阅的该步骤没有调用 AC；对未独立复核的上游，另注明“未复核”。

| 编号 | 文件与定理/位置 | 本报告使用的内容 | 是否用选择 | 状态 |
|---|---|---|---|---|
| D0 | [AdaptiveCover.md](../01_主线/AdaptiveCover.md) §2、§4，[Fibre.md](../01_主线/Fibre.md) §1 | $h$ 为封闭极限高度；实际父超滤子 $E_n$ 的定义、$E_n\in\mathcal W_h$（$[g]\mapsto e(g)(b_n)$）、$b_n>k$、$b_n<L$、$d(h)=k$、$e(h)=L$、$e\restriction V_h=d\restriction V_h$ | 否（只用初等性、集合求值、$L$ 封闭） | 项目上游；$h$ 存在性的归谬（AdaptiveCover §2）**本报告未重证**，按项目现状作为假设使用 |
| D1 | [No-Berkeley.md §3](../../large-cardinal-research/berkeley/No-Berkeley.md)（顶层 $\mathcal W_h$ 定义）及 [SeparatorLimits.md §5](../02_覆盖与正规理想分支/SeparatorLimits.md) 第一段 | $D\in\mathcal W_h$ 给出 $h^h/D$ 的良序；$[f]_D<[g]_D$ 的定义 (0.1) | 否（这是定义/假设，不是从 AC 推出） | 已引用；实际 $D$ 的 $\mathcal W_h$ 验证见 D0 |
| D2 | [FixedTests.md §2](../02_覆盖与正规理想分支/FixedTests.md) | $\mathcal B_*$ 的定义、$\mathcal B(t)$ 的截面和 $\operatorname{FixPar}$ 的用法 | 否（定义） | 已引用；本报告不重证 $\operatorname{FixPar}$ 的闭包性 |
| D3 | [SeparatorLimits.md §4](../02_覆盖与正规理想分支/SeparatorLimits.md) 的 $m_A$ 定义与 (BO) | $m_A(\xi)$ 的定义、$(BO)$；命题 C2 的单调性按 §4 的“有限序数参数”约定 | 否（最小元只取序数集） | **条件**：BO 被直接引用；本报告证明 C2 和 C3 的推导，不复核 BO 的整条上游证明 |
| D4 | [SeparatorLimits.md §1–§3](../02_覆盖与正规理想分支/SeparatorLimits.md)（BL、BM、BN），[FixedTests.md](../02_覆盖与正规理想分支/FixedTests.md)（BH、BI） | 由 BO 追根时的上游 | 否（未发现任意族选择；BL 的 BI 标记顺序在 HOD 中使用典范枚举，非外部 AC；本报告未逐行复核） | **未独立复核**；仅作为 BO 的依赖列名 |
| D5 | 第十四轮固定性结论：定理 T，见 [work/01_Qi_audit.md §3.2](01_Qi_audit.md)、[TestChain.md 第十四轮勘误](../01_主线/TestChain.md)、STATUS/HANDOFF | 上游 BH/BL 所需的“$Q_i$ 最终固定每个 $\alpha<\Gamma$”与可数完备超滤子的尾交论证 | 否（最小反例论证；仅用 $j$ 初等、$j$ 固定 $\omega$、集合替代） | 项目已接受（第十四轮）；本报告按当前项目状态视为已证；**不用于 §5 自身的构造** |
| D6 | [UniversalTrace.md 定理 BK](../02_覆盖与正规理想分支/UniversalTrace.md)、[ParentTrace.md 定理 BF](../02_覆盖与正规理想分支/ParentTrace.md) | 仅用于 §5 最后一段“取 $P,Q$ 后，对 $A\in P\setminus Q$ 应用 BP”的语义；BP 本身不依赖 BK | 上游是否选择：本报告**未独立复核**（项目文本按 ZF/HOD 内操作叙述） | **条件**：若要闭合“BK 到矛盾”，还需 BK 的候选、以及 $A\in P\setminus Q\Rightarrow A\notin\mathcal B_*$ 的论证；不属于本报告任务 |
| D7 | [work/11_main_core_audit.md §2](11_main_core_audit.md) | 主代理给出的条件接口：$A\in\mathcal B_*$ 与 $A\in P\setminus Q$ 的矛盾需要 $A\in\mathcal B_D$ 或 $A\in\mathcal B_*$ 等；本报告只确认 BP 的“$A\notin\mathcal B_*\Rightarrow E_A\in N$”接口 | 否（元文档） | 参考；本报告不复核该条件接口的全部 |

**选择/良序结论细目：**
- 本报告没有使用“每个集合可良序”或“每个超滤子的商都良序”；只使用 $D\in\mathcal W_h$ 所给的 $h^h/D$ 的**单个**商良序（D0/D1）。
- $f_*D\in\mathcal W_h$ 的证明是用 $\Phi([g]_N)=[g\circ f]_D$ 的保序单射；不要求 $h^h$ 有其他良序。
- $N$ 可以是不可定义的、未必在 HOD 中；本报告不对 $N$ 用 OD/HOD 良序。
- BP 的证明只用 (BO) 和 $N$ 的超滤/尾段/弱正规性质，不用 HOD 的测度 $U$。

---

## 4. 缺口（精确列出，不以“显然”替代）

1. **(BO) 仍是一个引用，而非本报告重证。** 结论 BP 的“无条件 $\mathsf{ZF}(j)$ 定理”状态取决于 BO 的上游：BO 的正向用 BN 的截短、反向用 BM 和 BN 的明确秩界和单调性 ([SeparatorLimits.md §4](../02_覆盖与正规理想分支/SeparatorLimits.md))；BM 又用 BL/BH，BL 按 BI 的标记顺序。若上游的某个固定性/标记计数有误，BP 的“$\mathcal B_*$ 等价”前提不成立。本报告只证明“若 BO 成立，则 BP 的推导和 §5 的构造正确”。**不能**把本报告视为对 BO 的独立复核。
2. **“退缩”和“无界”的口头读法未在 §5 写成公式。** 必须采用 (0.4) 的强无界和 (0.5) 的严格退缩。若把“退缩”理解为 $g(\xi)\le\xi$，则恒等函数 $g(\xi)=\xi$ 对任何含尾段的 $N$ 都是“$\le$-退缩”且无界，弱正规定义会没有对象（见 §6 R2）；若把“无界”只理解为“非有界”，在“$g$ 模 $N$ 退缩且非有界 $\Rightarrow$ $g\circ f$ 强无界”这一步缺了控制，当前证明不成立。按原文“超出 $\gamma$ 的点集属于相应超滤子”的强读法，证明成立。建议把这两个定义正式写入 §5。
3. **$m_A$ 的“相对 OD”高度约定。** 命题 C2 的单调性用 $A\cap\xi=(A\cap\eta)\cap\xi$ 及序数参数 $\xi$；这要求 §4 的 $\mathrm{OD}(t)$ 确实允许有限个自由的序数参数（文中已如此写）。若未来改读成“固定秩段 $V_\theta$ 的 OD 且 $\theta$ 计入 $t$”的约定，需重新证明单调性。当前文字下没有问题，但这是一个定义敏感点。
4. **实际父 $D$ 的尾部核对依赖 $b_n>k$ 与 $b_n<L$。** 命题 C4 已补出 $b_n>k$、$d(\gamma)<k$，从而 $(\gamma,h)\in E_n$ 的完整推导；但 $b_n<L$ 及 $E_n$ 的 $\mathcal W_h$ 分别引用 AdaptiveCover §4 的配对/封闭性论证；$h$ 的存在与最小性论证（AdaptiveCover §2）按项目现状仍是上游假设（见 [work/08_briefing_for_gpt.md §5.2 第 7 项](08_briefing_for_gpt.md)）。本报告没有重新证明 $h$ 的存在性。
5. **由 BP 到 BK 矛盾的接口未闭合。** BP 只说 $A\notin\mathcal B_*$ 时 $E_A\in N$。要用它排除测度原子分支，还需：对 BK 的同一对不同右秩候选 $P,Q$，构造某个 $A\in P\setminus Q$；或证明这样的 $A$ 满足 $A\notin\mathcal B_*$（由 [UniversalTrace.md 定理 BK](../02_覆盖与正规理想分支/UniversalTrace.md) 的 $P\cap\mathcal B_*=Q\cap\mathcal B_*$ 可知若 $A\in P\setminus Q$ 则自动 $A\notin\mathcal B_*$，但 BK 的候选存在性及其量词仍为项目上游）；或找到“$m_A(\xi)<\xi$ 在某个弱正规 $N$ 大集上”的独立证明。当前报告不提供这些。
6. **BO 上游的 HOD 使用没有逐行复核。** 本文对 §5 的直接证明不需要 HOD；但 BO 的上游 BL 引用 BI（HOD 中的枚举），BO 自身又引用 BM/BN。若任务要求“整个 BP 完全不含 HOD 的证明”，需要对 D4 的 BI/BB/HOD 计数另做审计。本报告只指出：那里使用的是 HOD 的典范良序（ZF 内可定义），不是外部选择公理。
7. **$N$ 的可数完备不是 BP 的前提，但 §1 之前的部分使用它；本报告没有把 D 的可数完备证明逐式重证。** 原文 preamble 的“可数完备”论证（若可数交失败则构造模 $D$ 超过所有常数的函数并逐次减一产生严格下降列）在 $D\in\mathcal W_h$ 下是标准的；本报告只为 §5 的 $N$ 构造和 BP 负责，未将其作为核心审计对象。

---

## 5. 下一步（≤3）

1. **把 §5 的两处定义和 C1 的证明补进正文**：将 (0.4) 强无界、(0.5) 严格退缩写成公式；在 §5 补上 $N\in\mathcal W_h$ 的 $\Phi([g]_N)=[g\circ f]_D$ 保序嵌入、$f_*D$ 的代表无关性、以及引理 Tb 的“$B\in N\Rightarrow B$ 无界 $\Rightarrow m_A$ 全局有界”三行论证；避免把“取 $f$”和“取 $\gamma$”误读为选择。
2. **对 (BO) 的上游做一次正式依赖审计**：核对 BL/BM/BN/BH/BI 的每一步是否依赖第十四轮定理 T（$Q_i$ 最终固定），记录 BI 的 HOD 典范枚举和任何潜在的“选择/共尾列”使用；若要把 BP 写成 $\mathsf{ZF}(j)$ 的无条件定理，需把这条链的结论一并放入正文而不是只写引用。
3. **不要越过应用门槛**：继续保留“BK 的 $P,Q$ 是否存在、是否有 $A\in P\setminus Q$、以及能否构造使 $m_A(\xi)<\xi$ 在弱正规 $N$ 上成立”的独立缺口；本报告只确认 BP 的纯集合论推导，不能把 BP 的已核当作“测度原子分支已排除”。

---

## 6. 反例优先（边界检查）

本报告在明示前提下没有找到 C1–C3 的反例。下面列出几个边界反例，说明每条假设为什么不能删。

### R1（含全部尾段这一假设不可删：主超滤子使 BP 失败）

取 $h>\omega$（第三轮的 $h$），令 $N=\{A\subseteq h:0\in A\}$ 为集中于 $0$ 的主超滤子。则：

- $N$ 属于 $\mathcal W_h$：$h^h/N$ 的序由 $[g]_N<[g']_N\Leftrightarrow g(0)<g'(0)$ 给出，序同构于 $h$，故良序；
- $N$ 不包含全部尾段（例如 $(0,h)\notin N$），但 $N$ 是**空泛地弱正规**：模 $N$ 退缩要求 $0\in\{\xi:g(\xi)<\xi\}$，即 $g(0)<0$，不可能；所以弱正规性对 $N$ 真空成立；
- 取 $A=\varnothing$。$A\in\mathcal B_*$（$\varnothing=R_0[t]$ 可取 $R_0=\varnothing$，且 FixPar），而 $m_\varnothing(\xi)=0$（$t=\varnothing$ 秩 $0$）；所以
$$
E_A=\{\xi<h:m_A(\xi)=\xi\}=\{0\}\in N.
$$
BP 的右式为真，左式“$A\notin\mathcal B_*$”为假，**BP 失败**。  
这说明“$N$ 含全部尾段”不是装饰性条件；它同时保证 BP 的 $\Leftarrow$ 和 C1 的尾段性质。

### R2（“退缩”若读作 $\le$，弱正规超滤子不存在）

若把退缩定义为 $\{\xi:g(\xi)\le\xi\}\in N$，取恒等函数 $g(\xi)=\xi$。对任意含全部尾段的 $N$（必非主），$\{g\le\mathrm{id}\}=h\in N$，但 $g$ 模 $N$ 无界（每个 $\gamma<h$，$\{g>\gamma\}=(\gamma,h)\in N$），故 $g$ 是 $\le$-退缩且无界。于是没有 $N$ 能“弱正规”。故 (0.5) 的严格读法是必要的；这不是构造的反例，而是定义的反例。

### R3（强无界与弱无界的差别）

若把“无界”理解为“不是模 $N$ 有界”（即仅存在 $\gamma$ 使 $\{g\ge\gamma\}\in N$），则在 C1 Step 4 中，从 $g$ 非有界只能得到某个 $\gamma$ 上的大集，不能推出 $g\circ f$ **强**无界，从而不能与 $\mathcal U_D$ 的最小性矛盾。原文已采用“对每个 $\gamma$，超出 $\gamma$ 的点集属于相应超滤子”的强定义；本文的 C1 以该定义为前提。若未来改用弱定义，需另加论证或改定义。

### R4（$D\in\mathcal W_h$ 的假设不可省：没有商良序就没有“最小类”）

若只假设 $D$ 是含尾段的超滤子而不假设 $D\in\mathcal W_h$，则 $h^h/D$ 一般没有给定良序，$\mathcal U_D$ 的最小元可能不存在。例如在 ZFC 中取 $h=\omega$ 及非主 $D$（并非声称它属于本项目的 $\mathcal W_\omega$），函数 $f_k(n)=\max(n-k,0)$ 给出
$$
[f_0]_D>[f_1]_D>[f_2]_D>\cdots
$$
的无限严格下降列（对每个 $k$，$\{n:f_k(n)>f_{k+1}(n)\}$ 余有限故属于非主 $D$），所以 $h^h/D$ 不是良序。这个例子只说明 $\mathcal W_h$ 的良序性是实打实的假设；本项目实际使用的 $E_n$ 由图上的求值保证 $D\in\mathcal W_h$，不能把这个具体保证换成“任意超滤子”。

### R5（若改用闭尾段 $[\gamma,h)$）

读法只差端点：把 (0.2) 改为 $[\gamma,h)\in D$ 时，相应把 (0.4) 改为 $\{f\ge\gamma\}\in D$。C1 Step 3、引理 Tb、BP 的证明逐字替换端点即可；结论不变。本报告采用开尾段。

### R6（本报告正面结论的反例尝试）

在 $D\in\mathcal W_h$、$D$ 含全部尾段、$h$ 极限、弱正规/无界按 (0.4)/(0.5) 的读法下，没有找到 $f_*D$ 不含尾段、$f_*D\notin\mathcal W_h$、$N$ 不弱正规、$m_A$ 不单调或 BP 失败的反例。若存在，最可能发生在上述约定被放宽之处（R1–R4），而不是在 C1–C3 的推导本身。

---

**最终声明：** 本报告完成了 `work/10_deepseek_parallel_tasks.md` §2.C 的审计范围：在 $D\in\mathcal W_h$ 含全部尾段和 (BO) 的前提下，弱正规 $N$ 的构造与 BP 的纯集合论推导**已证且不使用选择公理，也不需要 HOD 良序**；但 BO 的完整上游与 BK 到 BP 的应用接口仍是条件/缺口，**不能**据此声称已经证明 $\mathsf{ZF}(j)$ 不一致。
