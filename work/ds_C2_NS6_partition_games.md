# NS6 初筛：分割关系、Jónsson/Rowbottom/Chang 与无穷博弈/决定性

任务 C2（NS6）· 2026-12-28 · 作者 `c2-ns6-partition`（子代理，**一轮可行性初筛**）
性质：只筛不推；不写长证明；不写 Lean；只写本文件。**不声称** $\mathsf{ZF}(j)$ 一致或不一致。

> 说明：下文按「文献已证」引用的标准事实（AD $\Rightarrow$ $\omega_1$ 可测 / Rowbottom；$I_0\Rightarrow L(V_{\lambda+1})\models\mathrm{AD}$；可测 $\Rightarrow$ Rowbottom；Kunen 组合半）属文献共识，本轮未逐页核对编号。本轮一切判决只用到这些事实的**定性方向**，不依赖其精确编号或强弱细节。

---

## 0　摘要

**总裁决：【明确死胡同】**。三个变体全部判死；0 个【有希望推进】，0 个【弱存活-I1 可复现】。

### 0.1 基线记号（沿用第三十三轮 (5)，不新增假设）

$$
\kappa=\operatorname{crit}(j),\quad \kappa_n=j^n(\kappa),\quad
\lambda=\sup_{n<\omega}\kappa_n,
$$
$$
\eta>\lambda,\quad j(\eta)=\eta,\quad \eta\text{ 极限基数},\quad
\operatorname{cf}(\eta)=\omega,\quad
\delta=\eta^+\ \textbf{正则},\quad
\Theta(V_\eta)=\delta,\quad j(\delta)=\delta .
$$

（来源：[WellorderedBounds §5](../01_主线/WellorderedBounds.md)；$\delta$ 的正则性来自 almost supercompact 的共尾度输入，**不是**「后继基数自动正则」——后者在 ZF 中为假，见墓碑 6。）

### 0.2 裁决表

| 变体 | 裁决 | 死亡红线 / 机制（或新 $j$ 性质） | 优先级 |
|---|---|---|---|
| **V1** $\delta\to(\delta)^\omega$；Rowbottom/Jónsson/Chang 类比 | **明确死胡同** | 红线 2（「正则后继基数没有弱紧致型分割」的 ZFC 论证暗用 AC；AD 校准反例 $\omega_1$ 是 Rowbottom）；红线 4（$j$-不变着色闸门 $(\dagger)$，而 $\delta$ 正则反而使闸门咬紧）；红线 3（可测 $\Rightarrow$ Rowbottom 等已知）；红线 1（一切内容在 $V_{\delta+1}$ 层内） | 弃 |
| **V2** 无穷博弈/决定性（AD 型） | **明确死胡同** | 红线 1（$I_0\Rightarrow L(V_{\lambda+1})\models\mathrm{AD}$ 校准；且 $j\restriction V_\kappa=\mathrm{id}$ 使 $j$ 固定 $\mathbb R$、$\mathcal P(\mathbb R)$、每个策略与收益集，$j$ 对实数博弈是盲区）；红线 3（AD$\Rightarrow\omega_1$ 可测是已知）；红线 4（撞 NS2-B3 的 Solovay 校准、NS5 的 Mitchell 序） | 弃 |
| **V3**（自拟）$j$ 导出的 $\delta$-超滤子 $U_\delta$ 的完备性层级 | **明确死胡同** | 不动点逃逸墙（$j(\kappa)=\kappa_1$ 卡住 $\delta$-完备/正规；要控制 $j$ 在非 $j``\delta$ 指标处的值）；红线 2（Ulam/树论证需选择）；AD 校准（后继上有完备正规测度不矛盾）；撞 NS5 | 弃 |

### 0.3 三句话读法

1. **V1 的墙是层级封闭**：分割/齐次集/博弈语句只量化到 $V_{\delta+1}$，而 $j\restriction V_{\delta+1}$ 是初等自嵌入——这一层的论证读不出 $j$ 的全局性。
2. **V2 的墙是 $j\restriction V_\kappa=\mathrm{id}$**：$j$ 逐点固定 $\mathbb R$、$\mathcal P(\mathbb R)$、每个策略与收益集，所以任何关于实数博弈的语句，$j$ 都不提供信息；再叠 $I_0$ 校准（$I_0\Rightarrow L(V_{\lambda+1})\models\mathrm{AD}$）。
3. **V3 的墙是 $j(\kappa)=\kappa_1$**：$U_\delta$ 只能证 $\kappa$-完备；$\delta$-完备化等价于控制 $j$ 在 $\delta\setminus j``\delta$ 指标处的值（序数作用缺口 / 不动点逃逸墙）。

### 0.4 与三墙的对应

| 第 28 轮墙 | 本方向是否被它挡死 | 触发点 |
|---|---|---|
| 低支撑覆盖缺口 | 间接（不作为主因） | V1 的「从 $U_\kappa$ 传分割到 $\delta$」需要把 μ-大集族打包 |
| 下一层编码缺口 | 是（V1 的主因之一） | 分割语句只在 $V_{\delta+1}$；下一层 $V_{\delta+2}$ 的 $j$-作用才能触全局性 |
| HOD amenability | 是（V2-M4 改道） | $j\restriction\mathrm{HOD}$ 不可用 |
| 不动点逃逸墙 | 是（V3 的主因；V1-A2 的次因） | $j(\kappa)=\kappa_1$；$j(\alpha)\ne\alpha$ 的区间 |

---

## 1　公共记号与短期事实（$\mathsf{ZF}(j)$ 内可证）

### F1　$j$ 的固定区

**命题。** $j\restriction V_\kappa=\mathrm{id}$；特别地 $j$ 逐点固定 $\mathbb R$、$\mathcal P(\mathbb R)$、每个策略 $\sigma:\omega^{<\omega}\to\omega$、每个收益集 $A\subseteq\mathbb R$、以及所有无参数可定义的序数（$\omega$、$\omega_1$ 等）。

**证明。**

1. 对 $x\in V_\kappa$ 按秩 $\rho(x)<\kappa$ 归纳。若 $y\in x$ 则 $\rho(y)<\rho(x)<\kappa$，归纳假设 $j(y)=y$。由 $j$ 在 $\in$ 上初等，
   $$
   j(x)=\{j(y):y\in x\}=\{y:y\in x\}=x .
   $$
   （严格写法：$j(x)$ 的元素恰是 $j(y)$，$y\in x$，而 $j(y)=y$，故 $j(x)=x$。）
2. $\operatorname{crit}(j)$ 是极限序数且 $>\omega$。若 $\operatorname{crit}(j)=\alpha+1$，则 $\alpha<\operatorname{crit}(j)$ 给 $j(\alpha)=\alpha$，由 $j$ 保后继得
   $j(\alpha+1)=j(\alpha)+1=\alpha+1$，与 $\operatorname{crit}=\alpha+1$ 矛盾。又 $j(\omega)=\omega$（$j$ 是 $\in$-初等且 $\omega$ 可定义），$j(n)=n$ 对 $n<\omega$，故 $\operatorname{crit}(j)>\omega$。
3. 故 $\kappa$ 是极限序数 $>\omega$（极限序数 $>\omega$ 者 $\ge\omega\cdot2>\omega+2$）。由 $\mathbb R\subseteq\mathcal P(\omega)\subseteq V_{\omega+1}$、$\mathcal P(\mathbb R)\subseteq V_{\omega+2}\subseteq V_\kappa$ 得 $\mathbb R,\mathcal P(\mathbb R)\subseteq V_\kappa$；策略 $\sigma\subseteq\omega^{<\omega}\times\omega\in V_{\omega+2}$；收益集 $A\subseteq\mathbb R\in V_{\omega+2}$。全在 $V_\kappa$ 内，故被逐点固定。∎

**推论 F1c。** $j(\mathbb R)=\mathbb R$，$j(\mathcal P(\mathbb R))=\mathcal P(\mathbb R)$，且对每个 $A\subseteq\mathbb R$，$j(A)=A$。

**要点（本轮反复用）**：AD 的一切见证（策略）与一切参数（收益集）都在 $j$ 的不动区，故 $j$ 在实数博弈上**没有任何作用点**。

### F2　$j$-不动点集在 $\delta$ 中闭无界

**命题。** $\mathrm{Fix}_\delta:=\{\alpha<\delta:j(\alpha)=\alpha\}$ 是 $\delta$ 的闭无界子集；$\delta$ 正则给 $|\mathrm{Fix}_\delta|=\delta$。

**证明。**

- *闭*：设 $\langle\alpha_\xi:\xi<\zeta\rangle$（$\zeta<\delta$）递增、各 $\alpha_\xi\in\mathrm{Fix}_\delta$、$\alpha=\sup_\xi\alpha_\xi<\delta$。由 $j$ 在序数上的连续性（$j$ 是 $\in$-初等，$j(\sup A)=\sup j``A$ 对有上界者成立——这里 $\zeta<\delta$ 且 $\alpha<\delta$，直截了当：$j(\alpha)=\bigcup_{\beta<\alpha} j(\beta)\supseteq\bigcup_\xi\alpha_\xi=\alpha$，且 $j(\alpha)=\sup_\xi j(\alpha_\xi)$ 由 $j$ 保 $\sup$ 得），
  $$j(\alpha)=\sup_\xi j(\alpha_\xi)=\sup_\xi\alpha_\xi=\alpha .$$
- *无界*：对 $\alpha<\delta$，令 $\alpha_0=\alpha$、$\alpha_{n+1}=j(\alpha_n)$、$\beta=\sup_{n<\omega}\alpha_n$。因为 $j(\delta)=\delta$、$j$ 严格增（在序数上）、$\alpha_n<\delta$，得 $\alpha_n<\delta$；因 $\delta$ 正则、$\omega<\delta$、$\delta$ 是正则极限基数，故 $\beta<\delta$。又
  $$j(\beta)=\sup_n j(\alpha_n)=\sup_n\alpha_{n+1}=\beta .$$
  故 $\beta\in\mathrm{Fix}_\delta$ 且 $\beta\ge\alpha$。∎
- *大小*：$\mathrm{Fix}_\delta$ 是无界子集；$\delta$ 正则意味着「$\delta$ 的每个无界子集序型为 $\delta$」——在 ZF 中 $\delta$ 正则卡正是此意（$\operatorname{cf}(\delta)=\delta$）；故 $|\mathrm{Fix}_\delta|=\delta$。**此步不暗用 AC**：正则基数的定义本身就是「任何无界子集序型为 $\delta$」。

### F3　分割语句的层级封闭

**命题。** 对 $c:[\delta]^\omega\to 2$，有 $c\in V_{\delta+1}$；且语句

$$
\mathsf{SP}(c,\delta)\ :\quad \exists H\subseteq\delta\ \big(\operatorname{otp}(H)=\delta\ \land\ \forall s\in[H]^\omega\ c(s)=c(\varnothing)\big)
$$

是 $V_{\delta+1}$ 内的一阶语句（$\delta$ 作参数）。

**证明。** 若 $s\subseteq\delta$ 可数，则 $\rho(s)\le\sup s+1<\delta$（因为 $\sup s<\delta$，$\delta$ 是极限序数）。故 $[\delta]^\omega\subseteq V_\delta$，$c\subseteq[\delta]^\omega\times2\subseteq V_\delta$，得 $c\in V_{\delta+1}$。序型 $\operatorname{otp}$ 在 $V_{\delta+1}$ 内有定义；$\forall s\in[H]^\omega$ 的量化范围是 $V_\delta$。故 $\mathsf{SP}$ 是 $V_{\delta+1}$ 内的一阶语句。

**推论 F3c。** $j\restriction V_{\delta+1}$ 是 $(V_{\delta+1},\in)$ 的非平凡初等自嵌入（因 $j(\delta)=\delta$、$j(V_{\delta+1})=V_{\delta+1}$）。

**要点**：$\mathsf{SP}$ 的量化范围止于 $V_{\delta+1}$；$j$ 在 $\delta$ 以上（$V_{\delta+2}$、$V_{\delta+3}$、…）的作用**不进入**该语句。

### F4　$j$ 在 $P(\delta)$ 上的作用只看 $V_{\delta+1}$

**命题。** $X\subseteq\delta\Rightarrow j(X)\subseteq\delta$，且映射 $X\mapsto j(X)$ 由 $j\restriction V_{\delta+1}$ 完全决定。故任何仅由 $j\restriction V_{\delta+1}$ 定义的对象（如 §4 的 $U_\delta$）都是**局部对象**。

**证明。** $X\in V_{\delta+1}$，$j(X)=\{j(x):x\in X\}$；因 $x\in X\subseteq\delta$ 有 $j(x)<j(\delta)=\delta$，故 $j(X)\subseteq\delta$。映射由 $j$ 在 $V_{\delta+1}$ 上的取值表确定。∎

### 1.5　术语（按文献标准表述，供下文引用）

- **AD**：所有实数集上的 $\omega$-长度完全信息博弈决定（每个 $A\subseteq\mathbb R$ 要么 I 有必胜策略，要么 II 有必胜策略）。**PD**：其投影决定性版本。
- **$\delta\to(\delta)^\omega_\mu$**：对每个 $c:[\delta]^\omega\to\mu$ 存在 $H\subseteq\delta$、$\operatorname{otp}(H)=\delta$，使 $c$ 在 $[H]^\omega$ 上为常值。
- **$\delta\to[\delta]^\omega_\mu$**：同上但 $c$ 在 $[H]^\omega$ 上取 $<\mu$ 个值。
- **Rowbottom**：$\forall\mu<\delta$, $\delta\to[\delta]^\omega_\mu$ 的 $<\omega$ 版本（对每个 $f:[\delta]^{<\omega}\to\mu$ 存在无界 $H$ 使每个 $[H]^n$ 上取 $<\mu$ 值）。
- **Jónsson**：$\forall f:[\delta]^{<\omega}\to\delta$ 存在无界 $H$ 使 $f\restriction[H]^{<\omega}$ 常值。
- **$\omega$-Jónsson 函数**：$f:[\delta]^\omega\to\delta$ 且 $\forall A\subseteq\delta\ (\operatorname{otp}A=\delta\Rightarrow f``[A]^\omega=\delta)$（Kunen 1971 组合半的对象）。
- **Chang**：$(\delta,\delta_0)\twoheadrightarrow(\cdot,\cdot)$ 型模型论转移；**与 $j$ 无接口**（见 2.2 A5）。

### 1.6　量词与「$\delta$ 层」约定

- $\delta$ 正则时，对 $H\subseteq\delta$：$\operatorname{otp}(H)=\delta$ $\Leftrightarrow$ $H$ 无界 $\Leftrightarrow$ $|H|=\delta$，三种写法等价，不隐含对不可良衍族的量词。「在 $\delta$ 层」指：一切对象与语句都在 $V_{\delta+1}$ 内；「在 $\delta$ 以上」指用到 $V_{\delta+2}$ 及以上的 $j$-作用。

---

## 2　V1：$\delta\to(\delta)^\omega$ 与 Rowbottom/Jónsson/Chang 类比

### 2.1 精确命题与量词

- **(V1$^+$)** $\forall c:[\delta]^\omega\to2\ \exists H\subseteq\delta\ (\operatorname{otp}(H)=\delta)\ \forall s\in[H]^\omega\ c(s)=c(\varnothing)$。
  （$\delta$ 上 $\omega$-长二着色的齐次集）
- **(V1$^-$)** $\exists c:[\delta]^\omega\to2\ \forall H\subseteq\delta\ (\operatorname{otp}(H)=\delta\ \Rightarrow\ \exists s,s'\in[H]^\omega\ c(s)\ne c(s'))$。
  （反例方向）
- **(V1R)** Rowbottom 型：$\forall f:[\delta]^{<\omega}\to\mu$（$\mu<\delta$）$\exists H\subseteq\delta$ 无界使 $f\restriction[H]^n$ 取 $<\mu$ 值，对所有 $n<\omega$。
- **(V1J)** Jónsson 型：$\forall f:[\delta]^{<\omega}\to\delta$ $\exists H\subseteq\delta$ 无界使 $f\restriction[H]^{<\omega}$ 常值。
- **(V1C)** Chang 型：$(\delta,\delta_0)\twoheadrightarrow(\cdot,\cdot)$ 的模型论转移。仅作对照。
- **(V1$^\dagger$)** $j$-不变着色问题：是否存在 $c\in V_{\delta+1}$ 由 $j$ 无参数定义（$j(c)=c$）且 $c$ 是 $\omega$-Jónsson 强着色？

### 2.2 具体机制与死点

**A1（由 $U_\kappa$ 造分割）。**
$U_\kappa=\{X\subseteq\kappa:\kappa\in j(X)\}$ 是 $\kappa$ 上的 $\kappa$-完备正规非主超滤子：
- *全*：对 $X\subseteq\kappa$，$j(X)\subseteq j(\kappa)$ 且 $\kappa<j(\kappa)$（$j$ 严格增、$j(\kappa)=\kappa_1>\kappa$），故「$\kappa\in j(X)$」与「$\kappa\notin j(X)$」恰一成立；后者等价于 $\kappa\in j(\kappa\setminus X)$（$j$ 保补）。
- *非主*：$\kappa\notin j(\{\alpha\})=\{j(\alpha)\}=\{\alpha\}$（$\alpha<\kappa$，$j(\alpha)=\alpha$）。
- *$\kappa$-完备*：$j$ 固定每个 $\gamma<\kappa$ 且 $j(\langle X_\alpha\rangle)=\langle j(X_\alpha):\alpha<\gamma\rangle$，同 §4 引理 U(3)。
- *正规*：$\kappa$ 是 $j$ 的临界点、$U_\kappa$ 由 $j$ 导出（$[f]_{U_\kappa}$ 由 $j(f)(\kappa)$ 表示），故 $U_\kappa$ 正规（标准论证）。
**死点**：把 $\kappa$ 层测度传成 $\delta$ 层的 (V1R)/(V1$^+$) 需要：
1. 同时固定 $\kappa_n$（$n<\omega$）的测度——$j$ 把它们逐个移位（$\kappa_n\mapsto\kappa_{n+1}$），没有同时固定的测度；
2. 标准「可测 $\Rightarrow$ Rowbottom」证明的常规形式（Rowbottom 1971）用**超幂的良基性/传递坍缩**与（各层节点上的）**测度一大集选择**；在 ZF 中这些正是 NS1/NS5 已处理的资源；
3. 即便证成，也只给 $\kappa$（或 $\delta$）一个已知型组合性质，**不是矛盾**（2.4 TT1）。

**A2（$j$-不变着色造 (V1$^-$)）——闸门 $(\dagger)$。**
设 $c$ 由 $j$ 无参数定义（$j(c)=c$）。取 $C=\mathrm{Fix}_\delta$（F2，club，$|C|=\delta$）；对 $s\in[C]^\omega$ 有 $j(s)=s$（$s$ 的每个元素被 $j$ 固定，逐点），于是
$$
c(s)=j(c)(j(s))=j(c(s)),\qquad c(s)\in C,\qquad
\boxed{\ c``[C]^\omega\subseteq C\ } .
$$
即 $c$ 在 $[C]^\omega$ 上取 $C$-值：$c$ **不是** $\omega$-Jónsson 强着色，不给 (V1$^-$)。
- 这是 NS2-B3 闸门 $(\dagger)$ 在本层的实体化（28 摘要墓碑 7）。
- **要点（本轮唯一的新观察）**：NS2-B3 的 $(N1)$ 缺口（$|C\cap\lambda^+|\overset{?}{=}\lambda^+$）源于 $\lambda^+$ 在 ZF 中不必正则；本任务的 $\delta=\eta^+$ **已证正则**（[第三十三轮 (5)](../01_主线/WellorderedBounds.md)），于是 $|C|=\delta$，闸门 $(\dagger)$ 被**填满并咬紧**。但咬紧的方向是「**$j$-不变着色必不强**」——**不是**「必有矛盾」。
- 要造 (V1$^-$) 必须用**非 $j$-不变**的着色（移动参数 $\kappa_n$ 型）；而 $j$ 把这些参数同步移位（不动点逃逸墙），只给合法的严格增 $\omega$-链（参数移动自洽墙，方案一 N1–N4 已封）。

**A3（用 $\delta$ 后继正则 + ZFC 弱紧致性归纳造 (V1$^-$)）。**
在 ZFC 中：$\delta\to(\delta)^2$ $\Rightarrow$ $\delta$ 弱紧致 $\Rightarrow$ $\delta$ 强不可达 $\Rightarrow$ $\delta\ne\eta^+$。
- 「弱紧致 $\Rightarrow$ 强极限」用基数算术 $2^\theta<\delta$（$\theta<\delta$）与后继正则（$2^\theta$ 的基数性、$\delta$ 的强极限性）；
- 「弱紧致 $\Rightarrow$ 不可达」用树性质 + 基数算术；
- 这些在无 AC 下不成立（2.4 TT1 给反例）。
**死点**：暗用 AC（红线 2）。

**A4（由 $j$ 的初等性直接推 (V1$^+$)）。**
想用 $j(c)=c$ 与「$j$ 作用在 $[H]^\omega$ 上」推齐次集：
- $j$ 把 $H$ 送到 $j(H)$ 而非 $H$；要 $j(H)=H$ 只能取 $H\subseteq\mathrm{Fix}_\delta$；
- 但此时 $c$ 在 $[H]^\omega$ 上未必常值（$c$ 至多 $j$-不变，而 $j$-不变 $c$ 在 Fix 上取 Fix 值——见 A2，**这正是反向的**）；
- 于是「$H\subseteq\mathrm{Fix}_\delta$ 且 $c\restriction[H]^\omega$ 常值」不推出「$c$ 有大小 $\delta$ 的齐次集」以外的信息；它只给**一个**齐次集的存在性尝试，且受阻于 A2 的方向。
**死点**：$j$ 只给「$j$-不变」的信息，给不出「无界齐次集」的存在；且 A2 说 $j$-不变着色在 Fix 上退化。

**A5（Rowbottom/Jónsson/Chang 的直接移植）。**
- *Rowbottom 型*：若 $\kappa$ 可测，ZFC 里得 $\kappa$ Rowbottom；搬到 ZF(j) 遇 A1 的选择型步骤；且 $\kappa$ 层的结果不能自动到 $\delta$ 层（$j$ 不固定 $\kappa_n$ 的测度）。
- *Jónsson 型*：ZFC 中「可测基数不是 Jónsson」的证明用超滤子/选择；结论只是「$\kappa$ 不具某性质」，无矛盾。
- *Chang 型*：模型论转移语句在 ZFC 中独立；ZF 中「可数模型」「型实现」所需的 Löwenheim–Skolem/紧致资源涉及选择；与 $j$ 无接口——$j$ 作用于 $V$，Chang 转移讲的是模型论结构，无 $j$ 的落脚点。
**死点**：已知定理移植 + 无接口。

### 2.3 逐条过四道红线

- **红线 1（I0/I1 强度校准）**：由 F3，V1 的全部语句与候选见证都在 $V_{\delta+1}$ 层，$j\restriction V_{\delta+1}$ 是初等自嵌入。按红线 1 操作化判据（28 摘要墓碑 1：只用 $j\restriction V_\lambda$、$V_{\lambda+1}$ 或 $L(V_{\lambda+1})$ 即能跑通者，在 ZFC+I1 或 ZF+I0 中相容），V1 的可用机制**全部落在该层以内**，不能利用 $j$ 的全局性。
- **红线 2（无选择底线）**：A3 暗用 AC（弱紧致—不可达）；A1 的树/分支选择暗用 AC$_\kappa$；把「$\delta$ 正则」换成「$\delta$ 后继」做弱紧致归纳同样暗用 AC。**直接挡死**。
- **红线 3（文献边界）**：「可测 $\Rightarrow$ Rowbottom」是 ZFC 定理（Rowbottom 1971）；Kunen 1971 的组合半（每个无限 $\nu$ 存在 $\omega$-Jónsson 函数，用 AC）与 28 摘要口径「$\mathsf{ZF}(j)$ 在 $\lambda^+$ 上无 $\omega$-Jónsson 函数」只是「ZFC 构造在无选择下失败」的重述；Chang 型转移与 $j$ 无接口。**全是已知，不是新矛盾**。
- **红线 4（禁撞区）**：A2 与 NS2-B3 的 $j$-不变着色闸门 $(\dagger)$ 同型；A5-Jónsson 与 NS2-B1（$\lambda^+$ 上 $\omega$-Jónsson 的重证）同型；A1 的测度迭代与 NS1（迭代超幂/直极限）同型；不碰 NS5 的 Ketonen/Mitchell 序。**全部撞已判死路线**。

**三墙自检**：缺 AC/DC 直接挡死（A1/A3）；不动点逃逸墙挡死 A2（$j$-不变着色在 Fix 上退化，移动参数被 $j$ 同步移位）；HOD amenability 不直接作用于 V1。

### 2.4 隐藏选择公理 + 校准反例（本轮自检）

**TT1（AD 校准反例）。** 若 $\mathsf{ZF}+\mathrm{AD}$ 相容，则其中
- $\omega_1=\omega^+$（后继）正则（AD 给 $\omega_1$ 正则性）；
- $\omega_1$ 是 Rowbottom 基数（Kleinberg）；
- $\omega_1$ 可测（Martin）；
- $\omega_1\to(\omega_1)^{<\omega}$ 型分割成立。

因此：
1. 「正则后继基数必无强分割性质」**不是** ZF 定理——任何由「$\delta$ 是正则后继」推出 $\delta\nrightarrow(\delta)^2$ 的论证，在 $\mathsf{ZF}+\mathrm{AD}$ 中必失败，说明它暗用 AC（红线 2）。
2. 反过来，若由 $j$ 证出 $\delta\to(\delta)^\omega$，也与 $\mathsf{ZF}+\mathrm{AD}$ 不冲突（$\omega_1$ 已满足更强分割），故这**不是**矛盾，只是一个组合定理。

**TT2（I1/I0 影子）。** 若 V1 只用 $j\restriction V_{\lambda+1}$ 的 I1 性质，则 ZFC+I1 已含同样结构，于是「矛盾」会被 I1 一致性否定——这不可能。故 V1 必须越到 $\delta$ 层；但越到 $\delta$ 层仍只是**独立型局部大基数假设**，不见矛盾。

**TT3（后继正则的红线）。** 若某步把「$\delta=\eta^+$ 正则」当作普通 ZFC 事实使用，须回到项目已证来源（[第三十三轮 (5)](../01_主线/WellorderedBounds.md)：$\operatorname{cf}(\eta^+)\ge\eta$ 来自 almost supercompact 的共尾度输入）；这一步**不能**换成「后继基数自动正则」（$\mathsf{ZF}\nvdash\mathrm{cf}(\kappa^+)\ne\omega$，28 摘要墓碑 6）。

### 2.5 裁决

**明确死胡同。** 死因：真/假两方向都不通向矛盾——(V1$^+$) 方向受 AD 校准示其相容；(V1$^-$) 方向暗用 AC（后继—弱紧致归纳）或撞 $j$-不变着色闸门；Rowbottom/Jónsson/Chang 只是 ZFC 已知定理的移植或无接口类比。

### 2.6 变体 V1′：AD 内模型内的分割与 $j$ 的比较（一个看似突破）

**设想**：$I_0$ 给 $L(V_{\lambda+1})\models\mathrm{AD}$，其中 $\lambda$ 层的分割性质（$\omega_1$ Rowbottom、$\Theta$ 正则等）与 $V$ 中 $j$ 导出的 $\kappa$ 可测冲突吗？

**检查**：
- $L(V_{\lambda+1})$ 的 $\mathrm{AD}$ 是关于 $L(V_{\lambda+1})$ 内实数集的；$V$ 的 $j$ 是 $V$ 上的类。
- $L(V_{\lambda+1})\models\mathrm{AD}$ 与 $V\models\mathrm{ZF}(j)$ 相容（$I_0$ 一致性给出模型）。
- 想「冲突」需要把 $L(V_{\lambda+1})$ 的分割结论**转回 $V$**：$L(V_{\lambda+1})$ 的 $\omega_1$ 等于 $V$ 的 $\omega_1$（$\mathbb R$ 相同故 $\omega_1$ 绝对），于是「$\omega_1$ 是 Rowbottom」这一断言在 $V$ 中也成立。
- 但 $V$ 中 $j$ 给 $\kappa$ 可测；$\omega_1<\kappa$，故这只是「两个可测基数」——无矛盾。
**死点**：红线 1（$I_0$ 校准）+ 红线 3（AD 后果已知）+ 无矛盾出口。

### 2.7 变体 V1″：Rowbottom 的 $j$-不变版本

**设想**：是否存在由 $j$ 无参数定义、$j$-不变、且能同时否定 (V1R) 的 $f$？

**检查（细化）**：对 $f:[\delta]^{<\omega}\to\mu$，若 $f$ 由 $j$ 无参数定义（$j(f)=f$），则对 $a\in[\mathrm{Fix}_\delta]^{<\omega}$，
$j(f(a))=j(f)(j(a))=f(a)$，故 $f(a)\in\mathrm{Fix}_\delta$。于是
$$
f``[\mathrm{Fix}_\delta]^{<\omega}\subseteq\mathrm{Fix}_\delta,\qquad |\mathrm{Fix}_\delta|=\delta,
$$
即 $j$-不变 $f$ 在 $[\mathrm{Fix}_\delta]^{<\omega}$ 上取至多 $\delta$ 个值。与 (V1R) 要求「$<\mu<\delta$ 个值」相比，这是**反向的**（$j$-不变 $f$ 取值太多，不是太少）。这只说明：
1. 由 $j$ 定义的 $f$ 不是 (V1R) 的见证；
2. 它**也不否证** (V1R)——(V1R) 说的是「$\exists H$」，$j$-不变 $f$ 只是其中一个给定的 $f$，对它有齐次集 $H$ 仍是可能的；
3. 要得到 (V1R) 的否定，需要 $\exists f\ \forall H\ \exists n\ (f\restriction[H]^n$ 取 $\ge\mu$ 值$)$ 的**存在者**，而 $j$-不变 $f$ 最多提供「$\exists f$」的候选，不提供全称部分。
**死点**：闸门 $(\dagger)$ 第三次说「$j$-不变对象退化」，方向仍是「不能造」，不是「矛盾」。

### 2.8 变体 V1‴：用 $\delta$ 层的 $j$-不变闭无界集与正则性「挤压」齐次集

**设想**：$\mathrm{Fix}_\delta$ 是 $j$-不变 club；若 $c$ 是 $j$-不变着色，则 $c$ 在 $\mathrm{Fix}_\delta$ 上退化（A2）。那么对 $j$-不变 $c$，(V1$^+$) 是否总成立（因为 $c$ 在某个 club 上常值）？

**检查**：
- $j$-不变 $c$ 在 $[C]^\omega$ 上取 $C$-值；但「取 $C$-值」不等于「常值」，$c$ 在 $[C]^\omega$ 上仍可取 $\delta$ 个值。
- 要在 $[C]^\omega$ 上找到常值 $H\subseteq C$，需要的正是 Rowbottom 型的齐次集定理——而那是 A1/A5 的未决问题（且要用选择）。
- 且 $c$ 是 $j$-不变这个额外条件只强化了「$c$ 退化」，不给出「$c$ 有齐次集」的证明或否证。
**死点**：循环 —— 要证 (V1$^+$) 需要齐次集定理；$j$-不变性只给退化，不给齐次集。

### 2.9 变体 V1⁗：用 $c$ 与 $j(c)$ 的差异造局部冲突

**设想**：若 (V1$^-$) 由某个 $c\in V_{\delta+1}$ 实现，则 $j(c)$ 也在 $V_{\delta+1}$；$j$ 对 $c$ 的作用不是恒等（$\delta$ 层 $j$ 已动），能否用 $c$ 与 $j(c)$ 的差异造矛盾？

**检查**：$c$ 的「坏性」是 $V_{\delta+1}$ 内的一阶语句，$j\restriction V_{\delta+1}$ 初等给出 $j(c)$ 也「坏」——只是一致性，不是矛盾；要矛盾需 $c$ 与 $j(c)$ 的局部冲突，而 $j(c)\ne c$ 一般（$c$ 用移动参数定义）。移动参数 $\kappa_n$ 使 $j(c)$ 的取值表被移位——这正是「参数移动自洽墙」（方案一 N1–N4 已封）。
**死点**：初等性只给「$j(c)$ 同样坏」，无局部冲突；参数移动墙。

---

## 3　V2：无穷博弈/决定性（AD 型）

### 3.1 精确命题

- **Q2a** $\mathsf{ZF}(j)\vdash\neg\mathrm{AD}$ ？
- **Q2b** $\mathsf{ZF}(j)+\mathrm{AD}$ 相容吗？
- **Q2c** $\mathsf{ZF}(j)$ 是否推 $\mathrm{PD}$ 或「$\omega_1$ 可测/Rowbottom」等决定性后果？
- **Q2d** 决定性导出的分割/超滤结论与 $j$ 的结构是否冲突？

### 3.2 具体机制与死点

**M1（$j$ 对实数博弈是盲区）。** 由 F1，$j\restriction V_\kappa=\mathrm{id}$，$j$ 逐点固定 $\mathbb R$、$\mathcal P(\mathbb R)$、每个收益集 $A\subseteq\mathbb R$、每个策略 $\sigma$。于是：
- AD 的任何见证（策略）都在 $j$ 的不动区内，$j$ 不能通过「移动收益集/策略」制造矛盾；
- 「$j$ 初等 $\Rightarrow$ 关于 $\mathbb R$ 的某命题」这类推理里，$j$ 在相关对象上就是恒等，不提供新信息；
- 若 AD 在 $V$ 中成立，它与 $j\restriction V_\kappa=\mathrm{id}$ 相容（AD 在 $V_\kappa$ 内，$j$ 在 $V_\kappa$ 上恒等）。
**死点**：要越过 $j$ 的恒等区必须用 $j$ 在 $\delta$ 以上的作用，而 AD 是关于 $\mathbb R$ 的纯低层语句。

**M2（$I_0$ 校准：决定性 + 嵌入可共存）。**
Woodin：$I_0$（存在初等 $j:L(V_{\lambda+1})\to L(V_{\lambda+1})$，$\lambda=\kappa_\omega(j)$）推 $L(V_{\lambda+1})\models\mathrm{AD}$。$L(V_{\lambda+1})$ 含全部 $V_{\lambda+1}$ 与 $\mathbb R$，其中 $j$ 正是一个嵌入。因此「决定性 + 一个 $V_{\lambda+1}$ 层初等自嵌入」**在 $\mathsf{ZF}+I_0$ 中相容**。任何只用 $j\restriction V_{\lambda+1}$ 或 $L(V_{\lambda+1})$ 信息的决定性-冲突论证，在 $\mathsf{ZF}+I_0$ 中可逐字复现，必已被否定（红线 1）。
**死点**：直接撞红线 1 的 $I_0$ 校准。

**M3（决定性的分割/测度结论与 $j$ 的测度）。**
AD 的已知后果：$\omega_1$ 可测（Martin）、$\omega_1$ 是 Rowbottom（Kleinberg）、$\omega_1\to(\omega_1)^{<\omega}$ 型分割、$\Theta$ 的正则性等。这些与 $j$ 导出的 $\kappa$ 可测、$U_\kappa$ 共存：
- 「两个可测基数」本身无矛盾（AD 下 $\omega_1$ 已可测，$j$ 再给 $\kappa$ 可测）；
- 想用 Mitchell 序/超滤子代数把它们序化，就需要 DC 型资源（NS5-E2 已判死）；无选择下 Mitchell 序的良基性本身是 ZFC 定理（红线 3）；
- B3 已记录：**AD/Solovay 下 $\omega_1$ 可测**，即「后继基数上有完备超滤子」本身不矛盾（红线 4 的 Solovay 校准）。
**死点**：既无矛盾出口，又撞已知与禁撞区。

**M4（AD $\Rightarrow$ HOD$\models$AC 的改道）。**
若想把 AD 用于 HOD 一侧：AD 下 HOD 满足 AC，而 $j$ 不变 HOD；若能把 $j\restriction\mathrm{HOD}$ 变成 HOD 内的可用类，Kunen 型分割即闭合——但这正是 **HOD amenability 缺口**（$j\restriction\mathrm{HOD}$ 未必 amenable；项目方案三 N1–N4 已封死「全局分离集合 / 正规理想 / $j\restriction\mathrm{HOD}$ 可和性」路线）。
**死点**：直接撞 HOD amenability 禁撞区。

**M5（决定性与 wellordered collection）。**
Goldberg 的 wellordered collection lemma 从 $j$ 给弱的命中集原则；有人可能想「AD 与之冲突」。但：
- AD 与 DC 型弱选择相容（AD 本身给 $\mathrm{DC}_{\mathbb R}$ 等），与「命中集」型弱原则无已知冲突；
- 「冲突」的证明要么用 AC，要么无出口。
**死点**：无接口 + 无矛盾出口。

**M6（$\mathrm{PD}$ 与 $L(\mathbb R)$ 的 $j$）。**
- $\mathrm{PD}$ 是关于实数集投影层的决定性语句；$j$ 在 $\mathbb R$、$\mathcal P(\mathbb R)$ 上恒等（F1）。
- $L(\mathbb R)$ 是**真类**（含全部序数），$j$ 在 $L(\mathbb R)$ 上**不是**恒等：$j(\alpha)\ne\alpha$ 对 $\alpha\ge\kappa$。但 $j(L(\mathbb R))=L(j(\mathbb R))=L(\mathbb R)$（$L$ 由 $\mathbb R$ 与序数可定义），故 $j\restriction L(\mathbb R)$ 是初等自嵌入。
- 「$L(\mathbb R)\models\mathrm{PD}$」是由 $\mathbb R$ 可定义的一阶语句；$j$ 初等性只给「若真则真」的自洽重述，无矛盾。
- 更要紧：$\mathrm{PD}$ 的实质内容（$\mathbb R$ 上的博弈）在 $V_\kappa$ 内已被 $j$ 恒等，$j$ 在 $L(\mathbb R)$ 高层的非恒等部分与 $\mathrm{PD}$ 的语句不交换（$\mathrm{PD}$ 只量化到实数集的投影层，不量化到 $\kappa$ 以上）。
**死点**：$j$ 在 $L(\mathbb R)$ 上虽有作用点，但与 $\mathrm{PD}$ 无逻辑接口；且 $I_0$ 校准（$L(V_{\lambda+1})\models\mathrm{AD}$ 已含 $\mathrm{PD}$）。

### 3.3 逐条过四道红线

- **红线 1**：M2 的 $I_0$ 校准直接判死：只用 $j\restriction V_{\lambda+1}$、$L(V_{\lambda+1})$ 的决定性-冲突论证在 $\mathsf{ZF}+I_0$ 中相容。要避开只有用 $j$ 在 $\delta$ 以上或全 $V$ 的全局性；而 AD 是 $V_\kappa$ 内语句，$j$ 在那里恒等（M1），**没有可用的跨层机制**。
- **红线 2**：AD 本身不依赖选择；任何「决定性 + 若干选择型推理与 $j$ 冲突」的路线，其选择型步骤落在 DC/Mitchell 序或 HOD 一侧（M3/M4），**暗用 DC**。
- **红线 3**：AD $\Rightarrow$ $\omega_1$ 可测 / Rowbottom 是已知定理；由 $j$ 或 AD 推出 $\neg$AC 是已知（Kunen；二者同向）。无新结论。
- **红线 4**：NS2-B3 的 Solovay 校准（后继可测不矛盾）；NS5 的 Mitchell 序/超滤子代数；NS2-B1 的后继正则性缺口；HOD amenability 路线（方案三 N1–N4 已封）。**禁撞区**。

**三墙自检**：HOD amenability 挡 M4；缺 AC/DC 挡 M3 的 Mitchell 序比较；不动点逃逸墙在 M1 中以「$j$ 在 $V_\kappa$ 上恒等」的形式直接封死实数层。**直接挡死**。

### 3.4 裁决

**明确死胡同。** 死因：$j$ 在 $V_\kappa$（含 $\mathbb R$、$\mathcal P(\mathbb R)$、全部策略与收益集）上恒等，故决定性对 $j$ 完全无感；$j$ 在 $L(\mathbb R)$ 上的非恒等部分与 $\mathrm{PD}$ 无逻辑接口（M6）；$I_0$ 校准（$I_0\Rightarrow L(V_{\lambda+1})\models\mathrm{AD}$）使「局部 $j$ + 决定性」的相容性成为已知范例；决定性的已知后果（$\omega_1$ 可测/Rowbottom）与 $j$ 无冲突。

### 3.5 变体 V2′：博弈长度与 $j$（定性检查）

**设想**：用 $\delta$-长博弈（长度 $\delta$，而非 $\omega$）与 $j$ 相遇——$j$ 在 $\delta$ 层不再恒等。

**检查**：
- $\delta$-长博弈的收益集是 $A\subseteq\delta^\delta$；$j$ 把 $\delta^\delta$ 送到 $j(\delta)^{j(\delta)}=\delta^\delta$（$j(\delta)=\delta$）。
- 决定性（$\mathrm{AD}_\delta$）需 $\delta$ 层决定；若假设，则 $j$ 不恒等于此层（$j\restriction\delta\ne\mathrm{id}$），有作用点。
- 但 $\mathrm{AD}_\delta$ 与 AC 冲突是已知（AC 下 $\delta$-长博弈可由超限构造造出不决定者）；**这与 $\mathsf{ZF}(j)$ 是否冲突**？—— $\mathrm{AD}$ 与 $j$ 的相容性已由 $I_0$ 校准（层内）；$\delta$ 层无已知的 AD 相容模型。
- 更关键：$\delta$-长博弈决定性在 ZF 下甚至**不知是否一致**（如 $\mathrm{AD}_{\omega_1}$ 的相容性未定），因此**假设**它没有一致性保证，用它做反证毫无意义（会成「假设一个不知一致的命题与 $j$ 矛盾」→ 不能说 $j$ 矛盾）。
**死点**：无一致性保证的假设（方法论死）+ 红线 1（层内）+ 红线 3（$\mathrm{AD}_\delta$ 与选择冲突是已知）。

### 3.6 变体 V2″：Borel/Open 决定性（$\mathsf{PD}$ 的弱版本）与 $j$ 的「不动性」

**设想**：$g\in j(X)$ 型像成员论证需要 $j$ 在「博弈对象」上移动；若 $A$ 是 Borel 集（由开集经可数运算生成），则 $A\in V_{\omega+2}\subseteq V_\kappa$，$j(A)=A$——$j$ 完全不移动 Borel 集。故「Borel 决定性 + $j$」无作用点。

**检查**：Borel 决定性在 $\mathsf{ZFC}$ 下是定理（Martin 1975），本身就与 $j$ 的强假设相容，无矛盾。故无「突破」可能。
**死点**：$j$ 恒等区 + Borel 决定性已知。

---

## 4　V3（自拟）：$j$-导出的 $\delta$-超滤子 $U_\delta$ 的完备性层级

### 4.1 定义与可证事实

设 $\delta=\eta^+$ 正则、$j(\delta)=\delta$。定义
$$
U_\delta:=\{X\subseteq\delta:\ \delta\in j(X)\}.
$$

**短引理 U（$\mathsf{ZF}(j)$）。**
1. $U_\delta$ 是 $\delta$ 上的非主超滤子：对每个 $X\subseteq\delta$，恰有 $X\in U_\delta$ 或 $\delta\setminus X\in U_\delta$（$j$ 保补、$j(\delta)=\delta$）；非主：$j(\{\alpha\})=\{j(\alpha)\}\not\ni\delta$。
2. 均匀：有界 $B\subseteq\delta$ 时 $j(B)\subseteq j(\sup B+1)<\delta$，故 $B\notin U_\delta$。
3. $\kappa$-完备：若 $\gamma<\kappa$，$j(\gamma)=\gamma$，$\langle X_\alpha:\alpha<\gamma\rangle$ 逐项属于 $U_\delta$，则 $j(\langle X_\alpha\rangle)=\langle j(X_\alpha):\alpha<\gamma\rangle$，故 $\delta\in j(\bigcap_{\alpha<\gamma}X_\alpha)$。特别地 $\omega$-完备。
4. **不能**由初等性直接得到 $\delta$-完备或正规：标准证明在「$\alpha<\delta$ 处 $j(\alpha)=\alpha$」用到 $\alpha<\kappa$，而 $\delta$ 层上 $j(\kappa)=\kappa_1\ne\kappa$（$\kappa<\delta$）。要证 $\delta$-完备需控制 $j$ 在指标 $\beta\in\delta\setminus j``\delta$ 处的值（$j(\langle X_\alpha\rangle)(\beta)$ 不是某个 $j(X_\alpha)$）——这正是 **序数作用缺口**（NS4-D1a）在超滤子上的同型，也是**不动点逃逸墙**。

**证明（1）**。$X\subseteq\delta$ $\Rightarrow$ $j(X)\subseteq j(\delta)=\delta$。$\delta\in j(X)$ 或 $\delta\notin j(X)$，恰一成立；$\delta\notin j(X)\Leftrightarrow\delta\in j(\delta\setminus X)=j(\delta)\setminus j(X)$（$j$ 保补）。非主：$j(\{\alpha\})=\{j(\alpha)\}$，$j(\alpha)\ne\delta$（$j$ 严格增、$\alpha<\delta$、$j(\delta)=\delta$，故 $j(\alpha)<\delta$）。

**证明（2）**。$B\subseteq\delta$ 有界，$\gamma=\sup B+1<\delta$。$j(B)\subseteq j(\gamma)$。$j(\gamma)$：因 $\gamma<\delta$ 且可能 $\ge\kappa$，$j(\gamma)$ 可 $>\gamma$，但 $j(\gamma)<j(\delta)=\delta$（$j$ 严格增）。故 $j(B)\subseteq\delta$ 且 $\delta\notin j(B)$。

**证明（3）**。设 $\gamma<\kappa$。$j\restriction\gamma=\mathrm{id}$（F1）。$j(\langle X_\alpha\rangle)=\langle j(X_\alpha):\alpha<\gamma\rangle$（$j$ 保序列）。若每个 $X_\alpha\in U_\delta$，即 $\delta\in j(X_\alpha)$，则 $\delta\in j(\bigcap_{\alpha<\gamma}X_\alpha)$（因为 $j(\bigcap_{\alpha<\gamma}X_\alpha)=\bigcap_{\alpha<\gamma}j(X_\alpha)\ni\delta$）。∎

**证明（4）的要点**。设 $\gamma=\kappa<\delta$，$\langle X_\alpha:\alpha<\kappa\rangle$ 逐项 $X_\alpha\in U_\delta$。要证 $\delta\in j(\bigcap_{\alpha<\kappa}X_\alpha)$，而
$$
j\Big(\bigcap_{\alpha<\kappa}X_\alpha\Big)=\bigcap_{\beta<j(\kappa)} j(\langle X_\alpha\rangle)(\beta).
$$
注意 $j(\kappa)=\kappa_1\ne\kappa$（$\kappa<\kappa_1$）；并且 $j(\langle X_\alpha\rangle)(j(\kappa))=j(X_\kappa)$ 只给 $\beta=\kappa_1$ 处，而 $\delta$ 处 $j(\langle X_\alpha\rangle)(\delta)$ 不是任何 $j(X_\alpha)$（$\delta\notin\{\kappa_1\}$）；又 $\kappa_1<j(\delta)=\delta$，故 $\delta>\kappa_1$。于是「逐项 $\delta\in j(X_\alpha)$」读不到 $\delta\in j(\bigcap)$。控制 $j(\langle X_\alpha\rangle)$ 在 $\delta$ 处的值，即需 $j$ 在 $\delta\setminus j``\delta$ 上的作用。这就是缺口（序数作用缺口 / 不动点逃逸墙的同一处）。

### 4.2 把 $U_\delta$ 送进分割的诱惑与死点

- 若 $U_\delta$ 是 $\delta$-完备正规测度，则按 Rowbottom/Ulam 型论证可得 $\delta$ 上的强分割性质（甚至「$\delta$ 可测」），再与「$\delta=\eta^+$ 后继」撞——**但这条「与后继矛盾」只在 ZFC 中成立**。
- ZFC 证「可测基数不可为后继」；$\mathsf{ZF}+\mathrm{AD}$ 中 $\omega_1=\omega^+$ 可测给出反例（M3/Solovay 校准）。因此即便 (4) 的完备性被证成，也**不产生矛盾**。
- 想用 $U_\delta$ 做 Rowbottom：常规证明用 $\delta$-完备性 + 树分支选择；前者卡在 (4)，后者要 AC$_\omega$。
- 想用 $U_\delta$ 做「$\delta$ 上 $\omega$-Jónsson 强着色」：闸门 $(\dagger)$（A2）说 $j$-不变对象在 Fix 上退化，行不通。

### 4.3 逐条过四道红线

- **红线 1**：$U_\delta$ 只由 $j\restriction V_{\delta+1}$ 决定（F4），是局部对象；任何只用 $j\restriction V_{\delta+1}$ 的论证都在「$V_{\delta+1}$ 有初等自嵌入」的局部假设内可复现。按红线 1 操作化判据，这不构成 $\mathsf{ZF}(j)$ 的新矛盾。
- **红线 2**：Ulam 矩阵 / 树论证 / 「测度 $\Rightarrow$ Rowbottom」的分支选择都要 AC$_\omega$ 或 DC；$\delta$-完备性本身的证明要跨过 $j(\kappa)=\kappa_1$（不动点逃逸墙）。**直接挡死**。
- **红线 3**：「可测 $\Rightarrow$ Rowbottom」（ZFC）与「可测基数不可为后继」（ZFC）都是已知 ZFC 定理；后者在 $\mathsf{ZF}$ 中已被 AD 校准反例否证。若仅重证「$j$ 给 $\kappa$ 可测」，这是已知。
- **红线 4**：$U_\kappa$ 的测度/迭代含量在 NS1（迭代超幂）、NS5（超滤子代数、Ketonen 序）、NS2-B3（Solovay 校准）都已出现；$\delta$-完备化的失败点与 NS4-D1a 的序数作用缺口同型。**撞禁撞区**。

**三墙自检**：不动点逃逸墙直接挡死（$j(\kappa)=\kappa_1$ 破坏 $\delta$-完备/正规的标准证明）；缺 AC/DC 挡死树论证；HOD amenability 不直接作用。

### 4.4 裁决

**明确死胡同。** 死因：$U_\delta$ 只有 $\kappa$-完备（被 $j(\kappa)=\kappa_1$ 卡住），$\delta$-完备化正是序数作用缺口/不动点逃逸墙；即便升级成 $\delta$-完备正规测度，$\mathsf{ZF}+\mathrm{AD}$ 的 $\omega_1$ 可测校准说明「后继基数上可测」不矛盾；再想做分割还要 AC。三条出口全堵。

### 4.5 变体 V3′：$U_\delta$ 的「跳跃」与 $j$ 在指标集上的移位

**设想**：$U_\delta$ 的「$\kappa$-完备但非 $\delta$-完备」是跳跃；能否用这个跳跃造下降链/矛盾？

**检查**：
- 下降链需要「$U_{\delta_n}$ 严格下降」的序列，其中 $\delta_n$ 由 $j$ 迭代得到；但 $j$ 把 $\delta_n$ 移到 $\delta_{n+1}$，且 $j(U_\delta)$ 是 $U_{j(\delta)}=U_\delta$（$j(\delta)=\delta$），故 $U_\delta$ 是 $j$-不变对象。
- $j$-不变的对象在 $\mathrm{Fix}_\delta$ 上退化（闸门 $(\dagger)$），不能在 $\mathrm{Fix}_\delta$ 上区分「完备度」。
- 于是「跳跃」只发生在 $j$-不动点以外，$j$ 不能在这些点上做序比较（$j$ 把这些点移位）。
**死点**：闸门 $(\dagger)$ + 不动点逃逸墙；且 $U_\delta$ 本身 $j$-不变，无 $j$-可分辨的差异。

---

## 5　存活候选的最小试金石引理

**本轮无存活候选**（0 个【有希望推进】，0 个【弱存活-I1 可复现】）。为使本节不空置，列出三条「若将来重启，1 轮内必须先判」的最小试金石（**均不构成存活**；每条两侧皆非 $\bot$，即证明或不证明都不自动给矛盾）：

- **T1（V1）**：在 $\mathsf{ZF}(j)$ 下，能否写出 $c\in V_{\delta+1}$ 使 $\forall H\subseteq\delta$（$\operatorname{otp}H=\delta$）$\exists s,s'\in[H]^\omega$ 有 $c(s)\ne c(s')$？
  若不能，V1 反例方向永久关闭；若能，须同时检查 $c$ 是否 $j$-不变（若是，与闸门 $(\dagger)$ 冲突——$c``[\mathrm{Fix}_\delta]^\omega\subseteq \mathrm{Fix}_\delta$ 且 $|\mathrm{Fix}_\delta|=\delta$）。
- **T2（V2）**：$\mathsf{ZF}(j)$ 是否 $\vdash\neg\mathrm{AD}$？
  1 轮内只判定：$j\restriction V_\kappa=\mathrm{id}$ 是否能与 AD 的任一后果（$\omega_1$ 可测/Rowbottom）在 $V_\kappa$ 内冲突——结论：不能（$j$ 恒等）。
- **T3（V3）**：$U_\delta$ 是否 $\delta$-完备？
  若是，则 $\delta$ 上有 $\delta$-完备均匀超滤子（AD 校准说这不矛盾）；若否，请给一条长度 $<\delta$ 的失败序列（需控制 $j$ 在 $\delta\setminus j``\delta$ 指标处的值）。

**为何三条都不算「存活」**：它们都是**独立型**问题，两侧皆不产生 $\mathsf{ZF}(j)$ 矛盾（T1 的「能」需再撞闸门；T2 的「能」需跨 $I_0$ 校准；T3 的「是」撞 AD 校准、「否」需新缺口）。故只作重启入口，不计存活。

---

## 6　死胡同墓碑（可复用）

1. **分割语句的层级封闭性。** 任何 $[\delta]^\omega\to2$ 的着色、同质集、决定性语句都在 $V_{\delta+1}$ 内；$j$ 的初等性在这一层封闭，分割/博弈论证**读不出 $j$ 的全局性**。要触碰全局性必须把语句抬到 $V_{\delta+2}$ 以上（对 $\mathcal P(\mathcal P(\delta))$ 的作用、类迭代），那已不是「分割」命题。
2. **后继基数—弱紧致性的 ZFC 归纳不能无 AC。** $\delta\to(\delta)^2\Rightarrow$ 弱紧致 $\Rightarrow$ 强不可达 $\Rightarrow\ \delta\ne\eta^+$，用 AC。$\mathsf{ZF}+\mathrm{AD}$ 中 $\omega_1=\omega^+$ 是 Rowbottom（Kleinberg），故任何「正则后继必无强分割」的论证在 ZF 中假。
3. **$j$-不变着色必在 $\mathrm{Fix}_\delta$ 上退化。** $c$ 由 $j$ 无参数定义 $\Rightarrow c``[C]^\omega\subseteq C$，$C=\mathrm{Fix}_\delta$ 是 club；$\delta$ **正则**使 $|C|=\delta$，闸门 $(\dagger)$ 在这里被填满——但填满的效果是「$j$-不变着色不可能强」，**不是**矛盾。要造强着色必须用非 $j$-不变量（移动参数），而 $j$ 同步移位这些参数（不动点逃逸墙）。
4. **$j$ 在 $V_\kappa$ 上恒等是实数集（乃至 $P(\mathbb R)$）上的绝对盲区。** $\mathbb R$、$\mathcal P(\mathbb R)$、每个策略、每个收益集全被 $j$ 固定；$j$ 在 $L(\mathbb R)$ 上确有作用点（序数 $\ge\kappa$ 会动），但与 $\mathrm{PD}$ 无逻辑接口（M6）。「决定性 vs $j$」的战场只能在 $\delta$ 以上，而 AD 是低层语句。
5. **$I_0$ 校准：$I_0\Rightarrow L(V_{\lambda+1})\models\mathrm{AD}$。** 「决定性 + 一个 $V_{\lambda+1}$ 层初等自嵌入」相容；只用该层的冲突论证直接判死。
6. **$U_\delta$ 只有 $\kappa$-完备。** 完备度被 $j(\kappa)=\kappa_1$ 卡住；$\delta$-完备化 $\equiv$ 控制 $j$ 在 $\delta\setminus j``\delta$ 指标处的值（序数作用缺口，NS4-D1a 同型）。且即便升级也不矛盾（AD 下 $\omega_1$ 可测）。
7. **「可测 $\Rightarrow$ Rowbottom/Jónsson」等一串 ZFC 蕴含的选择依赖。** 无 AC 下可测基数可以很多且正则性不明；这些蕴含的证明要么用分支选择（AC$_\kappa$），要么用超滤子迭代（需 DC）。
8. **AD $\Rightarrow$ $\omega_1$ 可测 / Rowbottom 是已知定理，不是 $\mathsf{ZF}(j)$ 的新矛盾。** 且 AD/Solovay 下「后继基数上有完备正规测度」本身相容。
9. **Chang 型转移**：无 $j$-接口，无选择下 Löwenheim–Skolem/型实现需选择资源，不进入路线表。
10. **$\mathrm{AD}_\delta$（$\delta$-长博弈）无一致性保证。** 假设一个不知一致的命题再与 $j$ 矛盾，不能写成 $\mathsf{ZF}(j)$ 不一致（方法论死）；且 $\mathrm{AD}_\delta$ 与选择冲突是已知。
11. **Borel 决定性（Martin）是 ZFC 定理**，与 $j$ 相容；Borel 集在 $V_{\omega+2}\subseteq V_\kappa$ 内被 $j$ 固定——无作用点。

---

## 7　隐藏选择公理 + I1 校准——「看似能突破」的三例自检

- **S1**：由 $U_\kappa$ 做 Rowbottom $\Rightarrow\delta\to(\delta)^\omega$ $\Rightarrow$ 与「$\delta$ 后继」冲突。
  自检：最后一步「与后继冲突」在 ZF 中不成立（AD 校准，TT1）；Rowbottom 证明用选择；$I_1$ 影子：ZFC+I1 的模型中 $\kappa$ 可测同样成立。**不过关。**
- **S2**：用 AD 的 $\omega_1$ 可测与 $j$ 的 $\kappa$ 可测，通过 Mitchell 序排斥。
  自检：Mitchell 序的无选择版本需 DC（NS5-E2）；AD 下两测度共存本身无矛盾；且 $\omega_1$ 可测与 $\kappa$ 可测都是已知结论。**不过关。**
- **S3**：$U_\delta$ 若 $\delta$-完备则 $\delta$ 可测，与「$\delta$ 后继」矛盾。
  自检：该「矛盾」本身被 $\mathsf{ZF}+\mathrm{AD}$ 的 $\omega_1=\omega^+$ 可测反驳；且 $\delta$-完备的证明跨不过 $j(\kappa)=\kappa_1$；$I_1$ 影子：$\kappa$ 上 $\kappa$-完备测度在 I1 里已有。**不过关。**

**S4（补）**：能否通过 $M_2$ 的内模型（$L(V_{\lambda+1})$）把 AD 的分割结论搬进 $V$ 来与 $j$ 撞？
自检：搬回 $V$ 后用到的只是 $\omega_1$ 的 Rowbottom（$V$ 中亦真），与 $\kappa$ 可测并存，无矛盾；且整体在 $I_0$ 模型中已实现（红线 1）。**不过关。**

三例（+S4）均未通过「隐藏选择公理 + I1 校准」自检，故**无一可报【有希望推进】**。

---

## 8　自检声明

- **只写本文件**：`work/ds_C2_NS6_partition_games.md`；未修改 `STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 中任何现有文件。
- **未读** `D:\CodexData\`；**未读** `work/gpt_log/`。
- **未写 Lean**；未新建任何 Lean 文件。
- **skill 检查**：本会话可用 skill 目录中无集合论 / 无选择组合学 / 无穷博弈 / 大基数匹配项（列出的 office、游戏、渲染等均不相关），未加载任何 skill。
- **未越界断言**：未宣称 $\mathsf{ZF}(j)$ 一致或不一致；所有「已证」为短引理级别（F1–F4、U 的 1–3），无长证明。
- **未重复 NS1–NS5 已判死路线**：未做迭代超幂/直极限、未做无选择基数算术/$\Theta$ 跳变、未做 Berkeley 阶梯、未做 $L(V_\lambda)$ 内模型刚性、未做 Ketonen/Mitchell 超滤子代数；未碰第 19–27 轮读数外壳线与方案一/方案三 N1–N4 结论。
- **任务板**：开工前已读 task-41 并确认持有（owner 为本代理，status in_progress）；完成后置 complete。
- **文献级别**：AD 的后果、$I_0\Rightarrow\mathrm{AD}$、可测 $\Rightarrow$ Rowbottom 按标准文献共识引用，未逐页核对编号；本轮结论只依赖其定性方向。
