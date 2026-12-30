# 修复方向一：把 $h$ 取成 $j$ 的固定点，并重证共同限制与有限测试

> 工作稿（方向一专稿）。作者：repair-high（task-2）。**唯一写入文件**：`work/02_repair_direction1.md`；未修改任何其它文件。
> 所有“已证”均指从项目现有定义与 $\mathsf{ZF}(j)$ 假设出发的纸面推导；“条件”指依赖尚未在原文给出的前提；“未证/障碍”明确标注。
> 记号：$\kappa=\operatorname{crit}(j)$，$\kappa_i=j^i(\kappa)$，$\delta=\sup_{i<\omega}\kappa_i$，$Q_i=j^i(j\restriction V_\Gamma)$（正确读法见 §2.1），$h$ 为 [AdaptiveCover §2](../01_主线/AdaptiveCover.md) 的“第一处无界外移高度”。

---

## 0　结论摘要（先读）

**本报告的核心发现：第十三轮审计的核心前提“$Q_i$ 只保证最终固定 $\alpha<\delta$”是错的。** 在项目一贯使用的读法 $Q_i=j^i(j\restriction V_\Gamma)$（把 $j^i$ 作用在集合 $j\restriction V_\Gamma$ 上）下，$Q_i$ 是 $V_\Gamma$ 的初等自嵌入，且：

> **引理 F（最终固定引理，本报告新证，已证）** 取任意 $j$-不动点 $\Gamma>h$，且 $\Gamma$ 为 epsilon 数（$\omega^\Gamma=\Gamma$）。则
> $$\forall\alpha<\Gamma\quad\exists N<\omega\quad\forall i\ge N\quad Q_i(\alpha)=\alpha.$$
> 即 **每个 $\alpha<\Gamma$ 都被充分晚的 $Q_i$ 固定**，与 $\alpha$ 是否在 $[\delta,h)$、是否是 $j$ 的不动点无关。

由此立即推出（详见 §2–§3）：

1. **不需要**把 $h$ 换成更高的 $j$ 固定点。原 $h$ 的共同限制（AdaptiveCover §2）证明本来就成立，且不依赖 $Q_i$ 或 $j(h)=h$。
2. **有限测试非空（TestChain §5）与可移动性引理（AdaptiveCover §3）的见证确实存在**：对任意有限的超滤子批 $E_0,\ldots,E_m$，存在 $N$ 使 $\operatorname{Fix}(Q_N)\cap h\in E_l$（$l\le m$），且 $Q_N(h)=h$，于是 $Q_N\restriction V_h$ 是合格候选。原证明的“尾交”思路正确，缺的只是引理 F 这一句。
3. **$Q_i(h)=h$ 对所有充分大的 $i$ 成立，不需要先证 $j(h)=h$**（后者只在 CofinalityMerge §1 用共尾度等地方才需要；见 §3）。
4. **字面意义上的“把 $h$ 换成更高的 $j$ 固定点 $h'$”不可走**（FixedHeightAudit §6 的障碍是真实的，并且可以精确化）：对任何 $h'>h$，限制族 $\{q\restriction V_{h'}:q\text{ 合格}\}$ **不是集合**（在坐标 $h$ 上的值无界），且存在合格 $q$ 使 $q(h)>h'$，故 $q\restriction V_{h'}$ 不映入 $V_{h'}$。原“用替代选出一个重复限制”的机制整体失效（§4）。
5. **$[\delta,h)\subseteq\operatorname{Fix}(j)$ 既不必要，而且为假**：$\beta=\delta+\kappa\in[\delta,h)$，$j(\beta)=\delta+\kappa_1>\beta$，但 $Q_i(\beta)=\beta$ 对一切 $i\ge1$ 成立（§5）。FixedHeightAudit §3 第 37 行“若 $\alpha\in[\delta,h)$ 不是 $j$ 的固定点，则 $Q_i(\alpha)$ 不会因 $i$ 足够大而稳定为 $\alpha$”是**错的**，反例正是 $\beta=\delta+\kappa$。
6. **“$\operatorname{Fix}(Q_i)\cap h$ 在 $E_l$ 中测度一”不是额外前提，而是引理 F + $E_l$ 可数完备的推论**；正确的形式是“有限批、同一个 $N$”的尾交版本（§5.4）。

**总判断：** 方向一按字面（换更高固定点、新共同限制引理）**不可走**；但原因是它要修的“缺口”并不存在。按项目自己的 $Q_i$ 读法，真正需要补的只有引理 F，且补上后原 $h$、原共同限制、原有限测试非空全部恢复为已证。若项目采用的是“复合读法” $Q_i=j^{i+1}\restriction V_\Gamma$，则不仅方向一，整套 $\operatorname{crit}(Q_i)=\kappa_i$ 的用法都失效（见 §2.1 末与 §6）。本报告仍未证明 $\mathsf{ZF}(j)$ 不一致，也不声称完成正规理想分支。

---

## 1　A：复述并检查 AdaptiveCover §2 的“最小无界高度”论证

对应 [AdaptiveCover.md](../01_主线/AdaptiveCover.md) 第 28–38 行。

### 1.1　定义与 $h$ 的存在性

**合格图**（原文第 28 行）：极限基数高度 $V_\tau$ 的初等自嵌入 $q:V_\tau\to V_\tau$，满足 $q(\delta)=\delta$ 且 $\operatorname{crit}(q)<\delta$。

**$h$ 的定义（原文第 30 行）：** 使集合 $\{q(h):q\text{ 合格图}\}$ 无界的最小序数。

**检查（已证）：**

- 存在性论证（原文第 30 行）成立：若不存在这样的序数，则每个 $a$ 的合格像集有界。从 $\delta+1$ 起递归构造长 $\delta+1$ 的严格递增序列 $H$：$H_0$ 取某个起始序数，后继 $H_{\alpha+1}$ 取严格大于“$H_\alpha$ 的全部合格像”的最少可行值，极限步取上确界。因为“$q$ 合格”“$\forall q\ (q\text{ 合格}\to q(a)<\beta)$”都是纯集合语言中带参数 $\delta$ 的一阶公式（$V_\tau$ 的满足关系对集合结构可定义），$H$ 由 $\delta$ 一阶定义且唯一，故 $j(H)=H$。
- 取 $\tau$ 为高于 $H_\delta+\omega$ 的 $j$-不动极限基数（存在性：取任意极限基数 $\lambda>H_\delta+\omega$，$\tau=\sup_{m<\omega}j^m(\lambda)$，由元素性每个 $j^m(\lambda)$ 是基数，上确界是 $j$-不动极限基数），则 $j\restriction V_\tau$ 是合格图。由元素性 $j(H_\kappa)=H_{j(\kappa)}$；因为 $j(\kappa)>\kappa$，$H$ 严格递增给出 $H_{j(\kappa)}\ge H_{\kappa+1}$。但按 $H$ 的后继构造，$H_{\kappa+1}$ 严格大于 $H_\kappa$ 的全部合格像，特别严格大于 $j(H_\kappa)$，矛盾。故这种 $h$ 存在。$\square$
- **小注（$h$ 的 $\delta$-可定义性）：** 上述定义只用 $\delta$ 与纯集合语言（“极限基数”“初等”“无界”均可一阶表达，初等性通过集合结构的 Sat 关系）。因此 $h$ 由 $\delta$ 一阶定义且唯一，若 $j(\delta)=\delta$（已证：$\delta=\sup_n\kappa_n$，$j(\delta)=\sup_n\kappa_{n+1}=\delta$）则 $j(h)=h$。这一条就是 lead 笔记 §2 的 H0，本报告在 §3 中以“条件 H0”引用；**下面 §1.2–§1.6 的全部结论都不依赖 H0**。

### 1.2　$h>\delta$，$h$ 是极限序数

- 若 $a\le\delta$，对任何合格图 $q$ 有 $q(a)\le q(\delta)=\delta$（$q$ 在序数上严格递增），故 $\{q(a):q\}$ 有界。所以最小无界高度 $h>\delta$。原文“显然 $h>\delta$”成立，补上这一句理由（已证）。
- $h$ 不是后继：若 $h=\alpha+1$，则 $\alpha<h$ 使 $\{q(\alpha)\}$ 有界；取界 $\beta$ 后 $q(h)=q(\alpha+1)=q(\alpha)+1\le\beta$，有界，矛盾（原文第 32 行“排除 $h$ 为后继”，已证）。故 $h$ 是极限序数，且 $h>\delta$。

### 1.3　限制族是集合，选出一个固定限制 $s$

**原文第 32 行**：“对每个 $a<h$ 的全部可能像取共同界，再对 $a<h$ 取一次共同界。故限制 $q\restriction V_h$ 全落在某一个集合中。用替代选出一种固定限制 $s$，其延长图的 $q(h)$ 仍无界。”

**检查（已证）：**

1. 对每个 $a<h$，由 $h$ 最小性，$\{q(a):q\text{ 合格}\}$ 有界。令
   $$B_a=\min\{\beta\in\mathrm{Ord}:\forall q\text{ 合格},\ q(a)<\beta\},$$
   这是由公式唯一确定的序数。由替代（作用在集合 $h$ 上）得 $\{B_a:a<h\}$ 是集合，令 $B=\sup_{a<h}B_a$。于是对每张合格图 $q$、每个 $a<h$，有 $q(a)<B$，故
   $$q\restriction V_h\subseteq h\times B,$$
   从而 $S:=\{q\restriction V_h:q\text{ 合格}\}\subseteq\mathcal P(h\times B)$ 是一个**集合**。原文“全落在某一个集合中”正确；这一步只用了 $h$ 的最小性，不用 $Q_i$、不用 $j(h)=h$。
2. 选择 $s$ 的替代论证可写成无选择版本：若对每个 $s\in S$ 都存在界 $\beta_s$ 使所有延长 $q$ 的 $q(h)<\beta_s$，则取最小这样的 $\beta_s$，由替代（定义域是集合 $S$）得 $\{\beta_s:s\in S\}$ 是集合，取上确界 $B'$，便使所有合格 $q$ 有 $q(h)<B'$，与 $h$ 处像无界矛盾。因此存在 $s\in S$，其延长 $q$ 的 $q(h)$ 无界。这里 $S$ 是集合是关键；不需要从类中做选择。原文“用替代选出”成立（理解为上述反证）。
3. 令 $s$ 为这样的限制。原文断言“$s(a)<h$ 对每个 $a<h$”。证明（已证）：若某个 $a<h$ 有 $s(a)\ge h$，取延长 $q$ 使 $q(h)$ 任意大（$q$ 合格）；因 $q$ 在序数上严格递增且 $a<h$，有
   $$q^2(a)=q(q(a))\ge q(h).$$
   而 $q\circ q$ 仍是合格图：$V_\tau\to V_\tau$ 初等，$(q\circ q)(\delta)=\delta$，$\operatorname{crit}(q\circ q)=\operatorname{crit}(q)<\delta$。令 $q(h)$ 无界便得 $\{q'(a):q'\text{ 合格}\}$ 无界（$q'=q\circ q$），与 $a<h$ 及 $h$ 最小性矛盾。故 $s(a)<h$ 对所有 $a<h$。于是对 $x\in V_h$（$\operatorname{rank}(x)=\alpha<h$），$q(x)\in q(V_\alpha)=V_{q(\alpha)}\subseteq V_h$（$q(\alpha)=s(\alpha)<h$），所以 $s$ 作为 $q\restriction V_h$ 的值域确实落在 $V_h$ 内：
   $$s:V_h\longrightarrow V_h.$$
   这里 $s$ 只是 $V_h\to V_h$ 的函数（是某合格图 $q$ 在 $V_h$ 上的限制），**不声称 $s$ 是 $V_h$ 的初等自嵌入**（$q(h)>h$ 时 $s$ 不是初等结构自嵌入；原文也没这样用）。

### 1.4　$h$ 封闭；$h$ 对序数加法封闭

**原文第 32 行**：“若有某个 $V_\xi$ 的子集满射到 $h$，$\xi<h$，沿这些延长图搬运，就从固定的 $V_{s(\xi)}$ 的子集满射到任意大序数，违反 Hartogs 界。故 $h$ 封闭。”

**检查（已证）：** 设 $X\subseteq V_\xi$（$\xi<h$）且 $f:X\twoheadrightarrow h$ 满射。由 $s(\xi)<h$，任取延长 $q$（合格），$q(X)\subseteq V_{q(\xi)}=V_{s(\xi)}$，且 $q(f)$ 是 $q(X)$ 到 $q(h)$ 的满射。固定 $V_{s(\xi)}$ 后令 $q(h)$ 无界，得到固定集合 $V_{s(\xi)}$ 的子集满射到任意大序数。这与 Hartogs 界（对任意固定集合 $Y$，不存在 $Y$ 的子集满射到所有序数）矛盾。故这样的满射不存在，$h$ **封闭**。原文成立。

**推论 1.1（已证；后文要用）：封闭 $h$ 对序数加法封闭。** 即 $\alpha,\beta<h\Rightarrow\alpha+\beta<h$。

*证明。* 反设 $\alpha+\beta\ge h$。因 $h$ 是极限序数，取 $\xi<h$ 使 $\alpha,\beta\in V_\xi$ 且 $V_\xi$ 含所有有序对 $(0,\gamma),(1,\gamma)$（$\gamma<\alpha$ 或 $\gamma<\beta$）；例如取 $\xi=(\max(\alpha,\beta)+3)<h$。令
$$X=\{(0,\gamma):\gamma<\alpha\}\cup\{(1,\gamma):\gamma<\beta\}\subseteq V_\xi,$$
$$g(0,\gamma)=\gamma,\qquad g(1,\gamma)=\alpha+\gamma.$$
按序数和的定义，$g:X\twoheadrightarrow\alpha+\beta$ 满射。因 $\alpha+\beta\ge h$，集合 $X'=\{x\in X:g(x)<h\}\subseteq V_\xi$ 满足 $g\restriction X':X'\twoheadrightarrow h$，与 $h$ 封闭矛盾。故 $\alpha+\beta<h$。$\square$

由此：$\delta<h$，$\kappa<\delta<h$，故
$$\delta+\kappa< h,\qquad\text{且}\qquad \delta+\kappa<\delta+\delta<h. \tag{1.1}$$
（第一条只需 $\delta,\kappa<h$ 与加法封闭；第二条用 $\kappa<\delta$。）这给出 §5 的反例点 $\beta=\delta+\kappa\in[\delta,h)$。

### 1.5　两张图 $d,e$ 的存在

**原文第 34–38 行**：对每个充分大的高度，存在两张源域足够高的合格图 $d,e$，满足
$$d\restriction V_h=e\restriction V_h=s,\qquad h<k=d(h)<L=e(h). \tag{1.2}$$

**检查（已证）：** 取 §1.3 的 $s$，其延长 $q(h)$ 无界。先取一延长 $d$ 使 $d(h)>h$，置 $k=d(h)$；再取一延长 $e$ 使 $e(h)>k$，置 $L=e(h)$。两者都合格、都限制为 $s$。源域高度可先任意取高（合格图类的定义不限制 $\tau$）。$k,L$ 封闭、所需秩余量等结论沿用原文；本报告不改动。这里只用 §1.3 的“无界多个高度出现同一限制 $s$”。

### 1.6　小结

AdaptiveCover §2 的最小无界高度论证**无缺口**：它只用 $\delta$、纯集合语言、$h$ 的最小性、替代与 Hartogs，不用 $Q_i$，也不用 $j(h)=h$。原文两处可补细节而非错误：
- “显然 $h>\delta$”应用 $q(a)\le q(\delta)=\delta$ 补一句；
- “用替代选出 $s$”应理解为 §1.3 第 2 项的反证（$S$ 是集合后用替代）。

---

## 2　$Q_i$ 的精确读法与引理 F

### 2.1　$Q_i$ 的读法

项目原文（[TestChain.md](../01_主线/TestChain.md) L91、[AdaptiveCover.md](../01_主线/AdaptiveCover.md) L59、[FixedRanks.md](../01_主线/FixedRanks.md) L30、[LimitOrder.md](../01_主线/LimitOrder.md) L61 等）写
$$Q_i=j^i(j\restriction V_\Gamma)$$
并断言 $\operatorname{crit}(Q_i)=\kappa_i$、$Q_i$ 逐点固定 $\alpha<\kappa_i$、临界点趋于 $\delta$。把这些断言当作定义，**唯一自洽的读法是**：把 $f:=j\restriction V_\Gamma$ 看作集合（图），把类初等嵌入 $j$ 的 $i$ 次迭代 $j^i$ 作用于这个集合，得到函数
$$Q_i:=j^i(f)=j^i(j\restriction V_\Gamma).$$
由元素性，若 $f:V_\Gamma\to V_\Gamma$ 是初等嵌入，则 $j^i(f)$ 是定义域为 $j^i(V_\Gamma)=V_{j^i(\Gamma)}=V_\Gamma$ 的初等自嵌入 $V_\Gamma\to V_\Gamma$。因此：

- **$Q_i:V_\Gamma\to V_\Gamma$ 是全定义的初等自嵌入**（不是部分函数，也不是复合）。
- $\operatorname{crit}(Q_i)=j^i(\operatorname{crit}(f))=j^i(\kappa)=\kappa_i$（把“$\kappa$ 是 $f$ 移动的最小序数”这句话沿 $j^i$ 搬运）。
- 因此 $Q_i$ 逐点固定所有 $\alpha<\kappa_i$，且 $Q_i(\kappa_i)=\kappa_{i+1}$。
- $Q_i(\delta)=\delta$：由 $\delta=j^i(\delta)$（$j(\delta)=\delta$）及 $f(\delta)=j(\delta)=\delta$，
  $$Q_i(\delta)=Q_i(j^i(\delta))=j^i(f(\delta))=j^i(\delta)=\delta.$$
- 对 $x\in V_\Gamma$（更准确地，对 $x$ 使 $j^i(x)$ 有意义），有
  $$Q_i(j^i(x))=j^i(f(x))=j^{i+1}(x). \tag{2.1}$$
  即 **$Q_i$ 在 $j^i$ 的像上等于 $j^{i+1}$ 的搬运**，但在非像点（例如 $\kappa$，$i\ge1$ 时 $\kappa\notin j^i``\mathrm{Ord}$，因为 $\kappa<\kappa_1\le j^i(\kappa)$ 且 $j^i$ 固定 $\kappa$ 以下）上一般不等于 $j^{i+1}$。
- 特别地，若 $h$ 是 $j$ 的不动点，则 $h=j^i(h)$ 在像中，$Q_i(h)=j^i(j(h))=j^i(h)=h$ 对所有 $i$（包括 $i=0$ 的 $Q_0=j$）成立。

**与原文错误公式的对照（重要）：** [FixedHeightAudit.md](../04_审计/FixedHeightAudit.md) 第 19–21 行写“$Q_i$ 在 $V_\Gamma$ 内就是 $j^{i+1}$ 的限制。因此对任意 $\alpha<\Gamma$，$Q_i(\alpha)=j^{i+1}(\alpha)$”；[ReinhardtBridge.md](../04_审计/ReinhardtBridge.md) 第 36–40 行、[TestChain.md](../01_主线/TestChain.md) 第 111–115 行有同样公式。**这是错的（在项目自洽读法下）**：取 $\alpha=\kappa$、$i=1$，$Q_1(\kappa)=\kappa$（因 $\kappa<\kappa_1=\operatorname{crit}(Q_1)$），而 $j^2(\kappa)=\kappa_2\ne\kappa$。若强行按“$Q_i=j^{i+1}\restriction V_\Gamma$”读，则 $\operatorname{crit}(Q_i)=\kappa$ 对所有 $i$ 不变，$\kappa$ 永不被固定，与原文多处“临界点为 $\kappa_i$”“$\alpha<\delta$ 最终固定”自相矛盾。因此必须采用 $Q_i=j^i(j\restriction V_\Gamma)$ 的“作用于集合”读法。

### 2.2　引理 F（最终固定引理，已证）

> **引理 F。** 设 $\Gamma>\delta$ 是 $j$ 的不动点（$j(\Gamma)=\Gamma$）且是 epsilon 数（$\omega^\Gamma=\Gamma$）。令 $Q_i=j^i(j\restriction V_\Gamma)$（$i<\omega$）。则
> $$\forall\alpha<\Gamma\quad\exists N<\omega\quad\forall i\ge N\quad Q_i(\alpha)=\alpha. \tag{F}$$
> 更强地，若记 $E=\{\alpha<\Gamma:\exists N\forall i\ge N\,Q_i(\alpha)=\alpha\}$，则 $E=\Gamma$（即所有 $\alpha<\Gamma$）。

**证明。**

**第一步：存在这样的 $\Gamma$。** 先由 $\delta,h$ 取任意 epsilon 数 $\varepsilon>h+\omega$：令 $\varepsilon_0>h+\omega$，$\varepsilon_{n+1}=\omega^{\varepsilon_n}$，$\varepsilon=\sup_n\varepsilon_n$（ZF 中无需选择，$\omega$ 迭代）。然后令
$$\Gamma=\sup_{m<\omega} j^m(\varepsilon).$$
则 $j(\Gamma)=\sup_m j^{m+1}(\varepsilon)=\Gamma$，且因 $j$ 初等、$\varepsilon$ 是 epsilon 数（$\omega^\varepsilon=\varepsilon$ 是一阶性质），每个 $j^m(\varepsilon)$ 都是 epsilon 数；epsilon 数的递增上确界仍是 epsilon 数（$\omega^{\Gamma}=\sup_{m}\omega^{j^m(\varepsilon)}=\sup_m j^m(\varepsilon)=\Gamma$）。又 $\Gamma\ge\varepsilon>h+\omega>\delta$，故 $V_\Gamma$ 对序数加法、乘法、幂封闭（epsilon 数性质），且 $\Gamma$ 是极限序数。

**第二步：$Q_i$ 的性质。** 由 §2.1，每个 $Q_i:V_\Gamma\to V_\Gamma$ 初等，$\operatorname{crit}(Q_i)=\kappa_i$，$Q_i(\delta)=\delta$，且 $\sup_i\kappa_i=\delta$。$Q_i$ 在 $V_\Gamma$ 内保持序数运算：对 $\alpha,\beta,\gamma<\Gamma$，
$$Q_i(\alpha+\beta)=Q_i(\alpha)+Q_i(\beta),\quad
Q_i(\alpha\cdot\beta)=Q_i(\alpha)\cdot Q_i(\beta),\quad
Q_i(\alpha^\beta)=Q_i(\alpha)^{Q_i(\beta)}, \tag{2.2}$$
因为序数运算在 $V_\Gamma$ 内可由公式定义（$\Gamma$ 对幂封闭保证这些值仍在 $V_\Gamma$ 中，公式相对 $V_\Gamma$ 成立）。

**第三步：对 $\alpha$ 作超限归纳，证明 $\alpha\in E$。**

- **基始 $\alpha<\delta$**：由 $\delta=\sup_i\kappa_i$，取 $N$ 使 $\alpha<\kappa_N$。因 $\kappa_i$ 递增，对每 $i\ge N$ 有 $\alpha<\kappa_i=\operatorname{crit}(Q_i)$，故 $Q_i(\alpha)=\alpha$。于是 $\alpha\in E$。
- **归纳步 $\alpha\ge\delta$**：假设所有 $\beta<\alpha$ 属于 $E$。把 $\alpha$ 写成以 $\delta$ 为底的 Cantor 标准形（对任意序数 $\delta\ge2$，每个序数都有唯一的有限和表示；ZF 中可证，无需选择）
  $$\alpha=\delta^{\beta_1}\cdot c_1+\cdots+\delta^{\beta_k}\cdot c_k, \tag{2.3}$$
  其中 $k<\omega$，$\beta_1>\cdots>\beta_k$，每个 $0<c_l<\delta$，且每个 $\beta_l<\alpha$（因 $\delta^{\beta_l}\le\alpha$ 而 $\delta^{\beta_l}>\beta_l$；$\delta\ge2$）。由归纳假设每个 $\beta_l\in E$ 且每个 $c_l\in E$（$c_l<\delta$ 已由基始）。取 $N$ 同时大于这些有限多个元素的阈值。对 $i\ge N$：
  - $Q_i(\delta)=\delta$；
  - $Q_i(\beta_l)=\beta_l$，$Q_i(c_l)=c_l$；
  - 由 (2.2)，$Q_i(\delta^{\beta_l})=Q_i(\delta)^{Q_i(\beta_l)}=\delta^{\beta_l}$，$Q_i(c_l)=c_l$，从而 $Q_i(\delta^{\beta_l}\cdot c_l)=\delta^{\beta_l}\cdot c_l$；
  - 序数和被保持，故 $Q_i(\alpha)=\alpha$。

  于是 $\alpha\in E$。

由超限归纳（对 $\alpha<\Gamma$）得 $E=\Gamma$。引理 F 证毕。$\square$

**注（量词）：** 引理 F 是逐点“最终”：对每个 $\alpha<\Gamma$ 有各自的阈值 $N=N(\alpha)$。**不存在**一个单一的 $i$ 固定所有 $\alpha<\Gamma$：事实上对每个 $i$，$\kappa_i<\delta<h<\Gamma$ 且 $Q_i(\kappa_i)=\kappa_{i+1}\ne\kappa_i$。同样，原文“充分晚的 $Q_i$ 固定 $h$ 以及所有 $h$ 以下序数”若读作 $\exists i\forall\alpha<h$ 则是假的（任何 $i$ 都移动 $\kappa_i<h$）；正确读法是“$h$ 对充分大 $i$ 固定”加“每个 $\alpha<h$ 各自最终固定”。

### 2.3　引理 F 的推论：尾交覆盖 $h$

对任意 $a<\Gamma$ 与 $h$，定义
$$T_N:=\bigcap_{i\ge N}\bigl(\operatorname{Fix}(Q_i)\cap h\bigr)
=\{\alpha<h:\forall i\ge N\ Q_i(\alpha)=\alpha\},\qquad N<\omega. \tag{2.4}$$
$T_N$ 随 $N$ 递增，且由引理 F（取 $\Gamma>h$）：
$$h=\bigcup_{N<\omega}T_N. \tag{2.5}$$
特别地，$Q_i(h)=h$ 对所有充分大 $i$ 成立（因 $h<h<\Gamma$ 属于 $E$；若 H0 成立则对一切 $i$ 成立）；对任意有限 $B\subset h$ 与任意 $\gamma<\delta$，可取 $i$ 使 $Q_i$ 固定 $B$ 各项、$h$ 和 $\delta$，且 $\kappa_i>\gamma$。

**推论 F1（有限批测度一，已证）：** 设 $E_0,\ldots,E_m$ 是 $h$ 上可数完备超滤子（项目中的 $E_l=\{A\subseteq h:b_l\in e(A)\}$ 均如此，见 §3.3），则存在 $N$ 使
$$\operatorname{Fix}(Q_N)\cap h\in E_l\qquad(l\le m). \tag{2.6}$$
证明：对每个 $l$，若所有 $T_N\notin E_l$，则 $h\setminus T_N\in E_l$（超滤子）；因 $T_N$ 递增，$h\setminus T_N$ 递减，且 $\bigcap_N(h\setminus T_N)=h\setminus\bigcup_NT_N=\varnothing$（用 (2.5)），与 $E_l$ 可数完备矛盾。故每个 $l$ 有 $N_l$ 使 $T_{N_l}\in E_l$。取 $N=\max_{l\le m}N_l$，则 $T_N\supseteq T_{N_l}$，故 $T_N\in E_l$；又 $T_N\subseteq\operatorname{Fix}(Q_N)\cap h$，超滤子向上封闭得 (2.6)。$\square$

---

## 3　B：若 H0 成立，$h$ 是 $j$ 固定点；还差什么

### 3.1　H0 的内容与后果（条件）

**H0（$h$ 的 $\delta$-一阶可定义性）：** §1.1 的极小定义只含参数 $\delta$ 与纯集合语言，$h$ 唯一，故 $j(h)=h$。lead 笔记 §2 已提出；audit-q 尚在核对一阶化的细节。本报告以下标为【条件 H0】。

若 H0 成立，则：

- $j(h)=h$，$h$ 是 $j$ 的不动点（$h>\delta$）。
- $Q_i(h)=Q_i(j^i(h))=j^i(j(h))=j^i(h)=h$ 对所有 $i$ 成立（不用等引理 F）。
- 但 **“$h$ 是 $j$ 不动点”对 $[δ,h)$ 没有帮助**：$[\delta,h)$ 里仍有被 $j$ 移动的点（§5 的 $\delta+\kappa$），而且 $Q_i$ 对 $[δ,h)$ 的逐点最终固定是引理 F 给出的，与 $j$-不动性无关。

### 3.2　“还差什么”

按正确读法 + 引理 F，**$Q_i$ 固定 $h$ 与 $h$ 以下全部序数（逐点最终）都不再是缺口**；不需要 $[\delta,h)\subseteq\operatorname{Fix}(j)$。具体见 §3.4 与 §5。若只问“$h$ 本身是 $j$ 固定点”，则 H0 成立时可补上；但：

- **TestChain §5 的候选非空**只需要“$Q_N(h)=h$ 对充分大 $N$”与“每个 $\alpha<h$ 各自最终被固定”，二者都由引理 F 给出，**不需要 H0**；
- **AdaptiveCover §3 可移动性引理的候选集非空**同理，不需要 H0；
- **CofinalityMerge §1** 用 $j(h)=h$ 推出共尾度 $\nu=\operatorname{cf}^V h$ 被 $j$ 固定（原文第 9–14 行），那一步确实需要 H0（或另证 $j(h)=h$）；它与本报告修的主线见证问题相互独立。若 H0 成立，该步保留。

### 3.3　$E_l$ 的可数完备性（复核，已证）

项目 $E_l=\{A\subseteq h:b_l\in e(A)\}$，其中 $e$ 为合格图（固定 $\delta$、$\operatorname{crit}(e)<\delta$）。$E_l$ 是 $h$ 上超滤子；又可数完备：若 $\langle A_n:n<\omega\rangle$ 是 $E_l$ 中序列，取源高度足够大（超过 $h+\omega$）使序列属于 $e$ 的定义域，则 $e(\langle A_n\rangle)=\langle e(A_n)\rangle$ 且 $e(\omega)=\omega$（$\omega<\operatorname{crit}(e)$），故
$$\bigcap_n e(A_n)=e\!\left(\bigcap_n A_n\right)\ni b_l,$$
从而 $\bigcap_n A_n\in E_l$。这一步是推论 F1 的应用前提，也是原 TestChain §2 “每个可数完备超滤子含尾交”的根据。$\square$

### 3.4　有限测试非空的补证（把 TestChain §5 的断言补成完整推导）

[TestChain §5](../01_主线/TestChain.md) 第 91 行称“沿 $j$ 搬运整列得到尾列……故充分晚的 $Q_i$ 固定 $h$……每个 $h$ 以下的序数最终都被固定”。按引理 F，该断言为真；下面给出不依赖“整列搬运”细节的完整补证。

取 TestChain §5 的 $h,k,L'=e(h)$，以及 $E_n=\{A\subseteq h:b_n\in e(A)\}$（$n<\omega$），$b_{n+1}=\pi(b_n,\rho_k(d(E_n)))$。固定 $m<\omega$，考察测试
$$Z_m=\bigl\{t:V_h\to V_h\text{ 初等},\ \operatorname{crit}(t)<\delta,\ t(\delta)=\delta,\ 
F_t:=\{\xi<h:t(\xi)=\xi\}\in E_0\cap\cdots\cap E_{m-1}\bigr\}.$$
**要证 $Z_m\ne\varnothing$。**

1. $E_0,\ldots,E_{m-1}$ 可数完备（§3.3）。由推论 F1（注意此处 $E_l$ 的底集是 $h$，与 (2.6) 一致），存在 $N$ 使 $\operatorname{Fix}(Q_N)\cap h\in E_l$ 对所有 $l<m$。再增大 $N$ 使 $Q_N(h)=h$（引理 F 对 $\alpha=h$）且 $\kappa_N>\gamma$（可任意要求）——$T_N$ 随 $N$ 增大，故 (2.6) 仍成立。
2. $\Gamma>h+\omega$ 为 $j$-不动 epsilon 数（§2.2）。$Q_N:V_\Gamma\to V_\Gamma$ 初等，$Q_N(h)=h$。因此 $V_h$ 在 $Q_N$ 下不变（$Q_N(V_h)=V_{Q_N(h)}=V_h$），限制
   $$t:=Q_N\restriction V_h:V_h\longrightarrow V_h$$
   是初等自嵌入（对 $x\in V_h$，$V_h\models\varphi(x)\iff V_\Gamma\models\varphi^{V_h}(x)\iff V_\Gamma\models\varphi^{V_h}(Q_N(x))\iff V_h\models\varphi(t(x))$）。
3. $\operatorname{crit}(t)=\kappa_N<\delta$，且 $t(\delta)=\delta$（$Q_N(\delta)=\delta$）。
4. $F_t=\operatorname{Fix}(Q_N)\cap h\in E_l$ 对所有 $l<m$（第 1 步）。故 $t\in Z_m$。$\square$

**AdaptiveCover §3 的候选集 $Z$ 同理非空：** 给定有限 $B\subset h$、$\gamma<\delta$ 与待满足的 $E_0,\ldots,E_n$，取 $N$ 使 $Q_N$ 同时固定 $B$ 各项（有限多个元素的阈值取最大）、固定 $h,\delta$、$\kappa_N>\gamma$，且 $\operatorname{Fix}(Q_N)\cap h\in E_l$（$l\le n$）；则 $t=Q_N\restriction V_h$ 满足 §3 对 $Z$ 的全部要求（$F_t\in E_0\cap\cdots\cap E_n$、固定 $\delta,B$、$\gamma<\operatorname{crit}(t)<\delta$）。因此可移动性引理的证明（原文第 59–65 行）恢复为已证。$\square$

TestChain §6 的“充分晚的 $Q_i$ 固定所有参数”同样由引理 F 给出：有限个序数参数与一个 $V_\delta$ 参数的每个元素都落在某个 $V_{\kappa_i}$ 内，取有限最大值即可；$Q_i$ 逐点固定 $V_{\kappa_i}$。因此 §6 的固定短集论证也恢复（不再用 $Q_i(\alpha)=j^{i+1}(\alpha)$）。

---

## 4　C：换更高的 $j$ 固定点 $h'$ 时，共同限制能否重建？

FixedHeightAudit §6 说“换成较大的 $\beta$，最小性不再可用，见证图可能把某个 $\alpha<\beta$ 送到 $\beta$ 以上。于是所有限制不再属于一个固定的函数集合，替代不能直接选出一个在无界多个目标处重复的共同限制”。下面把它精确化为两条已证障碍。

设 $h$ 为 §1 的最小无界高度，$h'>h$ 为任意序数（特别地可以取 $h'$ 是 $j$ 固定点，或由 $\delta$ 一阶可定义的高度）。

### 4.1　像无界性向上继承（已证）

对任意 $a\ge h$，集合 $\{q(a):q\text{ 合格}\}$ 无界。因为 $q$ 在序数上递增，$q(a)\ge q(h)$，而 $\{q(h):q\text{ 合格}\}$ 无界。特别地，在坐标 $a=h$ 处，$\{q(h)\}$ 无界。$\square$

### 4.2　限制族不再是集合（已证）

令 $S_{h'}:=\{q\restriction V_{h'}:q\text{ 合格图}\}$。**若 $S_{h'}$ 是集合**，则由替代（函数 $s\mapsto s(h)$ 定义域是集合 $S_{h'}$）$\{s(h):s\in S_{h'}\}=\{q(h):q\text{ 合格}\}$ 是序数集合；但任何序数集合都有上界（取并），与 4.1 的无界性矛盾。因此
$$h'>h\quad\Longrightarrow\quad S_{h'}\text{ 是固有类（不是集合）。} \tag{4.1}$$
原 §1.3 的第 2 步（$S$ 是集合后用替代选出延长无界的 $s$）对 $h'$ **整体失效**：反证中的“若每个 $s$ 的延长有界，则用替代对 $S$ 取上界”无法进行，因为 $S_{h'}$ 不是集合。这正是 FixedHeightAudit §6 的障碍的严格形式。$\square$

### 4.3　限制不再映入 $V_{h'}$（已证）

因 $\{q(h):q\}$ 无界，存在合格 $q$ 使 $q(h)>h'$。$h<h'$，故 $h\in V_{h'}$，但 $q(h)\notin V_{h'}$。所以至少有一张见证图的限制 $q\restriction V_{h'}$ 不是 $V_{h'}\to V_{h'}$ 的函数（只是 $V_{h'}\to V$ 的函数）。原文 §1.3 的 $s:V_h\to V_h$ 结论（靠 $s(a)<h$ 对 $a<h$）在 $h'$ 不成立：最小性只保证 $a<h$ 的像 $<h$，对 $a\in[h,h')$ 的像无界。因此即使某张 $q$ 的 $q\restriction V_{h'}$ 落在某个 $V_{h'}$ 内，也无法用“$s$ 固定 $V_{h'}$”来取 $V_{h'}$ 的自图。

### 4.4　对“$\delta$ 可定义界”同样无效；对 $h'=h$ 才有效

- 若 $h'$ 由 $\delta$ 纯一阶定义（$h'>h$），则 $j(h')=h'$（$j(\delta)=\delta$）。但障碍 4.2、4.3 只用 $h'>h$ 与 $h$ 的最小性，与 $h'$ 是否 $j$ 固定无关。$j$ 固定性不能把 $S_{h'}$ 变回集合。
- 若 $h'=h$，§1 的 $S$ 是集合、$s:V_h\to V_h$、延长无界，全部成立；但 $h$ 已经是最小高度，不需改动。

### 4.5　障碍模板与“未证”

**障碍模板（已证）：** 只要见证图在 $h$ 处像无界，那么在所有更大的坐标 $a\ge h$ 处像也无界（4.1）；于是对任何 $h'>h$：
（i）全部限制组成的类 $S_{h'}$ 不是集合，替代无法在类上取上界/选代表；
（ii）存在限制把 $h$ 送到 $h'$ 以上，限制不是自图；
（iii）最小性提供的“对 $a<h'$ 全部像取共同界”只在 $a<h$ 范围有效，在 $[h,h')$ 失效。

**未证 / 不声称：** 本报告**没有**证明“不存在任何两张合格图 $d',e'$ 在 $V_{h'}$ 上相等且 $h'<d'(h')<e'(h')$”（这样的 $d',e'$ 也许能通过完全不同的构造得到）。我们证明的是：现行 §2 的共同限制机制（限制族是集合 + 替代重复 + 限制映入自身）对 $h'>h$ 全部失效；当前项目引理没有别的手段产生 $d',e'$。因此按字面“取更高 $j$ 固定点并重证共同限制”的路线**无入口引理可用**，不能作为修复方案；若有人能另造 $d',e'$，那将是独立的新论证，不在本文已证范围。

---

## 5　D：$[\delta,h)\subseteq\operatorname{Fix}(j)$ 必要吗？能否弱化为“测度一”？

### 5.1　$[\delta,h)\subseteq\operatorname{Fix}(j)$ 为假（已证）

由 §1.4 推论 1.1，$h$ 封闭且对序数加法封闭，故 $\delta,\kappa<h$ 给出
$$\beta:=\delta+\kappa\in[\delta,h).$$
但
$$j(\beta)=j(\delta+\kappa)=j(\delta)+j(\kappa)=\delta+\kappa_1>\delta+\kappa=\beta.$$
所以 $\beta\notin\operatorname{Fix}(j)$，且 $\beta\in[\delta,h)$。因此
$$[\delta,h)\not\subseteq\operatorname{Fix}(j). \tag{5.1}$$
这是 $\mathsf{ZF}(j)$ + §2 定义下的**已证否定**，不是“尚未证明”。若某论证把 $[\delta,h)\subseteq\operatorname{Fix}(j)$ 当前提，它在项目理论中不可满足（除非证明出矛盾），不能作为修复条件。

**但 $\beta$ 对 $Q_i$ 却安全：** 对 $i\ge1$，$\kappa<\kappa_i=\operatorname{crit}(Q_i)$，故 $Q_i(\kappa)=\kappa$；又 $Q_i(\delta)=\delta$，$Q_i$ 在 $V_\Gamma$ 内保持序数加法，所以
$$Q_i(\beta)=Q_i(\delta+\kappa)=Q_i(\delta)+Q_i(\kappa)=\delta+\kappa=\beta. \tag{5.2}$$
于是 FixedHeightAudit §3 第 37 行“若 $\alpha\in[\delta,h)$ 不是 $j$ 的固定点，则 $Q_i(\alpha)$ 不会因 $i$ 足够大而稳定为 $\alpha$”**错误**；反例 $\beta=\delta+\kappa$：$j(\beta)>\beta$，但 $Q_i(\beta)=\beta$ 对所有 $i\ge1$ 成立。错误根源是原文把 $Q_i(\alpha)$ 当成了 $j^{i+1}(\alpha)$；按正确读法 $Q_i$ 在非像点由元素性决定，不能这样算。

### 5.2　真正需要的是 $Q_i$ 的最终固定覆盖，不是 $Fix(j)$

由引理 F，对任意 $h<\Gamma$，
$$h=\bigcup_N T_N,\qquad T_N=\bigcap_{i\ge N}(\operatorname{Fix}(Q_i)\cap h).$$
故 $[\delta,h)\subseteq\operatorname{Fix}(j)$ 不仅为假，而且**不必要**：它既不是 $Q_i$ 最终固定的理由，也不是见证非空的理由。正确的对象是尾交族 $\{T_N\}$，它与 $\operatorname{Fix}(j)$ 无关（$\beta=\delta+\kappa$ 就是 $T_1$ 中的点，却不在 $\operatorname{Fix}(j)$ 中）。

### 5.3　弱化为“$\operatorname{Fix}(Q_i)\cap h$ 在 $E_l$ 中测度一”的评估

“测度一”意为 $\operatorname{Fix}(Q_i)\cap h\in E_l$。逐条看：

1. **它可由引理 F 推出**：推论 F1 给出对任意有限批 $E_0,\ldots,E_m$，存在同一个 $N$ 使 $\operatorname{Fix}(Q_N)\cap h\in E_l$（$l\le m$）。这是 TestChain §5（有限阶段）和 AdaptiveCover §3（有限批 $E_0,\ldots,E_n$）实际需要的强化形式。
2. **若只假设“对每个 $l$ 存在 $i_l$ 使 $\operatorname{Fix}(Q_{i_l})\cap h\in E_l$”，并不足以推出 $Z_m\ne\varnothing$**：不同 $l$ 需要的是同一个 $t$（同一个 $N$）满足所有 $F_t\in E_l$；而 $\operatorname{Fix}(Q_i)$ 对 $i$ 不单调（$Q_i$ 的临界点、像都变），不能把有限个 $i_l$ 直接合并。必须用尾交 $T_N$（$T_N$ 随 $N$ 递增，且每个 $T_N\subseteq\operatorname{Fix}(Q_N)$），才能有限批共用一个 $N$。因此“逐 $l$ 测度一”作为公理偏弱，不能替代尾交论证。
3. **“$\operatorname{Fix}(Q_i)\cap h$ 的补在某个 $E_l$ 集中”无法仅由可数完备性排除**：若某 $E_l$ 集中在被 $Q_i$ 永久移动的点（例如若 $E_l$ 主于 $\kappa_i$ 或某移动点），则 $\operatorname{Fix}(Q_i)\notin E_l$。我们的推导不是只靠“可数完备 + 集合论测度论”，而是用引理 F 的 $h=\bigcup_NT_N$，再由可数完备性反证。若没有引理 F，单知每个 $\alpha<h$ 不属于 $T_N$ 就可能是 $\bigcup_NT_N\ne h$；此时可数完备性无力（递减补集交可以不空）。这正是 Cannot 把条件弱化为“某个测度一”作为**前提**的原因：它并不是自动的；它是引理 F 的**结论**。
4. **结论：** 若问“是否需要 $[\delta,h)\subseteq\operatorname{Fix}(j)$”：否，且为假。若问“能否只要求 $\operatorname{Fix}(Q_i)\cap h$ 在 $E_l$ 中测度一”：可以，但必须理解为有限批同一 $i$ 的 (2.6)，并且它由引理 F + $E_l$ 可数完备推出，不是额外假设；逐 $l$ 各自不同 $i$ 的弱形式不足。

---

## 6　E：最终判断、入口引理与未证清单

### 6.1　字面方向一：不可走

“证明第三轮选出的 $h$ 可以取为 $j$ 的固定点，并换到更高固定点后重新证明共同限制”**不可走**，原因：

1. 若 H0 成立，$h$ 本身已经是 $j$ 固定点，不存在“取成固定点”的改造；原高度 $h$ 的共同限制（§1）已经可用。
2. 若改取严格更高的固定点 $h'>h$，§4 已证：全部限制类 $S_{h'}$ 不是集合（4.2），且存在限制不映入 $V_{h'}$（4.3）。原 §2 证明的两个支柱（限制族为集合、限制为 $V_h$ 自图）同时倒塌；没有替代引理。
3. $[\delta,h)\subseteq\operatorname{Fix}(j)$ 为假（§5.1），不能作为补救条件；把它作为前提会与项目已证事实矛盾。
4. 我们无法证明“更高 $h'$ 下绝不存在共同限制 $d',e'$”，但现有一切引理都不提供入口；因此方向一按原文目标无可行路径。

### 6.2　真正把原目标补完的路线（已证，按正确 $Q_i$ 读法）

不需要新共同限制引理；需要的是 **引理 F**。入口引理与推导链：

| 步骤 | 内容 | 状态 |
|---|---|---|
| I0 | 确认 $Q_i=j^i(j\restriction V_\Gamma)$ 是“$j^i$ 作用于集合 $j\restriction V_\Gamma$”的读法（$Q_i:V_\Gamma\to V_\Gamma$ 初等，$\operatorname{crit}(Q_i)=\kappa_i$，$Q_i(\delta)=\delta$，$Q_i(j^i(x))=j^{i+1}(x)$） | 已证（定义 + 元素性）；与原文多处“$\operatorname{crit}=\kappa_i$”一致。若作者本意是复合 $j^{i+1}\restriction V_\Gamma$，则项目相关断言本身矛盾，需另议（§6.4） |
| I1 | 存在 $j$-不动 epsilon 数 $\Gamma>h$ | 已证（§2.2 第一步） |
| I2 | **引理 F**：$\forall\alpha<\Gamma$ 最终被 $Q_i$ 固定 | 本报告已证（超限归纳 + 以 $\delta$ 为底标准形） |
| I3 | 尾交覆盖：$h=\bigcup_NT_N$；有限批可数完备 $E_l$ 有同一 $N$ 使 $\operatorname{Fix}(Q_N)\cap h\in E_l$ | 已证（推论 F1） |
| I4 | 有限测试非空 $Z_m\ne\varnothing$：$t=Q_N\restriction V_h$（取 $N$ 大且 $Q_N(h)=h$） | 已证（§3.4） |
| I5 | AdaptiveCover §3 候选集非空（固定 $\delta,B$，$\gamma<\operatorname{crit}<\delta$）与可移动性引理 | 已证（§3.4 末） |
| I6 | AdaptiveCover §2 共同限制 $s$ 与 $d,e$ | 已证（§1，不用 $Q_i$，不用 H0） |
| I7 | TestChain §6 高处固定短集论证 | 已证（引理 F 推出 $Q_i$ 逐点固定全部有限参数与 $V_\delta$ 参数） |
| I8 | H0：$j(h)=h$ | 【条件；lead 观察，audit-q 待核】；对 I1–I7 **不需要**；CofinalityMerge §1 的 $j(\nu)=\nu$ 等需要它 |

### 6.3　剩余未证（与本修复正交）

- $\mathsf{ZF}(j)$ 不一致性本身：**仍未证明**。本报告只修复主线见证/可移动性一步；正规理想分支（可分割情形、无界情形、测度原子分支的分离集合等）仍是条件推导，不在本报告范围。
- H0 的完全严格化（$h$ 的一阶可定义性）：留给 audit-q；不影响引理 F 路线。
- 更高 $j$-固定点 $h'$ 处是否可能另有共同限制 $d',e'$：未证；本报告只证现行机制失效，不证存在性不可能。
- “$Q_i$ 的读法”需项目统一：本报告的修复依赖“作用于集合”读法；若最终文本坚持复合读法，则 §2.1 中的反例使 $\operatorname{crit}(Q_i)=\kappa_i$ 等大量原文陈述为假，必须先改文本，而不能用本报告结论。

### 6.4　对原文错误的精确位置（供统一修订；本报告不改其它文件）

以下均为按 §2.1 自洽读法判定的错误：

1. [04_审计/FixedHeightAudit.md](../04_审计/FixedHeightAudit.md) 第 19–21 行：“在 $V_\Gamma$ 内，$Q_i$ 的作用就是 $j^{i+1}$ 的限制。因此对任意 $\alpha<\Gamma$，$Q_i(\alpha)=j^{i+1}(\alpha)$。”——错。$Q_i$ 只在 $j^i$ 的像上满足 $Q_i(j^i(x))=j^{i+1}(x)$；反例 $Q_1(\kappa)=\kappa\ne\kappa_2$。第 23–25 行“对 $\alpha<\delta$ …不能延伸到 $\alpha\ge\delta$”作为**限制结论**错：引理 F 表明延伸到所有 $\alpha<\Gamma$（任意 $j$-不动 epsilon $\Gamma$）。
2. 同文件第 37 行：“若 $\alpha\in[\delta,h)$ 不是 $j$ 的固定点，则 $Q_i(\alpha)$ 不会因 $i$ 足够大而稳定为 $\alpha$。”——错；反例 $\beta=\delta+\kappa$（$j(\beta)>\beta$，但 $Q_i(\beta)=\beta$ 对所有 $i\ge1$）。
3. 同文件第 41 行及 §2 第 2 项：把“用每个 $E_n$ 包含一个 $Q_i$ 不动点尾交证明有限测试非空”列为依赖缺口——实际上该论证在引理 F 下成立（§3.4）；“缺口”不成立。
4. 同文件第 48–54 行：说除 $h\le\delta$（不可能）外“$[\delta,h)\subseteq\operatorname{Fix}(j)$ 必须单独证明”——错；该包含为假（§5.1），且不需要。
5. 同文件 §6 第 81–89 行：障碍方向正确，可保留；本报告 §4 给出精确版本（限制族不是集合、限制不映入自身）。但不要把 §6 当作“必须另找共同限制”的证明，因为原 $h$ 的共同限制本就成立，主线并不需换 $h'$。
6. [04_审计/ReinhardtBridge.md](../04_审计/ReinhardtBridge.md) 第 36–44 行：“$Q_i(\alpha)=j^{i+1}(\alpha)$”、“对 $\alpha>\delta$ 没有这个结论”、以及把 §2 写“充分晚的 $Q_i$ 固定 $h$”列为无证明——公式错误且缺口结论错误（引理 F）。
7. [01_主线/TestChain.md](../01_主线/TestChain.md) 第 111–115 行“固定性审计注记”中的“$Q_i(\alpha)=j^{i+1}(\alpha)$”错；第 115 行“以下关于有限测试见证非空的结论……只能作为条件推导”在引理 F 下可撤销（恢复为已证）。第 91 行的结论“每个 $h$ 以下的序数最终都被固定”为真，但需要一个像引理 F 的证明（原文“沿 $j$ 搬运整列……同第 2 节”的细节可补，本报告 §3.4 给出补法）。
8. [01_主线/AdaptiveCover.md](../01_主线/AdaptiveCover.md) 第 59 行“对 $h$ 以下各点最终固定”为真（引理 F）；第 108 行审计注记“因为本篇选取 $h>\delta$，还需证明 $h$ 是 $j$ 的固定点，或另行构造……”——不需要；引理 F 已覆盖。
9. [04_审计/FixedHeightAudit.md](../04_审计/FixedHeightAudit.md) 第 6–7 行、[README.md](../README.md) 第 10–13 行、[STATUS.md](../STATUS.md) 第 29–33 行、[HANDOFF.md](../HANDOFF.md) 第 19–29 行把“$Q_i$ 对 $h$ 无保证”当作核心缺口——该判断基于错误公式，应撤回/改写。
10. [02_覆盖与正规理想分支/CofinalityMerge.md](../02_覆盖与正规理想分支/CofinalityMerge.md) 第 9–14 行用 $j(h)=h$ 推 $j(\nu)=\nu$：该处用的是 H0 而非 $Q_i$ 固定性；若 H0 落实则无条件保留，不能由引理 F 替代。

### 6.5　一句话总结

> 方向一的“换更高固定点”路线**不可走**（$S_{h'}$ 非集合 + 限制不映入自身，§4）；但项目第 13 轮认为需要它的“$Q_i$ 固定 $h$ 及 $h$ 以下序数”的缺口，是错误把 $Q_i$ 当成 $j^{i+1}$ 造成的假缺口。补上引理 F 后，原 $h$、原共同限制、原有限测试非空与可移动性引理全部恢复为已证；$[\delta,h)\subseteq\operatorname{Fix}(j)$ 既假又不必要。仍需另做的，只有正规理想分支及 $\mathsf{ZF}(j)$ 不一致性的其余步骤，本报告不声称完成。

---

## 附：本报告用到的外部/上游事实清单

- [AdaptiveCover §2](../01_主线/AdaptiveCover.md)（最小无界高度、共同限制 $s$、$h$ 封闭、$d,e$ 存在）。
- [TestChain §2、§5、§6](../01_主线/TestChain.md)（尾交论证、有限测试、固定短集）。
- [No-Berkeley §2、§3](../../large-cardinal-research/berkeley/No-Berkeley.md) 的封闭序数与比较秩保护。
- [FixedHeightAudit](../04_审计/FixedHeightAudit.md)、[ReinhardtBridge](../04_审计/ReinhardtBridge.md)（作为被审计文本）。
- 标准 ZF 事实：任意序数有以任意 $\delta\ge2$ 为底的 Cantor 标准形（有限和，系数 $<\delta$，指数 $<\alpha$）；$V_\Gamma$ 在 $\Gamma$ epsilon 数时对序数 $+,\cdot,{}^\cdot$ 封闭。这些均不需选择公理。
- 未引用/未依赖任何需要 AC 的定理。
