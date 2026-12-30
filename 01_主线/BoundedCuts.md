# 有界性判据与无界真子结构

[首次缺失序号](RegularCuts.md) · [宽度与统一时限](WidthDeadline.md) · [全序读数](OrderedReadings.md)

沿用 $R(t)=r(q(t))$，$X_\xi=\{t<\sigma:R(t)>B_\xi\}$。不假设 $\sigma$ 是 HOD 后继基数。本篇将[宽度与统一时限](WidthDeadline.md)用到的有界性与更强的读数单调性分开。

## 1　一个与重编号无关的二分

以下断言等价。

1. 每个 $X_\xi$ 在 $\sigma$ 中有界。
2. 每个在 $\sigma$ 中无界的外部子集的读数共初。
3. 对每个 $x\in I$，$\{t<\sigma:R(t)\ge r(x)\}$ 在 $\sigma$ 中有界。

若某无界集的读数有下界 $r(x)$，取 $B_\xi<r(x)$，该集包含于 $X_\xi$，故 1 推出 2。2 推出 3 直接由定义，3 推出 1 用 $B_\xi=r(q(i_\xi))$。因 $X_\xi$ 递增，1 只须在共尾多行验证。

称这三条为条件 $(\mathrm B)$。它不依赖 $M$ 中单射 $q:\sigma\to P$ 的选择。两个编号间的对应为 OD 双射，由[全序读数 §2](OrderedReadings.md)，只要一边读数足够低就相等。若 2 对一个编号成立，则对任一给定无界集和任一给定下界，先在该集里同时越过重编号的固定读数界和给定下界，即可在另一编号下验证 2。

## 2　有界分支

条件 $(\mathrm B)$ 蕴涵 $\sigma$ 在 $M$ 中正则。否则 $M$ 中有一个大小小于 $\sigma$ 的共尾子集，与 2 及[全序读数式 (4)](OrderedReadings.md)冲突。反向已知在后继基数时成立，见[尾段单调性](WidthDeadline.md)。一般 HOD 正则极限基数的反向未证。

取 $s_\xi=\sup X_\xi<\sigma$。由[闭包式 (1)](RegularCuts.md)应用于后继函数，充分晚时 $X_\xi$ 无最大元。任取 $M$ 中闭无界集 $C\subseteq\sigma$，对寻找下一个 $C$ 元素的函数应用同一闭包，得到
$$
\forall\text{充分晚的 }\xi\qquad s_\xi\in\operatorname{acc}(C).
$$
这是关于上确界的结论，只有 $X_\xi=i_\xi$ 时才能直接将两者等同。列非降共尾，可抽取严格递增共尾子列。

更重要的是，条件 $(\mathrm B)$ 可以替代[宽度与统一时限 §3](WidthDeadline.md)中的后继基数假设。原证明只用到无界集的读数共初和 HOD 小集的读数不共初。因此
$$
\operatorname{cf}^M W(\vec z)=\sigma\ \land\ (\mathrm B)
\quad\Longrightarrow\quad
\forall G\in\mathrm{OD}\ \exists N_G\ \forall a\ \forall n\ge N_G\
\text{第 }n\text{ 步无未来命中}.
$$
$a$ 遍历同一对图的实际起点，$G$ 的输入与目标按该篇 §2。若 $\mu=\sigma$，则 $\sigma$ 在 $M$ 中正则，原文式 (5) 及其整批覆盖推论也成立，大小上界由“至多 $\rho$”改为“严格小于 $\sigma$”。证明中用到的一个有界初段的 HOD 大小仍严格小于 $\sigma$。没有从 $(\mathrm B)$ 推出读数尾段单调。

## 3　无界分支

若 $(\mathrm B)$ 失败，则从某行起所有 $X_\xi$ 都无界，且各自漏掉 $i_\xi$。它们形成一列固定的外部真子集，递增且并为 $\sigma$。对每个论域为 $\sigma$、可数语言带固定编号且解释一致 OD 的结构 $\mathfrak A$，都有
$$
\boxed{\quad
\exists\xi_\mathfrak A<\nu\ \forall\xi\ge\xi_\mathfrak A\qquad
\mathfrak A\restriction X_\xi\prec\mathfrak A,\qquad
\sup X_\xi=\sigma,\qquad i_\xi\notin X_\xi .
\quad}
$$
对所有函数符号和存在公式的最小见证合并使用[闭包式 (1)](RegularCuts.md)即可。$X_\xi$ 不要求属于 $M$，也未证明它的外部基数等于 $\sigma$。因此这里不能直接调用 HOD 内部只谈等势子集的结论。

特别地，若给定一张 OD 表 $F:\sigma^{<\omega}\times V_h\rightharpoonup\sigma$，使得从任意无界 $A\subseteq\sigma$ 经 $F$ 有限次运算都生成整个 $\sigma$，则 $(\mathrm B)$ 必成立。否则取一个无界且对 $F$ 封闭的晚行 $X_\xi$，运算永远无法生成 $i_\xi$。这是一个可单独验证的充分条件，不假设这样的表已经存在。

## 4　实际轨道对无界分支的进一步要求

若 $\operatorname{cf}^M W(\vec z)=\sigma$ 而所有起点统一的时限失败，沿[宽度投影证明](WidthDeadline.md)固定 $M$ 中的 $b,c$，记
$$
t_n=\min\{t<\sigma:b^{-1}(z_n)<c(t)\}.
$$
则 $\{t_n:n<\omega\}$ 是 $\sigma$ 中无界的可数集，且从某行起**全部** $t_n$ 同时属于 $X_\xi$。确实，统一时限失败由该篇 §2 推出 $r(h)-n$ 不共初。取共同下界 $r(x)$。固定投影表给出 $R(t_n)\ge\min(D,r(x))$，选 $B_\xi$ 严格低于此界即可。

在此假设下 $\sigma$ 是 $M$ 正则极限基数，外部共尾度为 $\omega$，且由首次缺失序号定位出的 $\theta_\xi<\sigma$ 为共尾多 HOD 正则基数。正则性来自 $\sigma=\operatorname{cf}^M W(\vec z)$，极限性来自后继分支已满足 $(\mathrm B)$，外部共尾度来自上面的 $t_n$。每个固定 HOD 闭无界集的后继操作最终保持这些无界 $X_\xi$，却未必保持初段 $i_\xi$。

**未决点。** 一般情形尚未把真实宽度的 HOD 共尾度识别成 $\sigma$，也未排除第三节的无界真子结构列。统一时限本身仍弱于目标所需的矛盾。
