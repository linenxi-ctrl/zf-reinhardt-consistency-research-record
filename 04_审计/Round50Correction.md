# 第50轮纠错　固定点集的闭性反例与影响范围

2026-12-29　[原始公理](ConsistencyCalibrationTheory.md) · [独立复核 §7](第48与49轮独立复核/03_公共闭点与精确二分.md) · [待判命题 P](第48与49轮独立复核/06_下一阶段建议.md)

**撤回** [固定点反证稿](../01_主线/Round50FixedClubContradiction.md)、[第一次审计](Round50Audit.md) 及 [摘要](../work/50_fixed_club_check.md) 中的闭性、否定 P 及排除端点的断言。第一次审计重复了原证明的错误。此处保留第48、49轮独立复核的二分，两栏均须继续检验。

## 一　最小反例

$T_{\rm set}^j$ 对纯公式的初等性给出
$$
j(\sup X)=\sup j(X),\qquad j\,''X\subseteq j(X)
$$
（$X$ 是一集序数）。取 $X=\kappa$，则 $j\,''X=\kappa$，$j(X)=\kappa_1$，二者上确界不同。对任何 $j(B)=B>\kappa$，$\kappa$ 已是 $\operatorname{Fix}_j(B)$ 的极限点而不固定。原稿引理3.1最后一式和引理4.2失效。上确界仅受 $j\,''\lambda\subseteq\lambda$ 控制时，没有给 $j(\lambda)$ 提供上界。

## 二　能成立的精确版本

设 $B=r_a$，$a<\kappa$。由固定的 $\delta,a$ 及正则列的纯定义，$j(B)=B$，$B$ 不可数正则且大于 $\kappa$。用含 $j$ 的分离构造固定点集和 $J_B=j\restriction B$。固定点集无界。对任意 $\gamma<B$，从 $\gamma+1$ 开始，递归取 $x_{n+1}=J_B(x_n)$，令 $\ell=\sup_n x_n<B$。上确界取像时使用的是整张函数 $x$，且 $j(\omega)=\omega$、每个自然数固定，故 $j(x)(n)=j(x_n)=x_{n+1}$，得到 $j(\ell)=\ell$。此处无须 DC。

设 $D=\{\xi<B:\xi\text{ 为非零极限且 }J_B\,''\xi\subseteq\xi\}$。$D$ 闭，且由上述无界性或反复越过初段上所有值的 $\omega$ 步递归可得无界。在 $D$ 上有精确判据
$$
j(\xi)=\xi\quad\Longleftrightarrow\quad j(\operatorname{cf}\xi)=\operatorname{cf}\xi .
$$
正向由共尾度的纯定义。反向令 $\tau=\operatorname{cf}\xi$，取一条严格递增共尾列 $u:\tau\to\xi$。若 $j(\tau)=\tau$，则 $j\,''\tau$ 在 $\tau$ 中共尾。故 $j(u)$ 在这些输入的值已经共尾于 $j(\xi)$，而所有这些值 $j(u(i))<\xi$。结合序数不减性即得等号。只对单个 $\xi$ 取见证。

## 三　任意尾段均无法修复闭性

任一闭无界 $A\subseteq B$ 与 $S_\kappa^B$ 相交。给定下界，按最小可用点从 $A$ 中递归取长 $\kappa$ 的严格递增列，每一步用正则性界住所取初段，取末上确界仍小于 $B$，由闭性属于 $A$。上确界的共尾度为 $\kappa$，因为 $\kappa$ 正则且可对任何更短共尾列逐项取首次越过的下标。这样得到的点不固定。因此固定点集不含任何闭无界集。还可令 $A=D$，这时所得点虽不固定，却在其下方有共尾多个固定点。为保证后一断言，可先改取 $D$ 与固定点集的极限点集的交，后者由固定点集无界及 $B$ 的正则性是闭无界集。此证同样适用于独立复核中 $k$ 的临界下标。

所以 $G$ 含全部闭无界集且 $S_\kappa^B\in G$ 时，必有 $D\cap S_\kappa^B\in G$ 且 $\operatorname{Fix}_j(B)\notin G$。这两句相容于上述集合关系，不能从中推出该 $G$ 存在或不存在。P 的商长条件和低共尾端点的 $\rho_G$ 问题仍须另证。
