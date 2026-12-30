# 第 49 轮　遗漏闭无界集的低参数见证

2026-12-29　[方向 A](../work/49_directions.md) · [上轮的条件断言](ClubDichotomy48.md) · [分解](SeedDisintegration.md) · [允许参数](SeedHOD.md)

## 1　公理、范围、状态

**已证明。** 在完整的一排序 $T_{\rm set}^j$ 中，用 ZF、含 $j$ 的分离及替代、临界点与带集合参数的纯初等性。用指定的 $\eta=\sup_n\eta_n$、每个 $\eta_n$ 及 $\eta,\delta=\eta^+$ 固定、$\Theta(V_{\eta_n})<\eta$、[小族命中](SmallProjection.md)、第 43–45 轮的首个缺口、第 48 轮的[像分量](CanonicalLift48.md)及[高完备测度编号](MeasureCodes48.md)。不用 AC、DC、可数选择、序数族选择、商截面或一般超积初等性。结论适用于所述指定层，未声称仅凭 $H_1$ 即可证明。

仍令 $M=\sup_{i<\kappa}r_i$，$C=r_\beta=|s|^+$，$\theta=\operatorname{cf}(s)=r_\gamma$，$\kappa\le\gamma<\beta<\kappa_1=j(\kappa)$。$[s,C)$ 没有短支撑点。允许参数指有限多个像集合和 $V_\eta$ 的元素，以及由此唯一确定的集合。每个小于 $s$ 的序数都允许。允许性依照[像分量 §3](CanonicalLift48.md)在各个固定类型内以表表示，外部讨论一个公式时按该公式展开，不定义全域真谓词。

## 2　序数输入给出存在见证

称 $p$ 有**序数输入表示**，若 $p=j(F)(u)$，其中 $F$ 是以某个非零 $\nu<\eta$ 为域的集合函数，$u<j(\nu)$。全体像参数、每个 $u<\eta$ 和每个 $\alpha<s$ 都有此表示。对 $\alpha$ 用一份短支撑的递增枚举。有限个这种参数可以合并。取某个共同的较大 $\eta_n$，用给定的有序对编码双射把有限乘积编入 $\eta_n$，在像端用该双射的像编码目标输入。对唯一确定的纯公式运算也封闭，源端无唯一值的坐标填空集即可。

**引理 1。** 若 $p$ 有序数输入表示，且 $V\models\exists x\,\varphi(x,p)$，其中 $\varphi$ 为固定的纯公式，则有一个允许的 $x$ 满足 $\varphi(x,p)$。不要求这个 $x$ 仍有序数输入表示。

写 $p=j(F)(u)$，令 $I=\{i<\nu:\exists x\,\varphi(x,F(i))\}$。纯初等性给 $u\in j(I)$。在每个 $i\in I$ 上取见证的最小秩，将该秩的全部见证记作 $X_i$。替代得到非空集合族。对带行号的族 $\{\{i\}\times X_i:i\in I\}$ 用一次小族命中，引理只需 $I$ 可良序、长度小于某个 $\eta_m<\eta$。有一张 $T:L\to\bigcup_{i\in I}(\{i\}\times X_i)$，其中 $L\subseteq V_{\eta_m}$，并且
$$
\forall i\in I\ \exists v\in L\ \exists x\ [T(v)=(i,x)\ \land\ \varphi(x,F(i))].
$$
这是带集合参数的纯公式。取像，在 $u$ 处取一个 $v\in j(L)\subseteq V_{\eta_m}$。$j(T)(v)$ 的第二分量即所求。这里仅对一个目标的一个存在量词取见证，没有把 $i\mapsto X_i$ 变成选择函数。$\square$

**适用边界。** 若参数必须以 $V_{\eta_n}$ 而非小序数为输入且没有别的表示，不能照此对其整个输入域调用序数族命中。下文每次都核对原参数的表示。

## 3　像分量的唯一性补证和闭无界检验

取 $a<j(B)$，$B$ 是非零序数。在第 43 轮任一分解下，令 $\widetilde E_a=j(\vec D)(j(\pi)(a))$。它有序数输入表示。对所有允许的 $A\subseteq j(B)$，有
$$
A\in\widetilde E_a\quad\Longleftrightarrow\quad a\in A.
\tag{1}
$$
这里用第 43 轮[分解式 (2)](SeedDisintegration.md)对单张源表的值域作测试，详见[第 48 轮](CanonicalLift48.md)。对固定的允许底集 $T$，设 $E,E'$ 是其上的超滤子且都有序数输入表示。若它们不同，纯公式 $\exists A\ (A\in E\land A\notin E')$ 成立，引理 1 给出一个允许的区别集合。因此验证全部允许测试相同，足以证明这两个超滤子相等。

这证明了 (1) 的像分量与分解无关，**即使两次用的投影不同**。对于同一投影，也可直接用行列模 $W$ 唯一。这里固定的是点 $a$，未由 $U^a_B=U^{a'}_B$ 推出两点的像分量相等。第 48 轮原文在固定投影下的证明和“由 $U^a_B$ 唯一确定”的措辞分别需要这一补证和限制。

对 $s\le y<C$，令 $E_y$ 为 $B=M,a=y$ 的像分量限制到 $C$，$N=E_s$。$C=j(\vec r)(\beta)$ 与 $E_y$ 都有序数输入表示。限制后的 (1) 仍成立。$E_y$ 是 $C$ 完备均匀超滤子，$N$ 另有正规性。令
$$
D_0=\bigcap\{D\subseteq C:D\text{ 允许且闭无界}\},\qquad
J_y=\{g(y):g:C\to C\text{ 允许}\}.
$$
这些测试族成集。例如将 $g$ 延长到 $j(M)$ 并以零补齐，可用 [CanonicalLift48 §3](CanonicalLift48.md) 的 $\mathcal H({}^MM)$ 分离出所有所需延长图再取限制。$D_0$ 本身不一定允许。

**定理 2。** $D_0$ 是闭集，最小元为 $s$，且
$$
\boxed{\ y\in D_0\quad\Longleftrightarrow\quad
       E_y\text{ 含 } C\text{ 的每个闭无界集}\ }\qquad(s\le y<C).
\tag{2}
$$

每个允许闭无界集都属于正规 $N$，所以由 (1) 包含 $s$。任意 $t<s$ 被允许闭无界尾段 $(t,C)$ 排除。任意族的闭集交为闭集。若 $y\in D_0$ 且有一个闭无界集不属于 $E_y$，则对参数 $(C,E_y)$ 应用引理 1，得到某个**允许的**闭无界集 $D'\notin E_y$。由 (1) 有 $y\notin D'$，矛盾。反向直接由 (1) 得出。没有要求最初那个闭无界集允许，也未得到所有 $D\subseteq C$ 的点判据。$\square$

## 4　无界、局部有界与重复是等价的

令 $I=\{y\in[s,C): E_y=N\}$。下列各项等价。

1. $D_0$ 在 $C$ 内无界。
2. 对每个 $y<C$，$\sup J_y<C$。
3. $I\in N$。
4. $I$ 在 $C$ 内无界。

**1 推 2。** 给定 $y$，取 $z\in D_0$ 且 $y<z$。对每个允许的 $g:C\to C$，其非零极限闭合点集 $\{t<C:g\,''t\subseteq t,\ t\text{ 是非零极限}\}$ 是允许闭无界集。因此同一个 $z$ 对全部 $g$ 有 $g(y)<z$。这里没有合并所有函数为一份允许参数。

**2 推 1。** 在 $V$ 中取 $h(y)=\sup\{t+1:t\in J_y\}<C$。它成集，但不主张它允许。由 $C$ 不可数正则，$h$ 的非零极限闭合点集为闭无界集。若 $z$ 是这种点，对任意允许闭无界集 $D$，$g_D(y)=\min(D\setminus(y+1))$ 允许。在每个 $y<z$ 处有 $y<g_D(y)<z$，所以 $z\in D$。故该闭合点集包含于 $D_0$。

**1 推 3。** 闭无界的 $D_0$ 属于 $N$。$S_\theta^C=\{y<C:\operatorname{cf}(y)=\theta\}$ 允许且含 $s$，故也属于 $N$。在二者之交上，(1)、(2) 及分量的完备性保证 $E_y$ 属于[编号引理](MeasureCodes48.md)的 $\mathcal A_\beta$。该族有一份长度 $<\kappa_1<C$ 的枚举。对各纤维用 $N$ 的 $C$ 完备性，必有一个固定的 $E$ 在 $N$ 大集上出现。取一次这样的点知 $E$ 有序数输入表示。给定任一允许 $A\subseteq C$，在这个大集上 $y\in A\iff A\in E$，故 $A\in N\iff A\in E$。用引理 1 对差集的见证，得 $E=N$。未在全部测试上同时取交。

**3 推 4 推 1。** $N$ 均匀。又 $N$ 含一切闭无界集，由 (2) 有 $I\subseteq D_0$。$\square$

本定理补足 [第 48 轮公共闭集审计](ClubDichotomy48.md) 的 $(\mathrm{Club})$，并修正了其中关于反向蕴含、$h$ 的允许性及“每个闭无界集包含尾段”的说法。这里没有证明上述四项成立。
