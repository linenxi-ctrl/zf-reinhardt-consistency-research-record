# 两个方向的最小辅助深度与精确同步

[联合种子坐标](JointProjection.md) · [有限合并历史](JointClock.md) · [可加步数差](OrbitLag.md)

记 $A_i,B_j$ 为同一对图下两行的父秩，$\alpha_i,\beta_j$ 为相应种子，$s_{i,j}=\pi(\alpha_i,\beta_j)$。仍用[受保护函数的取值集](JointProjection.md) $K(s)$。本篇没有全覆盖假设。

## 1　两种检验至多相差一次同时后移

在 $(i,j)$ 处定义
$$
\begin{aligned}
C_{AB}(i,j)&:\quad A_{i+1}\le_*\{A_i,B_j\},\\
P_{AB}(i,j)&:\quad d(A_i)\in K(s_{i,j}).
\end{aligned}
$$
$C$ 问哪一段辅助历史的固定性已够用，$P$ 问是否有受保护函数直接表示真实下一坐标。两者对 $j$ 都向上封闭，因为可投影到此前各步。关键关系为
$$
\boxed{\quad P_{AB}(i,j)\ \Longrightarrow\ C_{AB}(i,j)\
\Longrightarrow\ P_{AB}(i+1,j+1).\quad} \tag{1}
$$
第一箭头由取值集的固定性。第二箭头用 $s_{i+1,j+1}$ 已经提供 $d(A_i),d(B_j)$，按[多元坐标函数](ExactRecovery.md)从 $C_{AB}(i,j)$ 读出 $d(A_{i+1})$。它不需要另选辅助行，也没有添加新的高参数。

令 $f_{AB}(i)$、$g_{AB}(i)$ 依次为使 $C_{AB}(i,j)$、$P_{AB}(i,j)$ 成立的最小 $j$，无解记 $\infty$。于是
$$
f_{AB}(i)\le g_{AB}(i),\qquad
g_{AB}(i+1)\le f_{AB}(i)+1. \tag{2}
$$
若曾有一次有限 $f$，以后 $f$ 始终有限，$g$ 至多再等一步也始终有限。这里的检验是存在性的，不假设给定两枚边缘超滤子就能找出坐标函数。

## 2　每个方向只有三种长期行为

令
$$
E(A,B)=\{k\in\mathbb Z:\exists i,j<\omega\quad
C_{AB}(i,j)\ \land\ k=i+1-j\}.
$$
由 (1) 改用 $P$ 得到同一集合。对同一格同时后移任意步仍有见证，所以 $E$ 向下封闭。并且
$$
E(A,B)\subseteq D(A_0,B_0).
$$
事实上由局部传播，$A_{i+1+l}\le_*\{A_i,B_{j+l}\}$ 对全部 $l\ge0$ 成立，取固定额外项 $A_i$ 即可。没有将一般 $D$ 中的任意有限额外参数缩小为这一项。

在 $f$ 有限的尾部，整数 $k_i=i+1-f_{AB}(i)$ 非降，且
$$
k_i\le i+2-g_{AB}(i+1)\le k_{i+1}.
$$
因此有以下完整分类。

* $E$ 为空。两个深度在所有时刻均为 $\infty$。
* $E$ 有最大元 $k$。充分晚时
$$
\boxed{\quad f_{AB}(i)=g_{AB}(i)=i+1-k.\quad} \tag{3}
$$
* $E=\mathbb Z$。则 $i+1-f_{AB}(i)$ 和 $i+1-g_{AB}(i)$ 都趋于正无穷。

第二种情形的同步不要求任何宽度或共尾度条件。第三种只说明节省的步数无界，不意味着所需的辅助历史本身有界。

## 3　反方向一次成功的后果

若 $C_{BA}(s,t)$ 成立，令 $l=s+1-t$。由[无正循环](OrbitLag.md)，每个 $C_{AB}(i,j)$ 必须满足
$$
(i+1-j)+l\le0,\qquad j\ge i+1+l. \tag{4}
$$
所以只要反方向有一次成功，正方向要么完全不成功，要么属于式 (3)。若双方各有一次成功，则双方最终同步，两个最大步数之和不超过零。

若 $f_{AB}(i)\le J$ 在无穷多个 $i$ 成立，则 $E(A,B)=\mathbb Z$，所以
$$
\boxed{\quad\forall s,t<\omega\qquad
B_{s+1}\not\le_*\{B_s,A_t\},\qquad
d(B_s)\notin K(\pi(\beta_s,\alpha_t)).\quad} \tag{5}
$$
结论涉及固定关系及受保护投影，不排除使用事后另外指定的高参数作出一次常值预测。

对目标行 $A$，[无穷命中等价检验](JointProjection.md)现在还可写成
$$
\begin{aligned}
&\text{有一条 OD 规则在本行无穷命中}\\
&\quad\Longleftrightarrow\ \exists B\ \exists J<\omega\quad
f_{AB}(i)\le J\ \text{在无穷多个 }i\text{ 成立}\\
&\quad\Longleftrightarrow\ \exists B\ \exists J<\omega\quad
g_{AB}(i)\le J\ \text{在无穷多个 }i\text{ 成立}.
\end{aligned}
$$
前向可取 $J=0$，并将原命中步数后移一次。若只知 $f$ 在无穷多个位置不超过 $J$，用 $B_J$ 这个固定秩作参数，枚举 $C^+(\{A_i,B_J\})$ 就能命中当前右秩，或按 (1) 把 $g$ 的界改为 $J+1$。故若能为某个 $A$ 证明对每个 $B$ 都有 $f_{AB}(i)\to\infty$，就排除了该行的无穷命中。排除第三种长期行为是更强的充分条件。

## 4　把分类转回真实联合历史的可恢复深度

对[合并行](JointClock.md)记
$$
H(n)=\max\{m:A_m\le_*\{A_n,B_n\}\},\qquad
H_K(n)=\max\{m:\alpha_m\in K(s_{n,n})\}.
$$
两者至少为 $n$，由高源逃逸有有限上界，且 $H_K(n)\le H(n)$。置 $U(n)=H(n)-n$，$V(n)=H_K(n)-n$。则
$$
\boxed{\quad 0\le V(n)\le U(n)\le V(n+1),\qquad
\sup_{n<\omega}U(n)=\sup(\{0\}\cup E(A,B)).\quad} \tag{6}
$$
最后一个上确界允许为正无穷。

若 $m=H(n)$，对每个 $n\le r\le m$ 都有 $A_r\le_*\{A_n,B_n\}$。从 $s_{n+1,n+1}$ 取 $d(A_n),d(B_n)$，对各 $r$ 使用坐标函数，就能从已有的 $\alpha_n$ 接出 $\alpha_{m+1}$。所以 $H_K(n+1)\ge H(n)+1$。若 $H(n)>n$，取 $i=H(n)-1$，有 $C_{AB}(i,n)$，故 $U(n)\in E(A,B)$。反过来，若 $C_{AB}(i,j)$ 给出正步数 $k=i+1-j$，对任意 $n\ge\max(i,j)$ 取 $l=n-j$，由传播
$$
A_{n+k}\le_*\{A_i,B_n\}\le_*\{A_n,B_n\}.
$$
故充分晚的 $U(n)$ 至少为 $k$。这证明 (6)。

若 $E$ 为空或有最大元，置 $K_0=\max(\{0\}\cup E)$。则充分晚时 $H(n)=H_K(n)=n+K_0$。由 $c_A(m)=\min\{n:H(n)\ge m\}$ 和[坐标恢复公式](ExactRecovery.md)，充分晚时
$$
c_A(m)=d_*(m)=m-K_0 .
$$
若 $E=\mathbb Z$，两个可提前的步数 $U(n),V(n)$ 都趋于正无穷，而反方向的两个提前量在每个阶段都严格为零。因此，无全局覆盖时的同步障碍已经定位为一种单向情形。

## 5　为何仍须区分节省步数与辅助深度有界

纯自然数例子 $f(i)=g(i)=\lfloor i/2\rfloor$ 满足 (2)，并有 $i+1-f(i)\to\infty$，却没有固定 $J$ 能在无穷多个位置够用。它只用来检查 (2) 的逻辑力度，没有声称存在实现这组数据的嵌入。尚需利用真实种子或固定图的额外性质来排除 §3 的有界子列。
