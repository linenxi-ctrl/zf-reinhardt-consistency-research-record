# 第 49 轮　每一点都能读出其左边最后的公共闭点

2026-12-29　[方向 E、K、Y、AA、AH1、AM1、AO1 至 AT1](../work/49_directions.md) · [公共闭集有界](CompositeClosure49.md) · [单点见证](ClubWitness49.md) · [商序同构](QuotientEdge49.md)

## 1　公理、范围和结果

**完整理论在指定层的必要条件。** 使用 $T_{\rm set}^j$ 的 ZF、含 $j$ 的分离替代、带集合参数的纯初等性及临界点。用指定层、分量点判据、商良序、单个存在见证和已证的公共闭集有界性。投影比较只使用给定的正则 $C$、良序函数商及所说明的闭无界性。无 AC、DC、可数选择、序数族选择或商截面。一般超积的初等性也未使用。

记 $\mathcal O$ 为允许序数，$C=r_\beta=|s|^+$，$D_0$ 为允许闭无界集的交，$\min D_0=s$，$\max D_0=z$。对 $y<C$ 令
$$
 J_y=\{g(y):g:C\to C\text{ 允许}\},\quad
 u(y)=\sup J_y,\quad
 \Lambda_y=\operatorname{otp}(C^C/E_y).
$$
有 $\Lambda_y\le Q$，且等号当且仅当 $y\ge z$。对 $s\le y<C$，定义
$$
              v(y)=\max(D_0\cap(y+1)).
$$
最大值由非空及闭性保证。主要结论为
$$
 \boxed{\quad v(y)\in J_y,\qquad
          y\ge z\Longrightarrow z\in J_y,\quad J_z\subseteq J_y.\quad} \tag{1}
$$
读数函数允许取决于 $y$。本文还给出 (1) 所用的唯一商秩，而没有提供统一函数。

## 2　先用下一点公式求最后的公共闭点

固定 $y\ge s$，记 $v=v(y)$。集合 $J_y\cap[v,y]$ 包含 $y$。取其最小元 $x$。若 $x>v$，则 $x\notin D_0$，取一个允许的闭无界集 $D$，使 $x\notin D$。由 $v\in D$，有
$$
          v\le d=\sup(D\cap x)<x.
$$
最后的严格不等式只用 $D$ 闭且 $x\notin D$，也适用于后继 $x$。$d$ 是一张允许函数在 $x$ 处的值，由复合封闭 $J_x\subseteq J_y$，矛盾。于是 $x=v$，得 (1)。

还可只从上确界读出同一个值，
$$
 v(y)=\min\{x\in J_y:u(x)=u(y)\}. \tag{2}
$$
这是因为 $u$ 是严格下一公共闭点函数，最后一点之后取 $C$。在 (1) 中的 $x<v$ 有 $u(x)\le v<u(y)$。这里不需要 $D_0$ 或 $v$ 本身为允许参数。

## 3　模测度的单个投影与严格比较

对 $C$ 上 $C$ 完备超滤子 $F$，及 $t<\Lambda(F)$，记
$$
 P_F(t)=g_*F,\qquad q_F(g)=t .
$$
若两个函数有同一秩，则它们模 $F$ 相等，推前相同。这个定义是单值关系的替代。实际使用时可以为当前的 $t$ 取一张 $g$，并未选出 $t\mapsto g_t$。还可定义
$$
 i_{F,t}:\Lambda(P_F(t))\longrightarrow\Lambda(F),\qquad
             q_{P_F(t)}(f)\longmapsto q_F(f\circ g).
$$
此图与两个代表的取法无关，严格保序。记 $a(F)=q_F(\mathrm{id}_C)$，有 $i_{F,t}(a(P_F(t)))=t$。

若 $F=E_y$ 且 $t\in\mathcal O\cap\Lambda_y$，有一张允许的 $g$ 实现 $t$。令 $x=g(y)$。则
$$
               P_{E_y}(t)=E_x. \tag{3}
$$
确实，推前由 $(E_y,C,t)$ 唯一定义，因此有序数输入表示。对允许子集用 $g^{-1}$ 和点判据立即得到两者判断相同，再以[允许区别见证](ClubWitness49.md)得相等。任意一个非允许代表给相同推前，但不需在 $y$ 处取相同值。

若 $F$ 含全部闭无界集且 $t<a(F)$，则
$$
                 \Lambda(P_F(t))\le a(F)<\Lambda(F). \tag{4}
$$
对选定的一张 $g$，有 $\{x:g(x)<x\}\in F$。任取 $f:C\to C$，$f$ 的非零极限闭合点集在 $F$ 中。在两大集之交上 $f(g(x))<x$。故整个 $i_{F,t}$ 的像都在 $a(F)$ 以下。这里对每个 $f$ 单独比较，不对全体闭无界集取交。特别地，
$$
             x\in J_y\cap y,\ y\in D_0\quad\Longrightarrow\quad
             \Lambda_x\le a(E_y)<\Lambda_y.
$$
在这个推论中由于退缩点集允许，实际严格退缩蕴含模 $E_y$ 严格退缩。没有要求 $E_y$ 正规。

## 4　尾段的纯公式投影

令 $\mathscr B$ 为 $C$ 上全部 $C$ 完备、包含所有闭无界集的超滤子。对每个 $y\ge z$，有
$$
 \boxed{\quad
 t(y)=\min\{t<\Lambda_y:\Lambda(P_{E_y}(t))=Q\},
 \qquad P_{E_y}(t(y))=E_z .\quad} \tag{5}
$$
更强地，在 $t<Q$ 中，
$$
    P_{E_y}(t)\in\mathscr B,\quad\Lambda(P_{E_y}(t))=Q
             \quad\Longleftrightarrow\quad t=t(y). \tag{6}
$$

先说明 (5)。恒等秩是候选，最小值从 $E_y,C,Q$ 唯一确定，均有序数输入表示。取一张允许的对应函数，由 (3) 及尾段公式，所得值在 $[z,C)$。反过来 (1) 给出一张允许函数在 $y$ 处取 $z$，其秩也满足条件。按秩与实际值的序同构，最小值正好投向 $z$。为证 (6)，若还有别的 $t$，取满足左侧而不同于 $t(y)$ 的最小序数。它也有序数输入表示，故能作同样的检验。实际函数值在 $D_0$ 且不小于 $z$，只能等于 $z$，与不同秩矛盾。由此 (6) 处理了全部秩，不仅是预先允许的秩。这个最小反例技巧只对所述纯可定义条件有效。

对同一 $y$，$i_{E_y,t(y)}:Q\to Q$ 为严格递增共尾函数。它把 $\mathcal O\cap Q$ 映进自身。通过[实际值同构](QuotientEdge49.md)恰对应于 $J_z\subseteq J_y$ 的包含。故
$$
          a(E_z)\le t(y)\le a(E_y),\qquad
          t(y)<a(E_y)\ \Longleftrightarrow\ y>z.
$$
不因此认定该保序映射满射，也不把同一推前类的存在上升为选择函数。

## 5　有限联合分量的检验

只讨论给定的有限元组。取 $C$ 上由序数规范配对诱导的双射 $b_n:C^n\to C$，$n\ge1$。对向量 $\vec x$ 把 $E_{b_n(\vec x)}$ 沿逆编码推到 $C^n$，记作 $F_{\vec x}$。它有序数输入表示，$C$ 完备，且对允许的 $A\subseteq C^n$ 有
$$
                   A\in F_{\vec x}\iff \vec x\in A.
$$
这是在 $C$ 上用 (3) 的同一验证。对所有允许的投影，边缘就是相应的联合分量。若原向量每个分量都小于 $s$，编码也小于 $s$，分量是主的。若含某个不小于 $s$ 的坐标，编码不可能小于 $s$，因为逆编码允许。用配对的闭合点，还可验证
$$
                u(b_n(\vec x))=u(\max\vec x).
$$
两向分别用允许的坐标投影、以及对角求界将有限元组编码限制在一个公共闭点以下。具体地，给定允许的 $f:C^n\to C$，函数 $\xi\mapsto\sup\{f(\vec w)+1:\vec w\in(\xi+1)^n\}$ 是允许的 $C$ 值函数，故任一公共闭点同时对全部有限元闭合。

若 $x_0,\ldots,x_{n-1}<w$ 且 $E_w$ 正规非主，则
$$
        F_{\vec x,w}=F_{\vec x}\otimes E_w,\qquad
        A\in F_{\vec x}\otimes E_w\
        \Longleftrightarrow\ \{\vec v:A_{\vec v}\in E_w\}\in F_{\vec x}.
$$
对允许 $A$，给每个 $\vec v$ 记录 $E_w$ 在 $A_{\vec v}$ 与其补之间的唯一判断集。按 $b_n$ 对角交仍属 $E_w$，因为任意违反位置给出一个退缩的最小失败下标。对角交本身允许，故含 $w$。又 $w\in D_0$，$b_n(\vec x)<w$，从而在 $\vec x$ 行有 $w\in A_{\vec x}\iff A_{\vec x}\in E_w$。将点判据用于前部并用单个允许区别见证即可得测度相等。

于是联合函数商序型严格超过前部的商序型。所有只看前部的函数模积都严格小于最后一坐标，因最后一测度均匀。这个比较给出任一已实现有限正规点列的上界检验。现在 $D_0$ 已有界，不能由此取得尾段上任意高的正规点。也没有把可数元组直接编码成 $C$ 上单个点。
