# 固定右秩函数后，任意 OD 规则都在某个上锥完全失效

[一次命中的提升](HitGaps.md) · [第十六轮的固定锥底](ConeEscape.md) · [共尾预测理想](CofinalPrediction.md)

本篇使用[加强的高源要求](HitGaps.md)以及 $P$ 上的有限共同上界。先固定满足这些条件的任意一对图及其右秩函数 $\Phi$。与选择预测器在先的构造不同，下面不再改变见证。

## 1　局部固定参数也可以统一消去

沿用 $\mathcal A_t$。其元素为 $A\in V_R$，满足存在有限 $B\subset h$ 使每个固定 $t,\delta,h,B$ 各项的基础图固定 $A$。这里 $t\in I$，图为 $V_R$ 上临界点小于 $\delta$ 的初等自图。

给定任何 OD 部分函数 $G(t,A,v)$，$v\in V_h$，令
$$
L_G(t)=\{G(t,A,v)\in I:A\in\mathcal A_t,\ v\in V_h,\ G(t,A,v)\downarrow\}.
$$
存在单一 OD 部分函数 $g:I\times h\rightharpoonup I$，对所有 $t$ 有 $\operatorname{ran}g(t,\cdot)=L_G(t)$。

先对每个具体 $A$ 把 $V_h$ 输入分层，用层高和层内的递增序号编码，得到等值域的 OD 表 $G'(t,A,i)$，$i<h$。分层时只对固定 $A$ 使用 $h$ 封闭，不要求这个参数本身可良序。固定 $t,i,B$，只让 $A$ 遍历由该组标记保护的所有集合，收集相应 $G'$ 输出得到 $Y_{t,i,B}$。

取反射高度，正确计算 $G'$、保护条件和该行的枚举。取充分晚的高处 $Q_j$ 固定该高度、定义参数、$R,t,\delta,h,i$ 和 $B$ 各项。它固定输出集本身。它在 $V_R$ 的限制符合上述标记，故逐点固定这一行允许的所有 $A$，进而逐点固定 $Y_{t,i,B}$。对固定枚举的临界点位置作比较，得到
$$
\operatorname{otp}Y_{t,i,B}<\operatorname{crit}(Q_j)<\delta .
$$
最后用 $h$ 编码有限 $B$、$i$ 和一个小于 $\delta$ 的位置即可。该方法是[定理 K](FixedRanks.md)的固定参数版本。可对不同的行使用不同的图，统一表的定义只用输出集的序数枚举。

如果希望同时读取任意 $x\sqsubseteq t$ 且 $A\in\mathcal A_x$，也可先在 $C^+(t)$ 里用一个低序号列出 $x$。因为 $\mathcal A_x\subseteq\mathcal A_t$，刚才的编码照样适用。

## 2　一个固定高源见证，所有规则分别得到一个锥

令 $b=b_g\in P$ 为[提升引理](HitGaps.md)中表 $g$ 对应的附加秩。则
$$
\boxed{\qquad
\forall t\in I\quad b\sqsubseteq t\ \Longrightarrow\ 
\Phi(t)\notin L_G(t).
\qquad} \tag{1}
$$
若有命中，$\Phi(t)=g(t,i)$。提升给出
$$
\Phi^2(t)\sqsubseteq\{b,\Phi(t)\}\le_*\{t,\Phi(t)\}.
$$
取 $A=\{t,\Phi(t)\}$。于是 $\Phi[A]\subseteq C^+(A)$，两个成员涉及的有限标记可以合并成同一个 $B$。这直接违反[定理 O](RightMap.md)的有限集合形式 $\Phi[A]\not\subseteq C_B(A)$。证明无须假定 $t\sqsubseteq\Phi(t)$。

对任意事先固定的 $a\in P$，可用[乘积引理](RankCones.md)把失败锥底换成同时支配 $a,b$ 的 $P$ 中元素。若想读 $x\sqsubseteq t$ 的规则输入，用 §1 最后一段的扩大表即可。

这两个次序须区分。

* [第十六轮](ConeEscape.md)先选一个实际首秩 $a$，再给规则，最后取一份见证在整个 $\uparrow a$ 逃逸。
* 本篇先固定加强高度下的实际见证，再给任意规则，最后取该规则对应的锥底。若把锥底也先于规则固定，该结论不成立。锥底上的值可被一条事后指定的常值规则猜中。

## 3　共尾命中理想在这一族上的限制

固定 $a\in P$ 及 $D=P\cap\uparrow a$。共尾命中要求对每个 $s\in D$，都在某个 $t\in D$、$s\sqsubseteq t$ 处猜中。对每一份加强高源记录，(1) 都给出反例锥。因此按[第十七轮 §1](CofinalPrediction.md)的小族定义，在全由这些记录组成的任意子族 $\mathcal X'$ 上，
$$
\boxed{\qquad \mathcal J\restriction\mathcal X'=\{\varnothing\}.\qquad} \tag{2}
$$
事实上，任何包含其中一条记录的族都不能被单一 OD 规则共尾命中。这适用于非 OD 子族。对原来较低高度的全部记录，没有证明理想也同样退化。

若仍要求首秩恰为旧的 $a$，需另行保证高源格非空。若重新在加强高度下选择首秩，非空性来自原来的两图构造。式 (2) 不把不含任何高源记录的旧格当成有见证。

## 4　不用删除即可获得同时分叉

对高源记录 $r$ 记其函数为 $\Phi_r$。固定一张 OD 检验关系 $T(t,A,r)$，允许检验依赖整个记录。设 $\mathcal B$ 为任意 OD 的加强高源记录族。令
$$
S(t,A)=\{\Phi_r(t):r\in\mathcal B,\ T(t,A,r)\}.
$$
对每一个 $r\in\mathcal B$，有一个 $b\in P$ 使
$$
\begin{split}
b\sqsubseteq t,\quad A\in\mathcal A_t,\quad T(t,A,r)
\quad\Longrightarrow\quad
\operatorname{otp} S(t,A)\ge (h^+)^{\rm HOD}.
\end{split} \tag{3}
$$
更精确地，此时不存在从 $V_h$ 部分满射到 $S(t,A)$、且可由 $A$ 和有限序数参数定义的函数。

若存在这种覆盖，在每个可覆盖的 $(t,A)$ 处按[分支篇 §1](../03_辅助/Branching.md)读出首个有效代码，以 $v$ 作输入。所得单一规则 $G(t,A,v)$ 是 OD。对给定 $r$ 用 (1) 取得失败锥，故锥上所有包含该记录的格都不可覆盖。若某格序型小于 HOD 后继基数，则可先在 HOD 用 $h$ 枚举其序型，再用 $A,t$ 读取 $S(t,A)$ 的递增枚举，矛盾。

特别地，固定任何一条高源记录，对足够高的每个 $t$，同时允许保留该记录中所有被 $t$ 支配的有限超滤子样本。具体取 $A$ 编码原前缀和若干右超滤子，要求其秩与查询输入均在 $C^+(t)$，再用秩保护及有限标记合并。只要检验是预定的同一公式，锥底就不随样本变化。给定一个具体样本后，可与锥底取共同上界。换来的答案是其他同样本见证在 $t$ 上的值，不保证 $t$ 正是样本之后的下一实际父秩。

**仍缺的方向。** 在这一族上，共尾命中不能再把不同的非空子族区分开来。真正尚未解决的是同一条原路径上是否可能间歇命中无穷多次，以及能否在全族上得到所需的统一单次命中。一个失败锥并不必然与给定的可数路径相交。
