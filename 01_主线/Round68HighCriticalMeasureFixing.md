# 第68轮　高临界局部嵌入固定共尾度测度

2026-12-29　[第59轮原子修正](StationaryAtoms59.md) · [第64轮首次分歧](FirstDisagreement64.md) · [第67轮共尾度层族](Round67CofinalityLayers.md)

## 1　固定性引理

设 $B$ 是正则底集，$\tau<B$ 是正则共尾度，$e:V_L\to V_L$ 是足够高秩段上的纯初等嵌入，满足
\[
 e(B)=B,qquad e(\tau)=\tau,qquad \operatorname{crit}(e)>\tau.
\]
若 $U$ 是 $B$ 上的 $B$ 完备超滤子，含全部闭无界集并且 $S_\tau^B\in U$，则
\[
                         e(U)=U.\tag{1}
\]

证明取
\[
 D=\operatorname{Cl}(e\restriction B)\cap S_\tau^B.
\]
闭点集的严格下一点构造给出 $\operatorname{Cl}(e\restriction B)$ 闭无界，故 $D\in U$。若 $x\in D$，取一条长度 $\tau$ 的递增共尾列到 $x$。因为 $\tau<\operatorname{crit}(e)$，该列逐点固定，且 $e(x)=x$。于是对任意 $A\subseteq B$，$A$ 与 $e(A)$ 在 $D$ 上逐点相同。由超滤子判定
\[
 A\in U\Longleftrightarrow e(A)\in e(U)\Longleftrightarrow A\in e(U),
\]
故 (1) 成立。证明只对当前给定的 $U$ 使用 $D$，没有选择一族共尾列。

## 2　两个直接应用

### 源宽度

对 P 见证 $G$，取 $B=r_a$、$\tau=\kappa$ 及 $e=k=j(j\restriction V_L)$。因 $\operatorname{crit}(k)=\kappa_1>\kappa$，有
\[
                             k(G)=G.\tag{2}
\]
这与第61轮的有效行计算相容，也不需要假设 $G$ 是某个点像。

### 端点尾段

端点时 $F=E_z$ 是 $C$ 上的 $C$ 完备超滤子，含全部闭无界集并集中于 $S_{\kappa_1}^C$。令
\[
 k_2=j^2(j\restriction V_L),
 \qquad \operatorname{crit}(k_2)=\kappa_2.
\]
因为 $\kappa_1<\kappa_2$ 且 $k_2(C)=C$，固定性引理给出
\[
                 k_2(F)=F\qquad\tag{3}
\]
这里的 $k_2$ 是集合嵌入，不等同于普通复合 $j^2$。

## 3　不能从分量固定推出位置固定

式 (3) 是关于超滤子集合的纯集合等式。对某个一般 \(E_y\) 只有在已知其集中层 \(\tau_y<\kappa_2\) 时才能同样应用固定性引理。\(E_y\) 的下标关系来自含 $j$ 的分量定义，不能对该定义直接使用 $k_2$ 的初等性。因此不能推出
\[
 k_2(y)=y,qquad k_2(\vec E)=\vec E,qquad
 E^{(2)}_y=E_y.
\]
第64轮恰好展示了这种区分：普通复合重作的 $E^{(2)}$ 在 $w$ 处第一次偏离原表，即使某些原表分量在高临界嵌入下作为集合被固定，位置读数仍可能移动。

同理，对 (3) 取普通 $j$ 像只得到
\[
 j(k_2)(j(E_y))=j(E_y),
\]
没有给出 $j(E_y)=E_y$ 或 $j^3(E_y)=j(E_y)$。

## 4　本轮贡献

本轮把第59轮的固定性论证抽象为可重复使用的引理，并将其应用到源行和端点末分量 \(F\)。它强化了“测度集合固定、位置表未必固定”的边界，不能排除 P、内部情形或任一端点子情形。




