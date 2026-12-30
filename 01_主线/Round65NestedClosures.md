# 第65轮　首次分歧的迭代闭点链

2026-12-29　[第64轮首次分歧](FirstDisagreement64.md) · [全秩转移](AllAllowedTransfer64.md) · [理论校准](../04_审计/ConsistencyCalibrationTheory.md)

## 1　范围和记号

只讨论端点情形
\[
  \alpha=\kappa _1,\qquad Q=j(C),\qquad
  D_0=\bigcap\{X\subseteq C:X\text{ 是允许闭无界集}\}.
\]
令 $k=j(j\restriction V_L)$，其中 $L$ 已包含下文所有集合参数。对同一个集合嵌入 $k$ 作普通复合，定义
\[
 D_n=k^n(D_0),\qquad \vec E_n=k^n(\vec E),\qquad
 z_n=k^n(z),\qquad w_n=k^n(w),
\]
其中 $z=\max D_0$，而
\[
 w=\min(k(D_0)\setminus(z+1)).
\]
这里 $k^n$ 是 $k$ 的普通 $n$ 次复合，不是把 $j^n$ 当作一个新的移秩嵌入。第64轮已证明
\[
 D_0\sqsubsetneq D_1,
 \quad E_x^{(2)}=E_x\Longleftrightarrow x<w,
 \quad \operatorname{cf}(w)=\theta.
\tag{1}
\]

## 2　逐次转移的真初段

对每个 $n<\omega$，把第64轮的纯集合证明同时作用于参数 $k^n(D_0),k^n(\vec E),k^n(z),k^n(w)$。所有证明步骤都是带集合参数的纯公式取像，且 $k$ 固定 $C,\delta$ 及相应的有限迭代临界序列。因此得到
\[
 D_n\sqsubsetneq D_{n+1},\qquad
 z_n=\max D_n,qquad z_n<w_n<z_{n+1},
\tag{2}
\]
以及
\[
 E^{n+1}_x=E^n_x\Longleftrightarrow x<w_n,
 \qquad a(E^n_{w_n})=k^n(j(s))=j^{n+1}(s).
\tag{3}
\]
其中 $E^n_x$ 表示 $\vec E_n$ 的第 $x$ 项。特别地，$w_n$ 严格递增，因为 $w>z$ 且 $k$ 严格递增，而 $k(z)>z$。

式 (2) 的“初段”是序型初段。仅有集合包含 $D_n\subseteq D_{n+1}$ 不足以得到后文的序型计算，必须使用第64轮给出的首个新增点和递增枚举位置。

## 3　极限并及其序型

定义
\[
 D_\omega=\bigcup_{n<\omega}D_n.
\]
由 (2)，$D_n$ 是递增的序型初段，且
\[
 \operatorname{otp}(D_n)=\kappa_{n+1}+1.
\]
因此真初段链给出
\[
 \operatorname{otp}(D_\omega)=\sup_{n<\omega}(\kappa_{n+1}+1)
 =\lambda,
 \qquad \lambda=\sup_{n<\omega}\kappa_n.
\tag{4}
\]
不能把右端写成 $\lambda+1$。每个 $z_n$ 都是 $D_n$ 的末点，但 $z_n<z_{n+1}$，所以并集没有最大点。

由于 $k(D_n)=D_{n+1}$，且 $k$ 对有限并集保持并集，
\[
 k(D_\omega)=\bigcup_{n<\omega}k(D_n)
 =\bigcup_{n<\omega}D_{n+1}=D_\omega.
\tag{5}
\]
同理 $k(\lambda)=\lambda$。令 $z_\omega=\sup_{n<\omega}z_n$，则 $z_\omega<C$，且 $k(z_\omega)=z_\omega$。这里 $z_\omega$ 的共尾度至多为 $\omega$，这与第64轮对 $z$ 或 $w$ 的共尾度结论无关，因为 $z_\omega$ 尚未证明属于 $D_0$ 或任何 $D_n$。

## 4　分量表的有限阶段稳定

若 $x<w_n$，则由 (3) 有 $E^{n+1}_x=E^n_x$。因此每个固定的 $x<\sup_n w_n$ 若落在某个 $[w_m,w_{m+1})$ 中，其分量在第 $m+1$ 阶以后保持不变。该事实只给出逐点的有限阶段稳定，不产生一张由所有稳定值组成、并且具有允许输入的整表。特别是不能把
\[
 x\longmapsto\text{“第一个稳定阶段的分量”}
\]
直接当作 $j$ 或 $k$ 的允许参数，也不能从它构造新的全长商序。

## 5　没有得到矛盾的原因

式 (5) 只是 $k$-不动性。第64轮的闭点判据是
\[
 D_0=D^{(2)}\cap\operatorname{Cl}(k\restriction C),
\]
而 $D_\omega$ 并未证明包含于 $D^{(2)}$，也未证明其中每个点属于 $\operatorname{Cl}(k\restriction C)$。所以不能由 $k(D_\omega)=D_\omega$ 反推 $D_\omega\subseteq D_0$，更不能把 $z_\omega$ 当作原始最大公共点。

此外，$\operatorname{cf}(\lambda)=\omega$ 并不违反 $k(\lambda)=\lambda$。$k$ 的临界点是 $\kappa_1$，而 $\lambda>\kappa_1$ 的固定性来自临界序列上确界；固定序数可以具有可数共尾度。因而“极限并的序型被固定”本身不能排除端点情形。

## 6　可继续检验的精确问题

后续若要从这条链得到实质矛盾，至少需要一个新的桥接引理，例如证明 $D_\omega$ 的某个尾段仍满足原始允许闭无界点判据，或证明 $z_\omega$ 的分量具有一个与 $j^{n+1}(s)$ 不相容的商长界。现有第64轮公式只给出每个有限阶段的分歧位置，尚未提供这样的跨阶段闭合性。

本轮结论是严格的结构性增量，不排除任何一个端点子情形，也不改变命题 P 的地位。
