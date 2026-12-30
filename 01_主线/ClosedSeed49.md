# 第 49 轮　公共闭点的源测度表，末点在普通函数商中的精确位置

2026-12-29　[方向 BO1、BP1、DJ1 至 DM1](../work/49_directions.md) · [短行和普通求值](RowQuotient49.md) · [移动秩](ClubTransfer49.md) · [层内固定](ProductPullback49.md)

## 1　公理与结论

**完整目标在指定层上的必要条件。** 用 ZF、含 $j$ 的分离替代、带集合参数的纯公式初等性、临界点。调用指定层、分解、良序、给定小族的分离引理、闭无界测度层内固定和复合二分。不用 AC、DC、可数选择、序数族选择或商截面。第 4 节另用短行合并及端点条件。记 $J=j\restriction V_L,\ k=j(J)$，取充分高的固定高度。

仍写 $U^y=\{A\subseteq M:y\in j(A)\}$，$M=\sup_{a<\kappa}r_a$，$s<C=r_\beta<j(M)$，$z=\max D_0$。对 $P^0=\prod_{x<M}|x|^+$ 和 $U^y$ 写商长 $\Xi_y$、秩 $q_y^0$、恒等秩 $a_y^0$ 及普通求值 $\ell_y^0$。下面证明
$$
 \boxed{\qquad y\in D_0\quad\Longrightarrow\quad
 U^y\text{ 允许},\quad k(U^y)=U^y,\quad
 a_y^0<s,\quad (y<z\Longrightarrow\Xi_y<s).\qquad}                 \tag{1}
$$
在端点栏即使 $k(z)>z$ 也有 $k(U^z)=U^z$。这与 $k(E_z)\ne E_z$ 同时成立。

## 2　源测度统一压缩

令 $\mathcal I$ 为以下测度的集合。取 $B=r_a$，$a<\kappa$，令 $G$ 为 $B$ 上 $B$ 完备、含全部闭无界集的超滤子，集中在某个共尾度 $\tau$ 的层，且
$$
             \tau\le\kappa\qquad\text{或}\qquad \tau\ge\delta .
$$
以 $(B,G)$ 为元素，另用 $D_{B,G}$ 记 $G$ 向 $M$ 的延长。$G$ 均匀，因任何初段的补包含闭无界集。延长互不相同，不同底集可由最小的测度一初始序数区分。

**引理。** $\mathcal I$ 有一份允许且由 $k$ 固定的无重复枚举 $d:\mu\to\mathcal I$，$\mu<\kappa_1$。$\tau<\kappa$ 或 $\tau\ge\delta$ 的部分还可压到不超过 $\kappa$ 的基数。后一条不要求 $\tau=\kappa$ 层也如此。

事实上 $k(B)=B$，$k(\tau)=\tau$，后者在高层用 $\tau=\delta$ 或 $\tau=r_h$，$h<a$。因此 $k$ 固定 $\mathcal I$ 及其每一项。逐点固定的证明是 $G,k(G)$ 都含 $k\restriction B$ 的闭合点集和同一个共尾度层，再对任意子集与其像比较。用 $M$ 上高完备测度良序的一次像，限制到延长测度并反解 $(B,G)$，即可得允许良序。$M,\kappa,\delta$ 允许，且所用延长还可以再延至 $j(M)$ 以适配像良序。若此良序长度至少为 $\kappa_1$，其前 $\kappa_1$ 项所在子集被 $k$ 固定，取像后仍不改变任何项，却须给出更长无重复枚举，矛盾。故 $\mu<\kappa_1$，进而 $k(d)=d$。对除去 $\tau=\kappa$ 后的每个固定 $B$，相同证明用 $j$ 得长度小于 $\kappa$，合在给定良序中用 $(a,\text{层内位置})$ 即给出 $\kappa$ 编码。

固定 $y\in D_0$，对这个点取一份原分解。记它的外测度为 $W_0$，有效行测度为 $G_i$，宽度 $B_i=r_{a(i)}$。由 $E_y$ 含全部闭无界集，读回在 $W_0$ 大集上各行满足同样性质。若 $\operatorname{cf}(y)\ge\delta$，可再要求源共尾度 $\ge\delta$。若 $\operatorname{cf}(y)<\kappa_1=j(\kappa)$，可再要求源共尾度 $<\kappa$。剩下只有端点栏的 $y=z$，此时 $\operatorname{cf}(y)=j(\kappa)$，可要求源共尾度恰为 $\kappa$。穷尽性由[公共闭集二分](CompositeClosure49.md)及相邻点共尾度下界给出。因而有效行可集中于 $\mathcal I$。将 $\vec G$ 和宽度按 $d$ 反解为位置函数 $m$，无效行填一个固定位置。

## 3　允许表示和整张序数位置表

在 $\mu$ 上取 $W=m_*W_0$，有
$$
       A\in U^y\quad\Longleftrightarrow\quad
       \{i<\mu:A\in D_{d(i)}\}\in W\qquad(A\subseteq M).             \tag{2}
$$
$\mu<\kappa_1$，故 $W\in V_{\kappa_1}\subset V_\eta$，并且被 $k$ 固定。由 (2)，$U^y$ 允许且被 $k$ 固定。$q_y^0,\Xi_y,a_y^0$ 由 $U^y$ 和 $M$ 纯定义，$M$ 被 $k$ 固定。$\Xi_y=\operatorname{otp}(L_y^0)\le C$，而 $a_y^0<\Xi_y$，故 $a_y^0<s$。又 $y<z$ 时 $\Xi_y<C$，于是 $\Xi_y<s$。得到 (1)。

式 (2) 中的 $W$ 唯一。由[小族分离](CanonicalLift48.md)对 $\mu<\eta$ 个延长测度取互不相交的大块，对任一 $X\subseteq\mu$ 将 $X$ 所指的大块取并就可以在 (2) 中读出 $X\in W$ 的判断。所以若按 $D_0$ 的递增位置 $i\le\alpha\le\kappa_1$ 排列，得到唯一的表 $i\mapsto W_i$。**整张表**属于 $V_\eta$，因为长度至多 $\kappa_1+1$，其值是 $\mu$ 上的超滤子。因此按位置排列的 $i\mapsto U^{y_i}$ 也允许。这里的允许性不延伸到 $i\mapsto y_i$。若 $\alpha=\kappa_1$，还不能从逐项被 $k$ 固定断言整张表被 $k$ 固定。

同样，$i\mapsto E_{y_i}$ 也允许。可先将 $\mathscr B$ 按[小枚举](AllClubMeasures49.md)排列，再以 $\eta$ 长允许的有重复枚举代替原枚举。为此可用允许的共尾度与层内位置对，按 $\eta\times\lambda$ 的固定配对编码到 $\eta$，空行补一项。若位置列的值只知道小于 $\eta$，须注意它本身可能落在 $V_{\eta+1}$。这里对 $D_0$ 各点仅使用共尾度 $\le\kappa_1$ 或 $\ge\delta$，后者以 $h<\beta$ 的 $r_h$ 或 $\delta$ 编码。全部这些层及成员均被 $k_2=j^2(J)$ 固定，因此限制后的允许良序长度严格小于 $\kappa_2$。相应位置列确在 $V_\eta$。这也给出不依赖有重复枚举的证明。

## 4　端点栏的普通求值

**另假设 $Q=j(C)$。** 对 $z$ 使用上面固定的 $\mu,d,W$。由[移动秩读回式 (8)](ClubTransfer49.md)，在 $W$ 大集上，
$$
            \Lambda_{B_i}(G_i)=C,\qquad q_{G_i}(J\restriction B_i)=z.
$$
此处 $(B_i,G_i)=d(i)$。把原分解重编到 $\mu$ 上时，在原有效行上 $m$ 是单射，因为不同纤维上集中的测度不同。故仍有对应的纤维投影。可用[短行公式](RowQuotient49.md)或直接按此单射重编其证明，得
$$
          \operatorname{otp}(C^\mu/W)=\Xi_z=C .
$$
定义 $H_W(t)=q_W(\operatorname{const}t)$，$t<C$。这是允许且严格递增的 $C\to C$ 映射。若 $\operatorname{cf}(t)>\mu$，则 $H_W$ 在 $t$ 连续，每个秩小于 $H_W(t)$ 的代表都可改为值域包含于 $t$ 的函数，其值域有界于 $t$。由于 $z\in D_0$，$H_W\,''z\subseteq z$，且 $\operatorname{cf}(z)=\kappa_1>\mu$，故 $H_W(z)=z$。同理在每个共尾度至少 $\delta$ 的公共闭点 $y$ 都有 $H_W(y)=y$。

令 $f_J(x)=J(x)$ 若 $x<M,\ J(x)<|x|^+$，否则填零。有效行上 $|x|^+=B_i=j(B_i)$ 几乎处处成立，所以 $f_J$ 与 $J\restriction M$ 在各有效行上几乎处处相同。用上式及短行公式，
$$
 \boxed{\qquad q_z^0(f_J)=H_W(z)=z,\qquad \ell_z^0(z)=k(z)>z.\qquad} \tag{3}
$$
最后一个求值也可直接用 $j(f_J)(z)=k(z)$，因为 $k(z)<C=|z|^+$。由 $a_z^0<s$ 及 $\ell_z^0(a_z^0)=z$，有 $\ell_z^0(s)>z$。

更一般地，取任一 $t<C$，按短行合并取一张在各有效行上实现常秩 $t$ 的 $f\in P^0$。由行表取像及[实际值同构 (4)](ClubTransfer49.md)，
$$
             \ell_z^0(H_W(t))=L_z(j(t)).                              \tag{4}
$$
特别地对 $t=s$ 得 $\ell_z^0(s)=L_z(j(s))\in k(D_0)$。这里 (4) 只用单个 $t$；没有选择关于 $t$ 的代表表。

**限制。** $q_z^0(f_J)=z$ 不会把 $z$ 变成允许序数。$f_J$ 用到了源端 $J$ 本身，$f_J$ 若允许即与 (1)、(3) 冲突。$k(U^z)=U^z$ 也只关涉源端 $M$ 上的超滤子。不能将它替换成 $k(E_z)=E_z$ 或 $U^{k(z)}=U^z$。
