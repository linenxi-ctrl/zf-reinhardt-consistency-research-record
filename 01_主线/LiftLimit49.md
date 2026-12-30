# 第 49 轮　短支撑提升的正规极限必失去短支撑

2026-12-29　[方向 U、AB、AN1、BL1、BU1](../work/49_directions.md) · [短支撑提升](CanonicalLift48.md) · [恒等秩](RowQuotient49.md) · [二分](CompositeClosure49.md)

## 1　公理、范围和要点

**完整理论的必要条件。** 以 ZF、含 $j$ 分离替代、临界点及带集合参数的纯公式初等性为原始公理。调用指定层、超滤子良序、源端唯一提升、像分量判据和公共闭集有界性。不用 AC、DC、可数选择、序数族选择、商截面。第 2 节只使用已经确定的、逐点唯一的超滤子，对任意一项核查时可取它的一份分解。

令 $\mathcal D$ 为 $M$ 上全体 $\delta^+$ 完备超滤子，$T(A)=\{D\in\mathcal D:A\in D\}$。对 $y<C$，$U^y=\{A\subseteq M:y\in j(A)\}$。记 $\widehat U^y$ 为[唯一提升](CanonicalLift48.md)，它是 $\mathcal D$ 上有短支撑的超滤子，满足
$$
                   A\in U^y\quad\Longleftrightarrow\quad
                   T(A)\in\widehat U^y.
$$
取 $N=E_s$。在 $\mathcal D$ 上定义
$$
       I\in W_\infty\quad\Longleftrightarrow\quad
                \{y<C:I\in\widehat U^y\}\in N.
$$
这是 $\kappa$ 完备超滤子，因为每个 $\widehat U^y$ 是 $\kappa$ 完备超滤子的推前且 $N$ 为 $C$ 完备。这里不把外层的 $C$ 完备性直接写成整个极限的 $C$ 完备性。

## 2　相同的源判断，两种不同的提升

对任意 $A\subseteq M$，
$$
             T(A)\in W_\infty
 \iff j(A)\cap C\in N\iff s\in j(A)\iff A\in U^s . \tag{1}
$$
中间使用允许测试 $j(A)\cap C$。尽管如此，$W_\infty$ 没有短支撑，事实上
$$
 \boxed{\quad I\in W_\infty,\ t=|I|
       \quad\Longrightarrow\quad
        j(t)\ge Q,\qquad
        t\ge
        \begin{cases}
        M,&Q<j(M),\\
        C,&Q=j(C).
        \end{cases} \quad} \tag{2}
$$

$\mathcal D$ 可良序，故 $t$ 是良序基数。固定一份双射 $e:t\to I$。记 $\widetilde E_y$ 是 $E_y$ 从 $C$ 延长到 $j(M)$ 的测度。对给定的一个 $y$ 及一份分解 $\pi,\vec D,u=j(\pi)(y),W$，
$$
 I\in\widehat U^y\ \Longleftrightarrow\
           \{i:D_i\in I\}\in W\
 \Longleftrightarrow\ j(\vec D)(u)\in j(I)\
 \Longleftrightarrow\ \widetilde E_y\in j(I). \tag{3}
$$
这只需对 $y\ge s$ 使用。$N$ 几乎处处均满足这一要求及 (3) 的最左项。按 $j(e)$ 反解 $\widetilde E_y$ 得唯一位置 $\xi_y<j(t)$。因 $\widetilde E_y$ 有序数输入表示，$\xi_y$ 也有该表示，即 $\xi_y\in\mathcal O$。

[闭无界集上的恒等秩](NormalTrace49.md)给出，在某个 $N$ 大集上 $q_{E_y}(\mathrm{id})=\epsilon(y)$，这些值两两不同。因此上述位置在一个序型为 $C$ 的集合上给出到 $\mathcal O\cap j(t)$ 的单射。按 $C$ 是初始序数，$p(j(t))\ge C$，故 $j(t)\ge Q$。若 $t<M$，则 $j(t)<M<Q$。若 $Q=j(C)$，由严格保序即得 $t\ge C$。证毕。

由 (1)、(2)，$W_\infty\ne\widehat U^s$，但两者对所有 $T(A)$ 的判断相同。前轮唯一性的**短支撑条件不可删除**。同一个结论适用于任何含全部闭无界集的 $C$ 完备超滤子取极限时的支撑下界，此时 (1) 未必针对 $U^s$。

## 3　用恒等秩作一个纯定义的投影

对 $D\in\mathcal D$，定义 $b(D)$ 为使 $D$ 集中于 $B(x)=|x|^+=b$ 的唯一 $b$，并要求 $b$ 是小于 $M$ 的正则可测后继基数，$D$ 集中于 $b$，且 $G=D\restriction b$ 为 $b$ 完备均匀超滤子。不合格时将全部数值统一补零。合格时置
$$
              d(D)=q_G(\mathrm{id}_b),\qquad
              \ell(D)=\operatorname{otp}(b^b/G).
$$
用分解的逐行纯转移，对 $y>z$，
$$
                 j(d)(\widetilde E_y)=a_y,\qquad
                 j(\ell)(\widetilde E_y)=Q . \tag{4}
$$
如需检查合格性，目标处 $E_y$ 集中于宽度 $C$，$C$ 正则可测且为后继，$C<j(M)$，$E_y$ 为 $C$ 完备均匀超滤子。于是由 (3) 和 (4) 对任一 $X$ 可直接按 $j(X)$ 计算推前。

**若 $Q=j(C)$**，有
$$
              \boxed{\quad d_*W_\infty=N,\qquad
                        \{D:\ell(D)=C\}\in W_\infty .\quad} \tag{5}
$$
第一式指 $d$ 在 $W_\infty$ 大集上小于 $C$，以零补齐为到 $C$ 的函数。确实，对 $N$ 几乎所有 $y$，$a_y=j(y)$，因而 $\{D:d(D)=y\}\in\widehat U^y$。按任一 $A\subseteq C$ 检验即得第一式。第二式从 $Q=j(C)$ 直接读回。

**若 $Q=r_b<j(M)$**，置 $h_\ell(D)=i$ 当 $\ell(D)=r_i$ 且 $i<\kappa$，否则填零。则
$$
                     (h_\ell)_*W_\infty=U_b . \tag{6}
$$
因为 $j(h_\ell)(\widetilde E_y)=b$ 在整个 $y>z$ 上成立，按 $A\subseteq\kappa$ 检验即可。对两栏以宽度下标代替 $h_\ell$ 均得到 $U_\beta$。这给出同一个超滤子的两个明确投影，但尚不能推得任意一个从另一个由函数读出。

## 4　只固定低种子，不选择投影表

对每个 $y>z$，所有合格分解的 $\mu=\eta_n$ 及 $u<\mu$ 构成非空的低序数对集，取字典序最小的一对。不选 $\pi,\vec D$。因为可能的对有至多 $\eta<C$ 个，$N$ 的 $C$ 完备性给一个 $N$ 大集 $Y$，其上这对值固定。于是
$$
                   W=\{X\subseteq\mu:u\in j(X)\}
$$
也固定。在 $Y$ 上的各份合格分解都有同一个外测度 $W$。

对于给定的序数 $\sigma\in\mathcal O$，若在这一固定位置有表示 $j(f)(u)=\sigma$，则所有这样的 $f$ 在指定共同域和值域内构成一个模 $W$ 等价类。每个 $y\in Y$ 处的宽度下标、完整商序型和投向 $z$ 的常秩（在[正规极限式 (5)](NormalTrace49.md)的大集上）各有这种唯一类。最后一项可在当前分解中用完整商秩的行乘积表示来检验，见下段。并未为每个 $y$ 选择代表。

对这最后一项，$z\in L_y^0$，固定本次的一张 $j(f)(y)=z$，由[行商公式 (1)](RowQuotient49.md)，$q_{E_y}$ 下对应函数的秩是 $j(r_f)(u)$。它正是 $t(y)$，因投向 $z$ 的允许函数秩唯一。因此在上述 $N$ 大集上可取**一份独立于 $y$ 的序数秩表**表示 $t_N$，理由是这些表属于同一模 $W$ 类，且只对这一类取一次代表。类似地可固定一份宽度表与完整商长表。在另一份分解中，允许将这些表的值域以同一宽界统一后比较。由转移知相符行集属于 $W$。这没有给出统一的行测度 $G_i$，更没有给出投影函数的共同选择。

**界限。** (5) 表明把 $N$ 的大集性质通过源端提升转移到 $W_\infty$ 是有内容的。反过来 $W_\infty$ 的每个成员在各行上给出的大集仍可随 $y$ 改变。$W_\infty$ 与 $\widehat U^s$ 在 (1) 的一致性不足以把 (5)、(6) 下传到后者。
