# ReinhardtStudy 策略核查 · 真实右超滤子固定性的边界闭合

本备忘继续 [真实右超滤子的固定性](Reinhardt-real-tests.md) 与 [右秩函数](D:/SHU/ReinhardtStudy/01_主线/RightMap.md) 的纸面核查。没有写 Lean，没有修改主线证明文件。

## 1　已有秩界

写
$$
Y=\mathcal P(h),\qquad H=H(h)=\operatorname{ran}\rho_h,\qquad
\Gamma_h=\min\{\gamma:\text{不存在序数可定义的 }F:Y\rightharpoonup\gamma
\text{ 满射}\}.
$$
所有序数参数都允许。对每个 $\alpha<H$，用秩为 $\alpha$ 的全部超滤子、函数商位置以及 $h$ 的子集编码，可构造统一的序数可定义部分满射
$$
\pi_\alpha:Y\rightharpoonup\alpha .
$$
因此
$$
H\le\Gamma_h.
$$
同一构造也给出低底集函数商的统一界 $\Xi<\Gamma_h$。

若两张高测试 $p,r$ 在整个 $V_h$ 上相同，且对某个真实右种子 $D_x$ 有
$$
r(D_x)=D_x,\qquad p(D_x)\ne D_x,
$$
令 $y=\rho_h(D_x)$，则公共低作用恢复所有秩初段。首次分歧之后的像没有交点，并且
$$
\sup_{n<\omega}(p\circ r)^n(y)=H. \tag{1}
$$
同一秩编码论证排除 $H<\Gamma_h$，所以这种分歧必满足
$$
H=\Gamma_h. \tag{2}
$$

## 2　把所有真实种子放进一个纯 OD 集合

定义 $\mathscr U$ 为所有下列种子超滤子的集合
$$
\mathscr U=
\left\{
U_z^e:
\begin{array}{l}
e:V_\tau\to V_\tau\text{ 为合格自嵌入},\ h<\tau,\ z<e(h),\\
U_z^e=\{A\subseteq h:z\in e(A)\}\in\mathcal W_h^\infty
\end{array}
\right\}.
$$
这里不要求给出第二张图，也不要求 $z$ 来自 $d(x)$。合格图、商良序性和比较秩都由纯集合语言表达，参数只有序数 $h,\delta$ 及固定的秩余量。因此 $\mathscr U$ 是序数可定义集合。

把局部测试提升到共同源域后，所有由有限复合得到的真实种子都属于 $\mathscr U$。特别是若发生第 1 节的分歧，则
$$
Q_*=\{\rho_h(D):D\in\mathscr U\}
$$
在 $H$ 中共尾，因为式 (1) 的每个 $(p\circ r)^n(D_x)$ 都是同类真实种子。

## 3　编码障碍的复核

原先尝试令 $\mathscr U$ 为所有真实种子超滤子，并把一对 $(D,f)$ 编码成 $Y=\mathcal P(h)$ 的一个元素。这个步骤不成立。超滤子 $D$ 是 $\mathcal P(h)$ 的子集，而 $Y$ 的元素只是 $h$ 的子集。一般不能把 $D$ 本身编码成一个 $Y$ 元素，也不能从 $\Gamma_h$ 直接得到
$$
Q_*=\{\rho_h(D):D\in\mathscr U\}\text{ 共尾}\Longrightarrow H<\Gamma_h.
$$
若改用 $\mathcal P(Y)$ 或 $V_{h+2}$ 作为输入域，就必须引入新的 Hartogs 界，现有的 $H\le\Gamma_h$ 不足以推出矛盾。

因此上一版关于“纯 OD 真实种子族自动排除共尾边界”的结论撤回。它不能用作主线引理。

## 4　仍然可靠的边界结论

若两张测试在整个 $V_h$ 上相同，且对真实右种子 $D_x$ 一张固定、一张移动，则公共低作用仍然给出
$$
H=\Gamma_h,\qquad \operatorname{cf}^{V}H=\omega,\qquad
\operatorname{cf}^{\mathrm{HOD}}H=H,
$$
以及首次分歧后的序数像无交和指数分叉。这个必要条件尚未被排除。

对任意局部段 $a<h$，仍有测试与固定 $D_x$ 的测试在 $V_a$ 上相同而移动 $D_x$。由于超滤子位于下一层 $V_{h+2}$，局部段无法直接拼成完整低限制。$h$ 为极限序数只保证嵌入从 $V_h$ 到 $V_{h+1}$ 的 canonical extension 唯一，不能保证从 $V_{h+1}$ 到 $V_{h+2}$ 唯一。这里正是当前两图框架的结构障碍。

## 5　下一试金石

应改查
$$
\mathscr U\subseteq\mathcal P(\mathcal P(h))
$$
是否在某个可由 $V_{h+1}$ 编码的子族上有统一代码。若能给真实种子族一个来自 $V_{h+1}$ 的统一代码，且该代码与商位置一起覆盖 $H$, 就能把完整低限制分歧压回现有的 $\Gamma_h$。若不能，需证明这种代码缺失正是局部分歧树没有分支的原因。

当前没有得到 $\mathsf{ZF}(j)$ 的总反证。

## 6　完整低限制分歧会把 HOD 秩值推到最高端

这里把上一节的 $\Xi$ 判据和分歧分支已有的 HOD 共尾结论合在一起。设
$$
M=\mathrm{HOD},\qquad P=I\cap\rho_h[\mathcal W^\infty],
\qquad \mu=|P|^M .
$$
在完整 $V_h$ 限制下发生固定/移动分歧时，已有必要条件给出
$$
\operatorname{cf}^M(H)=H,
$$
而真实种子秩在 $H$ 中共尾，所以 $P$ 是 $M$ 中 $H$ 的共尾子集。于是 $H$
是 $M$ 的正规基数，且
$$
H\le |P|^M\le |H|^M=H,
\qquad\text{故}\qquad \boxed{\mu=H}. 
$$

另一方面，第 5 节的低支撑判据说明任何完整限制分歧都要满足
$$
\rho_h(D)\ge\Xi,
\qquad (h^+)^V\le\Xi\le H.
$$
由于 $\rho_h(D)<H$，分歧分支必然满足
$$
\boxed{\Xi<H=\mu}.
$$
这有两个作用。第一，原先试图证明 $\mu\le\Xi$ 的路线在真正的分歧分支上不可能成立。第二，若能独立证明 $\Xi=H$，就会立即排除完整 $V_h$ 分歧。因而当前最小全局检验已经收缩为
$$
\text{是否所有 }\mathcal W^\infty\text{ 的高秩都可由某个底 }\alpha<h\text{ 的商位置逼近。}
$$
这正是“低支撑覆盖”命题。现有材料没有它，且没有选择公理时不能把任意 $h$ 上函数的每个区间限制编码成 $h$ 以下的序数。

## 7　过滤代数形式的奇层障碍

设两张同域高测试满足
$$
p\restriction V_h=r\restriction V_h=t,
\qquad r(D)=D,
\qquad p(D)\ne D,
$$
其中 $D$ 是真实右种子或任意满足比较秩条件的 $h$ 上超滤子。定义
$$
\mathcal A_n=\{p^n(f)(v):f:V_h\to\mathcal P(h),\ v\in V_h\}.
$$
把函数图写成 $V_h$ 的子集可知每个 $\mathcal A_n$ 只由公共低限制 $t$ 决定，且
$$
\mathcal P(h)=\mathcal A_0\supseteq\mathcal A_1\supseteq\mathcal A_2\supseteq\cdots .
$$
令 $F=\{\xi<h:t(\xi)=\xi\}$，$D_i=p^i(D)$。一旦 $p(D)\ne D$，就有
$$
F_j=p^j(F)\in D_i\ \Longleftrightarrow\ i\le j,
$$
从而
$$
F_j\in\mathcal A_j\setminus\mathcal A_{j+1}.
$$
因此完整低限制分歧产生一个严格下降的布尔代数过滤
$$
\mathcal A_0\supsetneq\mathcal A_1\supsetneq\mathcal A_2\supsetneq\cdots .
$$
要把它变成矛盾，必须再证明交集 $\bigcap_n\mathcal A_n$ 已经控制真实超滤子，或证明真实 $D$ 的秩低于 $\Xi$。前者需要把 $D\in\mathcal P(\mathcal P(h))$ 降到 $\mathcal P(h)$ 的代码，后者正是第 6 节的低支撑覆盖。两者都不是两图局部解码能够提供的内容。

## 8　为什么尾固定不能自动升级成整张限制固定

尾列论证只给出逐对象的最终固定。它不能把一列限制图作为一个集合同时固定。设全局尾列中的高图为 $Q_i$，取任意 $a>\delta$，并写
$$
s_a=\langle Q_i\restriction V_a:i<\omega\rangle .
$$
对充分大的 $m$，$Q_m(a)=a$，且 $c_m=\operatorname{crit}(Q_m)<a$。若同时有
$$
Q_m(s_a)=s_a,
$$
则因 $m<\operatorname{crit}(Q_m)$，评价 $s_a(m)$ 得到
$$
Q_m(Q_m\restriction V_a)=Q_m\restriction V_a.
$$
限制图的临界点 $c_m$ 是它的唯一可定义临界点，故初等性推出 $Q_m(c_m)=c_m$，这与 $c_m=\operatorname{crit}(Q_m)$ 矛盾。于是对每个 $a>\delta$，尾列的整张 $V_a$ 限制都不能被充分晚的同一项统一固定。

这给出了局部框架的精确障碍。每个固定对象都可以在尾部稳定，然而把所有对象打包成一条限制序列会重新暴露当前图的临界点。因而不能用“逐点最终固定”替换“整层对象最终固定”，也不能靠继续增加有限测试层数闭合分歧。

## 9　低支撑覆盖真正要求的对象级表示

对高度递归给出的分层 $g:h\to\chi$ 和外层正规测度 $U$，若某个真实种子 $D_x$ 能写成沿 $U$ 的求和，且内层商对所有 $<h$ 的序数都良序，则已有构造给出一个与 $x$ 无关的界
$$
\Phi(x)<\Lambda<\operatorname{otp}(h^\chi/U)\le\Xi.
$$
因此“所有真实种子都有这种分解”会直接排除完整 $V_h$ 分歧。

但这项分解并不是单纯的集合分割。取另一张同低限制图 $d_0$，令
$$
J^*=d_0(\langle J_\eta:\eta<\chi\rangle)(\chi).
$$
分解等价于存在一个 $J^*$ 上的超滤子 $W^*$ 及函数 $w:\chi\to V_h$，使
$$
W^*=d_0(w)(\chi),
\qquad
A\in D_x\ \Longleftrightarrow\ d_0(A)\cap J^*\in W^*.
$$
右种子在目标层自然给出的是集中于 $d(x)$ 的主超滤子。把它降成上述形式，正需要把 $d(x)$ 表示成一个由 $\chi$ 个 $V_h$ 数据在新坐标 $\chi$ 处取值的对象。现有高源空隙构造只排除了较低秩函数和有限参数的表示，尚未排除全部 $d_0(w)(\chi)$，但它已精确指出了低支撑覆盖的缺失环节。

所以 $\Xi=H$ 的唯一现实推进方式，是先证明一个超越局部解码的种子表示定理；若该表示定理失败，失败见证本身就是奇层 $V_{h+2}$ 的高秩尾，而不是第 19--27 轮局部不等式可以消除的误差。



## 10　全局根族与支配函数试金石

有一条完全脱离两图的全局检验。取正则固定点
$$
\lambda<\delta,\qquad j(\delta)=\delta,
$$
记 $j_\delta=j\restriction V_\delta$。对任意集合
$$
X\subseteq\mathcal E_\delta,
$$
若
$$
j_\delta\in j(X),
\qquad
\forall\xi<\delta\;\sup\{k(\xi):k\in X\}<\delta,
$$
定义 $f(\xi)=\sup\{k(\xi):k\in X\}$。则 $f:\delta\to\delta$，而 $j(f)$ 位于 $j$ 的值域中，并逐点压住 $j\restriction\delta$，从而触发 eventually-dominating contradiction。这个条件正是 $(j,\delta)$-smallness。

根运算提供了最自然的候选族。令
$$
R(k)=\{\ell:\ell[\ell]=k\},
\qquad
A(k)=\text{从 }k\text{ 出发对平方与取根闭包的最小集合}.
$$
已有全局结论给出
$$
j(A(j_\delta))=A(j_\delta),
$$
但同时存在某个 $\alpha<\delta$，使得 $\{k(\alpha):k\in A(j_\delta)\}$ 在 $\delta$ 中共尾。因此完整根闭包绝不可能是 small。

把它压缩成可选的子族也有两个硬失败点。

1. 有限或可数的迭代轨道虽然可以显式定义，但对其轨道集合取 $j$ 后得到的通常是后继轨道尾，未必含有起点 $j_\delta$。这里的困难是控制整个像集 $j(X)$ 的结构，不能简化成逐元素寻找原像。
2. 以临界点、最小秩或最小编码挑根需要对根族作选择。ZF(j) 没有给出根族的良序，且同一临界点不能唯一确定根。即便选出某个子族，也没有理由保证 $j_\delta\in j(X)$ 仍然成立。

因此一轮内的最小试金石是：
$$
\boxed{\text{是否存在可定义 }X\subseteq\mathcal E_\delta\text{，满足 }j_\delta\in j(X)\text{ 且逐点有界？}}
$$
若成立，立即与全局 eventually-dominating 定理冲突，给出真正的全局突破。若失败，失败不是局部估计不足，而是说明“从所有根中无选择地压出一个仍满足 $j_\delta\in j(X)$ 的低支撑族”本身就是缺失公理的精确形式。它与前面 $\Xi=H$ 所需的低支撑覆盖是同一障碍在 $V_\delta$ 上的全局化版本。

## 11　HOD 尾模型路线的闭合障碍

把有限轨道 $j_n\restriction V_\delta$ 编成序数参数，可以得到一列尾模型
$$
M_n=\operatorname{HOD}(A_n),
$$
其中 $A_{n+1}=j(A_n)$。这确实产生了下降的内模型链，但链尾只包含后继轨道项。Kunen 分割所需的闭包类来自实际的 $j\restriction V_\delta$，而不是来自它的像 $j(j\restriction V_\delta)=j_\delta[j_\delta]$。所以尾模型中缺少分割所需的第一项，无法把尾链直接转成矛盾。

这正是把 $j\restriction\mathrm{HOD}$ 当作 HOD 内部可用嵌入时出现的 amenability 问题。若能证明该限制在某个尾模型中可定义且可替换，Kunen 型分割会闭合；现有理论把它保留为无选择情形的已知开放边界。故 HOD 尾链只能作为诊断工具，不能当作已经完成的反证。

## 12　战略结论

第 19--27 轮的两图框架已经到达它能到达的边界。局部解码给出的是逐对象的逃逸和下界，而闭环需要一个可打包的低支撑族。全局根族试金石表明，缺失正是无选择压缩与像集控制，奇层 $V_{h+2}$ 障碍并非技术性漏项。

当前最值得继续的方向是先在某个正则固定 $\delta>\lambda$ 上尝试构造上述 small 族。除非找到新的无选择编码原理，否则应把“证明 $\Xi=H$”和“证明 HOD 尾嵌入可用”都视为同一类表示问题，不再投入有限局部测试的增量修补。



## 13　根提升族把失控坐标精确推到后继层

可以把第 10 节的试金石进一步具体化。假设有一个固定的极限基数 $\lambda<\eta$，令
$$
\delta=\eta^+,qquad j(\eta)=\eta,qquad j(\delta)=\delta,
$$
并假设 $\delta$ 正则。写
$$
 r=j\restriction V_\eta,\qquad R=R(r),\qquad
 X_\eta=\{K\in\mathcal E_\delta:K\restriction V_\eta\in R\}.
$$
由于
$$
 j(R)=R(j(r)),qquad r[r]=j(r),qquad r\in R(j(r)),
$$
所以由 $X_\eta$ 的定义直接得到
$$
 j\restriction V_\delta\in j(X_\eta).
$$
这给出了一个完全不需要枚举 $\mathcal E_\eta$ 的 canonical 候选族。

对每个 $\xi<\eta$，任意 $K\in X_\eta$ 都满足 $K(\xi)<\eta$，故
$$
\sup\{K(\xi):K\in X_\eta\}\leq\eta<\delta.
$$
因此这个候选族在所有低坐标上已经自动有界。若它在所有 $\xi<\delta$ 上都点态有界，就会成为 $(j,\delta)$-small 集合，与 eventually-dominating 无 small 定理冲突。于是必有某个
$$
\xi\in[\eta,\eta^+)
$$
满足
$$
\sup\{K(\xi):K\in X_\eta\}=\eta^+.
$$

所以根提升路线的真正失败位置不是 $V_\eta$ 内部，而是 $[\eta,\eta^+)$ 的序数编码层。这里的每个 $\xi$ 可视为 $\eta$ 上一个良序的代码，$K(\xi)$ 由 $K\restriction V_{\eta+1}$ 对该代码的作用决定。无选择情形无法把根在 $V_\eta$ 上的控制自动延伸到这些代码。这个结论把原先抽象的 odd-level barrier 变成了一个明确的 successor-coded obstruction。

相应的下一试金石是：在某个固定的 $\eta$ 上，直接证明或否定
$$
\exists\xi\in[\eta,\eta^+)\quad
\sup\{K(\xi):K\in X_\eta\}=\eta^+.
$$
若能在不调用 no-small 定理的情况下构造该 $\xi$，就得到一个独立的全局失控引理，并可反向解释两图框架为何永远只能控制 $V_\eta$ 而不能控制 $V_{\eta+1}$。若反而证明所有这些坐标均有界，就会直接产生 ZF(j) 的新反证，因此这条分支的逻辑风险和收益都已清楚标定。



## 14　有界序数图的尾移位检验

另一个全局尝试是只编码 $j$ 在一个固定序数上的作用。取 $j(\delta)=\delta$，令
$$
A_0=\operatorname{code}(j\restriction\delta),qquad
A_{n+1}=j(A_n),qquad
S=\langle A_n:n<\omega\rangle.
$$
把 $S$ 编成一个序数集参数 $B$。由于 $j$ 固定 $\omega$ 和 $\delta$，有
$$
 j(S)=\langle A_{n+1}:n<\omega\rangle,
$$
所以 $j(B)$ 是 $B$ 所编码序列的尾移位。直觉上，$L[B]$ 可能因此带有一个由 $A_0$ 给出、把 $B$ 移到其尾部的内部初等映射。

核对后发现这条路只把问题压缩了一层。$A_0$ 是 $\delta$ 上的序数图，因而它的秩正好达到 $\delta$。参数 $B$ 本身出现在 $V_{\delta+1}$，而 $L_\delta[B]$ 只能把 $B$ 当作外部谓词使用，不能把它作为模型内部的参数。若把模型升到包含 $B$ 的层级，就必须同时知道该映射对所有 $\delta$ 以上的序数参数如何作用；有限的 $A_0$ 图并不提供这部分数据。

更具体地说，实际 $j$ 确实给出
$$
 j:L_\delta[B]\longrightarrow L_\delta[j(B)],
$$
但把这个外部映射写成 $L[B]$ 内部可用的类，需要一条把 $j\restriction\delta$ 从尾移位序列一致延拓到全部序数的定理。这个延拓正是当前 HOD/amenability 缺口的有界版本。若能证明它，$L[B]$ 的 AC 会让 Kunen 分割闭合；若不能，失效点仍位于参数所在的下一层 $V_{\delta+1}$。

因此“把全局轨道编码成序数集”本身不会自动绕过奇层障碍。真正的最小检验是：是否存在某个固定点 $\delta$，使得上述尾移位在 $L[B]$ 中有一个对全部序数参数相容的延拓。当前没有这样的延拓引理，不能把尾模型路线升级为反证。


## 15　固定点上移引理与共尾打包障碍

根族可以作一个更强的参数化检验。仍令 $\delta=\eta^+$ 为正则固定点，
写 $r=j\restriction V_\eta$。对任意满足
$$
\eta\leq\alpha<\delta,\qquad j(\alpha)=\alpha,
$$
定义
$$
X_\alpha=\{K\in\mathcal E_\delta:
 K\restriction V_\eta\in R(r)\ \land\ K(\alpha)=\alpha\}.
$$
这是一个纯集合论定义的集合。因为
$$
j(R(r))=R(j(r)),\qquad r[r]=j(r),
$$
并且 $j\restriction V_\delta(\alpha)=\alpha$，有
$$
j\restriction V_\delta\in j(X_\alpha).
$$
所以每个 $X_\alpha$ 都满足小集检验的第一项。另一方面，对任意
$K\in X_\alpha$ 和 $\xi<\alpha$，序数上的严格单调性给出
$$
K(\xi)<K(\alpha)=\alpha.
$$
故 $X_\alpha$ 在全部 $\xi<\alpha$ 上已经统一有界。由 no-small 定理，必有某个
$$
\xi_\alpha\in[\alpha,\delta)
$$
满足
$$
\sup\{K(\xi_\alpha):K\in X_\alpha\}=\delta.
$$

这说明加入任意一个固定点约束并没有消除根族，而只会把失控坐标推到该固定点之上。若 $\delta$ 是固定点的极限点，这个结论对共尾多个 $\alpha$ 同时成立。要把它们合并成一个仍满足
$j\restriction V_\delta\in j(X)$ 的族，必须把一个在 $\delta$ 中共尾的固定点资料集作为参数打包。这样的资料集秩至少为 $\delta$，不再属于 $V_\delta$。

因此“逐个增加固定点测试”不可能在同一个正则层内闭合。它给出了奇层障碍的精确形式：每个 $V_\delta$ 内的有界参数包只控制一个初段，下一步失控必可被推到该参数包的秩边界。若要继续，必须找到一个不依赖共尾参数包的全局刚性对象，或改用超出 $V_\delta$ 的表示定理。


## 16　共尾固定点集的等价试金石

上移引理还给出一个更短的全局检验。假设存在集合
$$
C\subseteq\delta,qquad C\text{ 在 }\delta\text{ 中共尾},qquad
\forall\alpha\in C\;j(\alpha)=\alpha,qquad j(C)=C.
$$
定义
$$
X_C=\{K\in\mathcal E_\delta:
K\restriction V_\eta\in R(r)\ \land\ \forall\alpha\in C\;K(\alpha)=\alpha\}.
$$
由于 $j(C)=C$，和前节完全相同地有
$$
j\restriction V_\delta\in j(X_C).
$$
而对任意 $\xi<\delta$，可取 $\alpha\in C$ 使 $\xi<\alpha$，于是
$$
K(\xi)<K(\alpha)=\alpha<\delta
$$
对所有 $K\in X_C$ 成立。故 $X_C$ 是 $(j,\delta)$-small，立刻与 no-small 定理矛盾。

所以在正则固定层上，不存在这样的 $j$-不变共尾固定点集。自然的固定点集
$\operatorname{Fix}(j)\cap\delta$ 不能直接代入，因为把它作为一个集合施加 $j$ 后可能出现新的非固定“种子”；这正是 $j$ 对非满射集合的像集缺少可和性的具体表现。若共尾集能由长度小于临界点的序列给出，$j$ 会逐项作用而不产生新指标，但正则 $\delta>\kappa$ 不允许这种序列共尾。

这把根族试金石压缩为一个明确的二选一。要得到反证，需要构造上述 $C$，或者直接构造一个等价的、能在 $j$-像中保持共尾固定约束的刚性参数。若证明所有自然候选 $C$ 都会在 $j(C)$ 中产生非固定种子，则得到的是 amenability 障碍的具体见证，而非局部根族估计的缺口。


## 17　最自然的固定点闭包函数也在同一处失效

一个看似可行的补救是取
$$
F(\beta)=\sup_{n<\omega}j^n(\beta),
$$
然后用 $\operatorname{ran}F$ 作为 $C$。逐点看，$F(\beta)$ 确实是 $j$-固定点，且在固定的极限层下共尾。可是要证明 $j(F)=F$，必须把
$$
J_n=j^n\restriction\delta
$$
打包成一条序列，并使用
$$
j(J_n)=J_{n+1}.
$$
这个等式是假的。最简单的反例是
$$
j(J_0)=j(\operatorname{id}_\delta)=\operatorname{id}_\delta
\neq j\restriction\delta=J_1.
$$
一般只有
$$
j(J_n)(j^n(\beta))=j^{n+1}(\beta),
$$
而在 $j^n``\delta$ 之外的种子坐标，$j(J_n)$ 的值不由 $J_{n+1}$ 给出。因此 $j(F)$ 可能在这些新坐标加入非固定值，$\operatorname{ran}F$ 不能直接成为第 16 节所需的 $j$-不变固定点集。

这不是计算疏漏，而是同一个全局缺口的最小模型：逐点迭代 $j^n(\beta)$ 可以产生固定值，但把这些值作为一张集合函数打包后，$j$ 会在非值域坐标产生新的种子。任何试图由临界序列闭包直接构造 $C$ 的方案，都必须先解决这个集合级移位问题。


## 18　与平稳分割分支的精确接口

根族试金石还可以和早期的平稳分割路线接成一个条件性判据。设 $\rho$ 是 $j$-固定正则基数，并假设存在一个由固定序数定义的序列
$$
\vec S=\langle S_\xi\mid\xi<\rho\rangle
$$
把 $\operatorname{Cof}_\omega(\rho)$ 分成 $\rho$ 个在 $V$ 中平稳的两两不交集合。取任意固定点 $\Delta$ 高于该序列的秩，并令
$$
X=\{K\in\mathcal E_\Delta:
K\restriction V_\eta\in R(r),\ K(\vec S)=\vec S,\ \operatorname{crit}(K)<\rho\}.
$$
因为 $\vec S$ 由固定序数定义，$j(\vec S)=\vec S$。于是
$$
j\restriction V_\Delta\in j(X).
$$

但 $X$ 实际为空。若 $K\in X$，则 $K(\rho)=\rho$，且 $C_K=\{\beta<\rho:K``\beta\subseteq\beta\}$ 是闭无界集。令 $c=\operatorname{crit}(K)<\rho$。平稳性给出 $\beta\in S_c\cap C_K$。由于 $\operatorname{cf}(\beta)=\omega$，$K``\beta\subseteq\beta$ 蕴涵 $K(\beta)=\beta$。另一方面，$K(\vec S)=\vec S$ 给出
$$
K(S_c)=S_{K(c)},
$$
故 $\beta\in S_{K(c)}$，与 $S_c\cap S_{K(c)}=\varnothing$ 矛盾。

所以只要能在某个 $j$-固定正则层得到这种**固定序数定义的 $V$-平稳分割**，就不需要再做根族压缩，直接得到矛盾。当前分支的真正缺口因此被重新标定为：HOD 中的平稳分割未必在 $V$ 中平稳，测度原子情形正是阻止这一升级的地方。这个接口没有关闭主问题，但说明根族路线与早期分支并非两种独立障碍，它们都在要求把 HOD 的规范资料提升成对 $V$-平稳性的可用资料。



