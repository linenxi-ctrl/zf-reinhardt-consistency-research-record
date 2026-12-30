# 第 49 轮　整张分量表在普通复合下的变换

2026-12-29　[方向 V、W、X、AE1、AF1](../work/49_directions.md) · [普通复合与公共闭点](CompositeClosure49.md) · [单个见证](ClubWitness49.md)

## 1　前提和目标

**完整目标的必要条件。** 使用 ZF、含 $j$ 分离替代、临界点和带集合参数的纯公式初等性，调用指定层、[支撑合并](ShortSupportLift.md)、[测度良序](MeasureCodes48.md)、[分量](CanonicalLift48.md)和上文的公共闭点判定。无 AC、DC、可数选择、序数族选择或商截面。所有取像都限定为纯公式，所需的 $J=j\restriction V_L$、$k=j(J)$ 及各限制图作为集合。$L$ 取足够高的固定极限高度，对本篇所有表、商序、良序和序同构都有余量。

令 $s<C=r_\beta<j(M)$，$\kappa<\beta<\kappa_1=j(\kappa)$。在 $C$ 上把 $E_y$ 于 $y<s$ 时约定为主超滤子，记整张表为 $\vec E$。用 $j^2=j\circ j$ 重做定义，记为 $\vec E^{(2)}$，对应公共闭集为 $D^{(2)}$，对应上界为 $Q^{(2)}$。由[支撑比较](CompositeClosure49.md)式 (4)，两者的首个缺口都是 $s$，右端都是 $C$。这里 $j^2$ 仍固定每个 $\eta_n,\eta,\delta$，其临界点仍为 $\kappa$，第 43 轮分解、单个见证及点判据的输入均保留。下文还给出不依赖重做分解的直接识别。

## 2　单点小支撑与整张表的取像

**引理 1。** 设 $X:C\to\mathrm{Ord}$ 的每个值都在 $\mathcal O$ 中。则每个 $v<C$ 满足
$$
                         k(X)(v)\in\mathcal O^{(2)}. \tag{1}
$$
涉及的序数界可在选 $L$ 时包括进去。

事实上 $\mathcal O_k\cap j(C)=j(s)>C$，故 $v$ 属于某个 $k(A)$，其中 $A\subseteq C$ 且 $|A|<\eta$。可取表示 $v$ 的一张 $k$ 源表，把越界值改为零，取其值域。$X\,''A$ 是小于 $\eta$ 大小的序数集。对一个足够大的序数 $B$，把这些值的原短支撑都限制在 $B$ 内，对 $X\,''A$ 的递增枚举用一次合并，得到 $H\subseteq B$，$|H|\le\eta$，$X\,''A\subseteq j(H)$。所以
$$
          k(X)(v)\in k(X\,''A)\subseteq k(j(H))=j^2(H).
$$
对 $H$ 的一份 $\eta$ 长枚举在该位置缩短，即得 (1)。这不是说 $X$ 或 $k(X)$ 自身有低参数表示。

**定理 2。**
$$
 \boxed{\quad \vec E^{(2)}=k(\vec E),\quad D^{(2)}=k(D_0),
       \quad Q^{(2)}=k(Q).\quad} \tag{2}
$$

先用 $M$ 上全部 $\delta$ 完备超滤子的一份良序 $W$。取像后，将 $C$ 上全部 $C$ 完备超滤子延长到 $j(M)$，按 $j(W)$ 无重复枚举为 $e:t\to\mathscr U$。它有序数输入表示，不要求 $t$ 小。定义 $X(y)$ 为 $E_y$ 在此表中的唯一位置。对每个 $y$，由 $E_y$ 的表示及唯一性有 $X(y)\in\mathcal O$。由 (1) 有 $k(X)(v)\in\mathcal O^{(2)}$。又 $k(e)$ 是用 $j^2(W),C$ 同样定义的良序枚举，故
$$
                      k(\vec E)(v)=k(e)(k(X)(v))
$$
有二次序数输入表示。

对每张 $T:V_{\eta_n}\to\mathcal P(M)$，有
$$
 \forall x<C\ \forall w\in V_{\eta_n}\quad
   j(T)(w)\cap C\in E_x\ \longleftrightarrow\ x\in j(T)(w) .
$$
用 $k$ 转移整句，$C$ 与 $V_{\eta_n}$ 不变，$j(T)$ 变为 $j^2(T)$。故 $k(\vec E)(v)$ 满足二次允许子集的点判据，且已证有二次序数输入表示。由二次单个见证的分离性，这就给出第一式。它也直接构造了一份满足二次点判据的分量表。再用“分量包含 $C$ 中每个闭无界集”这个纯集合条件，得到第二式。第三式可由
$$
 Q=\max_{y<C}\Lambda(E_y),\qquad
 Q^{(2)}=\max_{v<C}\Lambda(E_v^{(2)})
$$
得出。第一项由[公共闭集有界](CompositeClosure49.md)及[尾段公式](QuotientEdge49.md)给出。第二项只需 $k(D_0)$ 有最大点，因此可用二次版本同一公式。由 $k(C)=C$ 和完整函数商的绝对性，两个最大值按 $k$ 对应。$\square$

**另一个核查。** 若 $y\in D_0$，则 $E_y\in\mathscr B$，有二次序数输入表示，且对所有二次允许测试也给出 $y$ 的点判据。故
$$
     k(\vec E)(y)=E_y^{(2)}=E_y,\qquad
     k(\vec E)(k(y))=k(E_y). \tag{3}
$$
两式左端的输入可以不同。若 $y\notin D_0$，第一式中的最后一个等号不自动成立。不能由 (2) 推断 $E_{k(y)}=k(E_y)$。

## 3　端点栏强制 $\beta$ 从临界点回读

**以下另假设 $Q=j(C)$。** 由[精确二分](CompositeClosure49.md)，$D_0$ 的递增枚举为 $\langle y_i:i\le\kappa_1\rangle$，$y_{\kappa_1}=z=\max D_0$。每个 $i<\kappa_1$ 都有 $k(y_i)=y_i$，且 $k(z)>z$。因为该枚举在非零极限处连续，
$$
            k(\vec y)(\kappa_1)=\sup_{i<\kappa_1}y_i=z.
$$
定义 $\vec F(i)=E_{y_i}$，$\ell(i)=\Lambda(F_i)$，$i<\kappa_1$。由 (3) 与商的纯定义，
$$
 \boxed{\quad k(\vec F)(\kappa_1)=E_z,\qquad
          k(\ell)(\kappa_1)=j(C).\quad} \tag{4}
$$
这里将 $\vec y$ 限制到 $\kappa_1$ 后取像，在位置 $\kappa_1$ 的值仍等于长枚举取像在该位置的值。不能用 $k(y_{\kappa_1})$ 替换它。

每个 $i<\kappa_1$ 有 $k(F_i)=F_i$，因为 (3) 在 $k(y_i)=y_i$ 时给出等式。又 $\ell(i)<Q=j(C)$，所以 $k(\ell(i))=\ell(i)$ 蕴含 $\ell(i)<j(M)$。令
$$
 U'=\{A\subseteq\kappa_1:\kappa_1\in k(A)\}=j(U_\kappa).
$$
右式由原种子定义对一张限制图取像。$U'$ 是 $\kappa_1$ 上正规非主 $\kappa_1$ 完备超滤子。由 (4)，对 $U'$ 几乎所有 $i$，$\ell(i)$ 是大于 $C$ 的正则基数。在这些位置写 $\ell(i)=r_{a(i)}$，$\beta<a(i)<\kappa_1$，其余位置补零。由严格列举，
$$
                   k(a)(\kappa_1)=j(\beta).
$$
将 $K_\kappa=\{j(f)(\kappa):f:\kappa\to\kappa\}$ 的集合表达取像，得到 $j(K_\kappa)=\{k(g)(\kappa_1):g:\kappa_1\to\kappa_1\}$。故
$$
 \boxed{\quad Q=j(C)\quad\Longrightarrow\quad
            \beta\in K_\kappa,\quad K_\beta=K_\kappa.\quad} \tag{5}
$$
后一等式用[第 48 轮回读](SeedRecovery48.md)的 $\kappa\in K_\beta$ 和复合封闭。若 $f,g:\kappa\to\kappa$ 分别满足 $j(f)(\kappa)=\beta$ 和 $j(g)(\beta)=\kappa$，则
$$
 f_*U_\kappa=U_\beta,\quad g_*U_\beta=U_\kappa,\quad
 g\circ f=_{U_\kappa}\mathrm{id},\quad f\circ g=_{U_\beta}\mathrm{id}.
$$
在适当的大集上二者互逆。双向投影不保证 $U_\beta$ 正规，因投影未要求保留退缩条件。

**宽度的额外限制。** $j(\beta)>\kappa_1$，故 $a(i)>i$ 在 $U'$ 大集成立。对 $U'$ 几乎所有 $i$，$i$ 又是无限正则基数，在 $D_0$ 中 $y_i$ 为前部的极限，$\operatorname{cf}(y_i)=i$。于是 $F_i$ 是包含全部闭无界集、集中在共尾度 $i$ 上且完整商序型为 $r_{a(i)}$ 的 $C$ 完备测度。这批商序型在 $j(M)$ 内共尾。正则性的集中可由 $k$ 在 $\kappa_1$ 处直接检验，不使用额外的正规测度选择。

## 4　最大点传回源行

仍假设 $Q=j(C)$。对 $z$ 本身取一份原始分解。$E_z$ 含全部闭无界集，集中在共尾度 $\kappa_1=j(\kappa)$，$\Lambda(E_z)=j(C)$。与[单边固定比较 §5](FixedComparison49.md)同样读回，但这次用 $z$ 代替尾段上被 $k$ 固定的点。得到在 $M$ 内无界多个可测后继基数 $b=r_a$，各自有 $b$ 完备均匀超滤子 $G$ 满足
$$
  G\text{ 含全部闭无界集},\qquad S_\kappa^b\in G,\qquad
  \Lambda_b(G)=\operatorname{otp}(b^b/G)=C . \tag{6}
$$
底集宽度共尾是因为 $j(\vec b)(u)=C>M$，而 $j\,''M\subseteq M$。初等性只对单张源表在同一个 $u$ 处读回。$G$ 不含 $j$ 的固定点集，因为 $j$ 移动 $\kappa$，不能固定共尾度为 $\kappa$ 的点。这与早先从另一个点得到的非闭无界测度是两种结论。

**尚未排除。** (5) 并非一个无条件矛盾。例如从定义总有 $\kappa+1\in K_\kappa$，仅凭 $\beta>\kappa$ 无法否定 $\beta\in K_\kappa$。式 (6) 也没有给出 $C$ 个实际函数代表。
