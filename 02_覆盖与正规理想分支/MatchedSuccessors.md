# 固定下一超滤子，再匹配全部有界截段

[不分共尾度的计数](CofinalityMerge.md) · [第十轮的原子消去](AtomOracle.md) · [项目索引](../README.md)

在[第九轮原子情形](TraceAtoms.md)，固定 HOD 正规测度 $U$、相应原子 $T$ 和序数可定义正族 $\mathcal E\subseteq\mathcal D_T$。这里正族指不能被 $h$ 输入的统一规则在每条序列上反复命中的族。写 $s=(n,u)$，$y\in I$，$\alpha<\chi$，$\tau=(2^h)^{\mathrm{HOD}}<\chi$。固定一项事先指定的序数可定义检验 $\psi(t,\mathfrak w)$，其中 $t\in V_h$，$\mathfrak w$ 是一份实现整条序列的见证。可用有限标签合并多项检验，并加入永真要求。

## 1　把下一超滤子放在检验量词之前

令
$$
W_{u,y}=\{W\in\mathcal W_h:\rho_h(l_*W)=u,\ \rho_h(r_*W)=y\}.
$$
对 $W\in W_{u,y}$ 定义
$$
T_{s,y,\alpha}(W)=\{t\in V_h:\exists\mathfrak w\
[\,v_{\mathfrak w}\in\mathcal E,\ A(v_{\mathfrak w})=\alpha,\
s_n=s,\ E_{n+1}=W,\ \psi(t,\mathfrak w)\,]\}.
$$
若这个记录非空，就有完整见证，父项由 $D=l_*W$ 唯一确定。令
$$
\mathcal R_{s,y,\alpha}=\{(l_*W,T_{s,y,\alpha}(W)):W\in W_{u,y}\}.
$$
允许不能实现的 $W$ 给出空记录，不会把它误当成真实后继。与[第十轮定理 AZ](BoundedProfiles.md)不同，比较两张表时，要求匹配的是一个给定 $W$ 的全部答案，而非把所有同右秩的 $W$ 的答案取并。

固定 $s,\alpha$，按 $y$ 应用定理 BB，可知不同 $\mathcal R_{s,y,\alpha}$ 的最小代表在 HOD 内至多有 $\tau$ 个。下面还要固定 $s,y$ 改变 $\alpha$，使同一个 $W$ 本身在改变极限时保持可用。

## 2　对每个右秩，先让每个下一超滤子的记录稳定

固定 $s,y$。考虑
$$
P_{s,y}(\alpha)=\{(W,t):W\in W_{u,y},\ t\in T_{s,y,\alpha}(W)\}
\subseteq W_{u,y}\times V_h .
$$
[第十轮有界表计数 §1](BoundedProfiles.md)对 $W_{u,y}$ 同样成立，因为证明只需 $\Theta(\mathcal P(W_{u,y}))<\delta$，这由[定理 BB 的准备引理](CofinalityMerge.md)的逐点固定法给出。故按 $\alpha$ 分组后最小代表在 HOD 内至多有 $\tau$ 个。由 $\chi$ 完备性，可取唯一的共同表 $P^*_{s,y}$，使
$$
K_{s,y}=\{\beta<\chi:P_{s,y}(\beta)=P^*_{s,y}\}\in U .
$$
标签以序数编码，因而只对 HOD 中的集合使用 $U$。记 $T^*_{s,y}(W)$ 为共同表的第 $W$ 行，令
$$
\mathcal R^*_{s,y}=\{(l_*W,T^*_{s,y}(W)):W\in W_{u,y}\}.
$$
整族由 $s,y$ 和既定序数参数统一定义。对 $\beta\in K_{s,y}$，每个 $W$ 的整行均不随 $\beta$ 改变。共同表本身的元素不必在 HOD 中。

## 3　再次按右秩分组

固定 $s$，以 $\mathcal R^*_{s,y}$ 的相等关系划分 $I$，记 $y$ 的类为 $L_s(y)$。由定理 BB，类数在 HOD 中至多为 $\tau$，无须假设 $\operatorname{cf}^V h\ge\delta$。在 HOD 中把所有序型小于 $\chi$ 的类合并成 $B_s$，则 $\operatorname{otp}B_s<\chi$，因为 $\chi$ 正则且 $\tau<\chi$。

对每个位置 $\xi<\chi$，遍历各类在位置 $\xi$ 的取值 $z$，对相应 $K_{s,z}$ 取交。再对 $\xi$ 取对角交，得到 $K_s\in U$，满足
$$
\alpha\in K_s,\ \xi<\alpha,\ z=L_s(y)[\xi]
\quad\Longrightarrow\quad\alpha\in K_{s,z}.
$$
方括号表示递增枚举的位置。所有交集的索引及集合列均由序数参数一致定义，属于 HOD。

## 4　主定理

**定理 BC。** 删去一个小族后，对每条剩余真实序列 $v$，有无穷多个 $n$ 具有以下性质。记 $s=s_n(v), y=w_n(v), \alpha=A(v)$，则 $\operatorname{otp}L_s(y)\ge\chi$。对任一实现 $v$ 的见证，设其父项为 $D=E_n$，下一项为 $W=E_{n+1}$。对每个 $z\in L_s(y)$ 都有一个 $W'\in W_{u,z}$ 满足
$$
\boxed{\quad
l_*W'=D,\qquad
\forall\beta\in K_{s,z}\quad T_{s,z,\beta}(W')=T_{s,y,\alpha}(W).
\quad} \tag{BC}
$$
当 $z=L_s(y)[\xi]$ 且 $\xi<\alpha$ 时，$\alpha$ 本身属于 $K_{s,z}$。$W'$ 可以依赖 $W,z$，无须同时选取所有 $W'$。

**证明。** 按[引理 AR](AtomOracle.md)，删去一个小族，使剩余每条序列在每一步都满足
$$
\alpha\in K_s\cap K_{s,y},\qquad\operatorname{otp}B_s<\alpha .
$$
这里 $s$ 当步可列出，$(s,y)$ 下一步可列出，超过已知序型的尾段为测度一集。同时保留 $\alpha>h$ 且在 HOD 内正则的序列。若从某步起实际右秩都在 $B_s$ 中，则从那一步起在 HOD 中造树，仅在 $\operatorname{otp}B_s<\alpha$ 的节点处延伸，遍历 $B_s$ 再用[第五轮定理 J](../01_主线/FixedRanks.md)列出所有完整后继秩。树在 HOD 中大小小于 $\alpha$，所得各边对应的实际命中下标中小于 $\alpha$ 的部分有共同严格上界，违反真实命中下标在 $\alpha$ 中共尾。细节与[定理 AW](AtomBranches.md)相同。故无穷多步的实际类都有序型至少 $\chi$。

在任一这样的步骤，因 $\alpha\in K_{s,y}$，有 $T_{s,y,\alpha}(W)=T^*_{s,y}(W)$。类内的 $\mathcal R^*$ 相等，故存在 $W'$，其父项为 $D$，且 $T^*_{s,z}(W')=T^*_{s,y}(W)$。沿 $K_{s,z}$ 展开即得 (BC)。原记录含有永真要求，所以每个对应极限都有真实完整见证，且在原族 $\mathcal E$ 内。最后用 $K_s$ 给出前 $\alpha$ 项的断言。证毕。

## 5　对两张嵌入得到的量词次序

令 $t$ 指定原图 $d,e$ 在 $V_\xi$ 上的两张限制，$\xi<h$。它们把 $V_\xi$ 映入某个 $V_{\xi'}$，$\xi'<h$，所以可在 $V_h$ 内编码。对 (BC) 所给的 $W'$，有
$$
\forall\beta\in K_{s,z}\ \forall\xi<h\ \exists\mathfrak w'\quad
\begin{cases}
v_{\mathfrak w'}\in\mathcal E,\quad A(v_{\mathfrak w'})=\beta,\\
E'_{n+1}=W',\quad E_n'=D,\quad w_n'=z,\\
d'\restriction V_\xi=d\restriction V_\xi,\quad
e'\restriction V_\xi=e\restriction V_\xi .
\end{cases}
$$
同一个 $W'$ 跨越所有这些极限和截段。特别是前 $\alpha$ 个候选可取 $\beta=\alpha$，因而保留实际极限、全部旧超滤子和同一个新的下一超滤子。这解决了[上一轮第 7 节](BoundedProfiles.md)中需要额外共尾度假设的合并目标，但须使用本轮重新分出的候选类。没有证明对上轮每一个旧候选都成立。

尚不能把 $\exists\mathfrak w'$ 移到 $\forall\xi<h$ 之前。一个实际极限固定后，各个截段都能实现同一个 $W'$，未证明整张 $V_h$ 限制有一次共同延伸。

## 6　无需测度的局部版本

设 $\alpha>\tau$ 在 HOD 中正则，是某条序列的真实极限。只按第 1 节的实际表 $\mathcal R_{s,y,\alpha}$ 分组。给定 $s$，类数至多 $\tau$，故所有序型小于 $\alpha$ 的类之并在 HOD 中大小小于 $\alpha$。对任一具有此极限的真实序列，重复短表树的证明，必有无穷多步落在长度至少 $\alpha$ 的类里。类内实际表相同，故可在 $\beta=\alpha$ 下固定一个 $W'$ 匹配全部有界截段。此处不需删去小族，不要求原子，也不要求 $\operatorname{cf}^V h\ge\delta$。代价是候选类依赖 $\alpha$，没有跨极限的共同 $W'$ 结论。

