# 第 46 轮　临界点函数商与正规测度大集

2026-12-29　｜　\(\chi_\kappa\) 判定、补充推导复核和停止评估

**工作范围。** 本文只研究
$$
P=\prod_{\alpha<\kappa}r_\alpha,\qquad
U_b=\{X\subseteq\kappa:b\in j(X)\},\qquad
\chi_b=\operatorname{otp}(P/U_b).
$$
记 \(R=r_\kappa\)，\(s\) 为 \(M\) 上首个无短支撑索引，\(C=r_\beta\) 为严格超过 \(s\) 的首个正则基数。严格遵循项目的 \(\mathsf{ZF}(j)\) 约定。所有含 \(j\) 的集合形成仍用项目允许的分离和替代，涉及初等性的公式只含集合语言和集合参数。

**本轮结论。** 现有输入不能判定 \(\chi_\kappa<R\) 或 \(\chi_\kappa=R\)。已经得到一个新的、可审计的二分和必要条件。

* \(\chi_\kappa<R\) 当且仅当 \(\beta=\kappa\)。此时
  \[
  \theta=\operatorname{cf}(s)=\operatorname{cf}(\chi_\kappa)<M
  \]
  且存在 \(U_\kappa^j\)-大集 \(A\subseteq\kappa\)，其每个 \(\alpha\in A\) 都对应一个后继正则基数 \(r_\alpha\) 和一个集中于共尾度 \(\theta\) 的正规非主测度 \(E_\alpha\)。
* 这张表在 \(\kappa\) 处取像，给出 \(R\) 上的正规非主 \(R\)-完备超滤子 \(F\)，并且
  \[
  \{x<R:\operatorname{cf}(x)=\theta\}\in F.
  \]
  同时 \(R\) 是后继基数。这个结论本身在项目的无选择框架中没有矛盾。
* 若另外给出一张选择函数，为上述每个 \(x\) 选取一条长度 \(\theta\) 的共尾列，则正规性和 \(R\)-完备性会立即产生矛盾。项目输入没有提供这张选择函数。商序的良序性也没有提供它。

因此本轮达到了停止条件。没有把条件性的选择函数写入证明，也没有把 \(\chi_\kappa<R\) 误报为已经证明。

## 1　商序型的精确二分

第 45 轮已经证明
$$
\beta=\min\{b<j(\kappa):\chi_b<r_b\}.
$$
对 \(b<\beta\)，求值像 \(L_b\) 共尾于 \(r_b\)，所以 \(\chi_b=r_b\)。因此
$$
\boxed{\chi_\kappa<R\iff\beta=\kappa.}
\tag{46.1}
$$

如果 \(\chi_\kappa=R\)，则 \(\beta>\kappa\)，因为 \(\kappa\) 不是严格下降下标。不能由 \(\beta>\kappa\) 单独推出 \(\operatorname{cf}(s)\ge M\)。如果 \(\beta=\kappa\)，第 45 轮的共尾度结论给出
$$
\theta:=\operatorname{cf}(s)=\operatorname{cf}(\chi_\kappa).
$$
第 45 轮纤维分解的两种情况中，\(\theta\ge M\) 只能写成 \(r_\gamma\) 且 \(\kappa\le\gamma<\beta\)。在 \(\beta=\kappa\) 时这种 \(\gamma\) 不存在，故
$$
\boxed{\beta=\kappa\Longrightarrow \delta\le\theta<M.}
\tag{46.2}
$$

这里没有使用一般超滤子的正规性。只使用了已经证明的商序判据和纤维共尾度读数。

## 2　临界点超滤子本身的正规性

先独立核查 \(U_\kappa^j\) 的性质。它是
$$
U_\kappa^j=\{X\subseteq\kappa:\kappa\in j(X)\}.
$$

它的 \(\kappa\)-完备性来自对长度小于 \(\kappa\) 的已给交列取像，\(\kappa\) 以下的序数逐点固定。它的正规性可以直接验证。若 \(B\in U_\kappa^j\)，且 \(f:\kappa\to\kappa\) 满足
$$
\forall\alpha\in B\quad f(\alpha)<\alpha,
$$
则
$$
j(f)(\kappa)<\kappa.
$$
令 \(\gamma=j(f)(\kappa)\)。由定义，\(\kappa\in j(\{\alpha\in B:f(\alpha)=\gamma\})\)，所以
$$
\{\alpha\in B:f(\alpha)=\gamma\}\in U_\kappa^j.
$$
这只对临界点导出的这个超滤子成立，不能推广成“任意超滤子正规”。

同样，\(U_\kappa^j\) 含所有闭无界集。若 \(D\subseteq\kappa\) 闭无界，则 \(j(D)\) 包含 \(j\,''D\)，由闭性包含 \(\kappa\)。这一步只用原来的 \(j\) 和序数闭性。

## 3　复核第 45 轮的正规测度大集补充

以下假设 \(\chi_\kappa<R\)，也就是 \(\beta=\kappa\)。

### 3.1　先得到共同共尾度

第 45 轮的纤维分解给出一个 \(W\)-大集 \(I\subseteq\mu\)，在其上同时有

* \(c_i=r_{a(i)}\)，其中 \(a(i)<\kappa\)；
* \(c_i\) 是后继基数；
* \(E_i=D_i\restriction c_i\) 是 \(c_i\) 上的正规非主 \(c_i\)-完备测度；
* \(E_i\) 集中于 \(\operatorname{cf}(x)=\theta\)，其中 \(\theta\) 是同一个固定正则基数。

这里的“同一个”来自 \(\theta<M\)。在第 45 轮的记号中，\(\tau_i=\theta\) 在一个 \(W\)-大集上成立。对其余行令 \(a(i)=0\)，不把例外行当作有效行。

由
$$
a_*W=U_\kappa^j
$$
可知
$$
A_0=a\,''I\in U_\kappa^j.
$$
证明只用
$$
a^{-1}[a\,''I]\supseteq I
$$
和 \(W\) 的上闭性，不需要 \(a\) 在 \(I\) 上单射。

与闭无界的极限序数集及 \(\{\alpha:\theta<r_\alpha\}\) 相交，得到仍属于 \(U_\kappa^j\) 的集合 \(A\subseteq A_0\)。对每个 \(\alpha\in A\)，定义
$$
i_\alpha=\min\{i\in I:a(i)=\alpha\}.
$$
这是在已经良序的 \(\mu\) 中取最小元，不是对一族任意非空集合使用选择公理。令
$$
E_\alpha= D_{i_\alpha}\restriction r_\alpha\quad(\alpha\in A).
$$
在 \(A\) 外放入集中于 \(0\) 的主超滤子。于是得到一条总函数
$$
\vec E=\langle E_\alpha:\alpha<\kappa\rangle.
$$

对每个 \(\alpha\in A\)，有纯集合公式
$$
\Phi(\alpha,\vec r(\alpha),E_\alpha,\theta)
$$
表示“\(r_\alpha\) 是后继基数，\(E_\alpha\) 是 \(r_\alpha\) 上的正规非主完备测度，并且
\(\{x<r_\alpha:\operatorname{cf}(x)=\theta\}\in E_\alpha\)”。这里没有在公式中写入类符号 \(j\)。

### 3.2　在 \(\kappa\) 处取像

因为 \(A\in U_\kappa^j\)，有 \(\kappa\in j(A)\)。对上面的纯集合公式取像，得到
$$
F:=j(\vec E)(\kappa)
$$
是 \(R=j(\vec r)(\kappa)=r_\kappa\) 上的正规非主 \(R\)-完备超滤子，且
$$
\{x<R:\operatorname{cf}(x)=\theta\}\in F.
\tag{46.3}
$$
同样的转移还给出 \(R\) 是后继基数。

这一步的合法性有三个边界。

1. \(\vec E\) 是由最小行号和例外处的固定主超滤子组成的集合函数。
2. 转移的公式只谈 \(\vec E,\vec r,A,\theta\) 和超滤子性质，属于纯集合语言。
3. 不把 \(F\) 称作任意超滤子的性质。它的正规性来自源表在 \(A\) 上逐项具有正规性，再在 \(\kappa\) 处读出。

由非主性和 \(R\)-完备性，\(F\) 包含所有尾段。若 \(B\subseteq R\) 有界，补集含一个尾段，故 \(B\notin F\)。这只是后续审计的有界性事实。

## 4　共同共尾度为何尚未产生矛盾

### 4.1　有选择函数时的条件性矛盾

设额外给定一张集合函数
$$
\sigma:\{x<R:\operatorname{cf}(x)=\theta\}\longrightarrow{}^\theta R
$$
满足每个 \(\sigma(x)\) 都是严格递增且共尾于 \(x\) 的列。

对 \(\xi<\theta\)，在共尾度集合上定义
$$
f_\xi(x)=\sigma(x)(\xi).
$$
这是退缩函数，因为 \(f_\xi(x)<x\)。正规性给出 \(\gamma_\xi<R\)，使
$$
B_\xi=\{x<R:\operatorname{cf}(x)=\theta,\ f_\xi(x)=\gamma_\xi\}\in F.
$$
由于 \(\theta<R\)，\(F\) 的 \(R\)-完备性给出
$$
B=\bigcap_{\xi<\theta}B_\xi\in F.
$$
若 \(x,y\in B\)，则
\[
\forall\xi<\theta\quad \sigma(x)(\xi)=\gamma_\xi=\sigma(y)(\xi).
\]
两条共尾列相同，只能有 \(x=y\)。因此 \(B\) 至多含一个点，与 \(F\) 的非主性矛盾。

这个条件性证明没有使用 AC。它只使用了已经给出的单个选择函数 \(\sigma\)、正规性和完备性。缺少的是 \(\sigma\) 本身。

### 4.2　为什么项目输入没有给出 \(\sigma\)

对每个 \(x\) 的确有非空集合
$$
\mathcal C_x=\{c:\theta\to x:c\text{ 共尾于 }x\}.
$$
但是从所有 \(\mathcal C_x\ne\varnothing\) 形成一张 \(\sigma\) 正是一个新的选择函数问题。第 45 轮的命中表只处理由 \(V_\eta\) 的子集编码的低秩族，而
$$
\theta\ge\delta=\eta^+
$$
并且这些 \(\mathcal C_x\) 的成员具有随 \(x\) 上升的秩。现有命中引理没有覆盖这族。

把“存在所有共尾列的关系”作为一个大集合参数也没有解决问题。它不会自动给出该关系的截面。把相对 HOD 内部的选择公理用于这族还会改变共尾度的计算，内部可能看不到 \(V\) 中的那条共尾列，不能据此回传外部的 \(\sigma\)。

因此，不能把标准的“正规测度不集中于固定小共尾度”论证直接写入本项目。那一步若没有显式的选择函数，就是未经声明的选择原则。

## 5　商类命中机制仍然缺失

在 \(\beta=\kappa\) 的假设下，\(\theta=\operatorname{cf}(\chi_\kappa)<M\)。若有实际函数列
$$
\langle f_\xi:\xi<\theta\rangle\subseteq P
$$
使 \([f_\xi]_{U_\kappa^j}\) 在商序中严格递增且共尾，则在 \(r_\alpha>\theta\) 的尾段定义
$$
g(\alpha)=\sup_{\xi<\theta}(f_\xi(\alpha)+1)
$$
得到 \(g\in P\)，并且 \([g]\) 严格超过整列。这与共尾性矛盾。这个反证只对**已经给出的实际代表函数列**成立。

商的秩同构确实给出一列商类
$$
\langle Q_\xi:\xi<\theta\rangle,
$$
但没有给出 \(f_\xi\in Q_\xi\)。从
$$
P\twoheadrightarrow P/U_\kappa^j
$$
到一条截面的提升，需要选择函数。函数商良序性不能取代这个截面。正规测度表 \(\vec E\) 也只给出端点测度和共同共尾度，没有把每个商类的纤维命中到 \(P\)。

这两个条件性反证各自都有明确前提，当前项目没有从 \(\mathsf{ZF}(j)\) 得到其中任何一个前提。

## 6　停止决定

本轮已完成以下核查。

* 第 45 轮独立复核报告中的临界点补充推导成立。
* 若 \(\chi_\kappa<R\)，则得到共同共尾度的正规测度大集及其临界点正规提升。
* 该提升不能在不加入选择函数的情况下推出矛盾。
* \(\chi_\kappa=R\) 仍只等价于 \(\beta>\kappa\)，没有从现有条件推出。

**停止条件已经满足。** 本轮没有判定 \(\beta=\kappa\) 或 \(\beta>\kappa\)，也没有得到不一致性证明。继续增加相同类型的必要条件不会改变这一状态。

下一轮若仍以不一致性为目标，必须先提供一个新的、选择无关的机制，至少完成以下一项。

1. 直接证明 \(\chi_\kappa<R\) 或 \(\chi_\kappa=R\)。
2. 从 \(\vec E\) 构造实际商类代表，而不是只构造商类。
3. 在不选择共尾列的前提下，从 \(F\) 和 \(\{x:\operatorname{cf}(x)=\theta\}\in F\) 导出矛盾。

在这三项之外继续细化同一必要条件没有新的停止点收益。第 46 轮暂不开展相对一致性研究，但交接文档重新标记了战略评估边界。
