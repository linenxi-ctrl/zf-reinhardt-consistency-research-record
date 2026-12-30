# 由首次缺失的序号定位 HOD 正则基数

[全序读数](OrderedReadings.md) · [首次越界标签](SuccessIndices.md) · [上一轮的闭包](RecordClubs.md)

在项目的 $\mathsf{ZF}(j)$ 下工作。固定同一对图、$M=\mathrm{HOD}$、$h<\sigma\le\mu$ 和 $M$ 中的单射 $q:\sigma\to P$。记
$$
R(t)=r(q(t)),\qquad B_\xi=R(i_\xi),\qquad
X_\xi=\{t<\sigma:R(t)>B_\xi\}.
$$
$X_\xi$ 的定义在外部 $V$ 中进行。读数全序、$B_\xi$ 严格下降且共初，$i_\xi$ 严格递增且共尾于 $\sigma$。每个 $i_\xi$ 恰是 $X_\xi$ 首次缺失的序号，即 $i_\xi\subseteq X_\xi$ 而 $i_\xi\notin X_\xi$。这些集合递增并覆盖 $\sigma$。

## 1　闭包涉及整个集合

每个固定 OD 部分函数 $F:\sigma^{<\omega}\times V_h\rightharpoonup\sigma$ 满足
$$
\exists\xi_F<\nu\ \forall\xi\ge\xi_F\qquad
F[X_\xi^{<\omega}\times V_h]\subseteq X_\xi. \tag{1}
$$
部分函数的像只取有定义处。按低输入的秩分层，逐层将输出递增编号。封闭性使每层位置低于 $h$，把层号与位置打包。再将所有序号通过 $q$ 编成秩，对[全序读数式 (3)](OrderedReadings.md)所得的表取常界 $D$。在 $B_\xi<D$ 的各行，有限个输入读数和常界都严格高于 $B_\xi$，故输出读数也如此。

关键在于允许任一 $t\in X_\xi$ 作输入，哪怕 $t>i_\xi$。还可在固定 OD 公式里用 $\sigma$ 作常元。对一张按低序号一致给出的表族只需取一个行号界。下文凡用一组固定的有限多个操作，都先把行号界取最大。

## 2　首个更大的成员必为正则基数

令
$$
\theta_\xi=\min\big(\{\sigma\}\cup\{t\in X_\xi:t>i_\xi\}\big).
$$
则总有 $i_\xi<\theta_\xi\le\sigma$ 且
$$
X_\xi\cap\theta_\xi=i_\xi. \tag{2}
$$
**结论。** 在充分晚行，$\theta_\xi$ 是 $M$ 中的正则基数。若 $\sigma$ 在 $M$ 中奇异，则充分晚时 $\theta_\xi<\sigma$，而这些正则基数共尾于 $\sigma$。

证明。略去 $i_\xi\le h$ 的初段。$\theta_\xi<\sigma$ 时它自身在 $X_\xi$，等于 $\sigma$ 时使用固定常元。因此下列依赖 $\theta_\xi$ 的运算都能用 (1)，可用一个低位标签区分两种情形。

若 $\theta_\xi$ 为后继序数，求前驱得到 $X_\xi\cap\theta_\xi$ 中一个不小于 $i_\xi$ 的点，违反 (2)。故它是极限序数。设 $\gamma=\operatorname{cf}^M\theta_\xi<\theta_\xi$。计算该共尾度是一个统一 OD 运算，故 $\gamma\in X_\xi\cap\theta_\xi$，即 $\gamma<i_\xi$。在 $M$ 中取规范的首个共尾映射 $f:\gamma\to\theta_\xi$。对每个 $\alpha<\gamma$，有 $\alpha<i_\xi$，沿统一的查值运算由 (1) 得 $f(\alpha)\in X_\xi\cap\theta_\xi$。于是全值域被 $i_\xi<\theta_\xi$ 所界，矛盾。由 $\operatorname{cf}^M\theta_\xi=\theta_\xi$ 也就得到初始性。若 $\sigma$ 在 $M$ 中奇异，正则性排除等号，共尾性由 $i_\xi<\theta_\xi$ 即得。未假定 $\theta_\xi$ 随 $\xi$ 单调。

## 3　闭无界集和初等子结构

对按 $\theta\le\sigma$ 一致 OD 给出的任意一族部分函数
$$
f_\theta:\theta^{<\omega}\times V_h\rightharpoonup\theta
$$
在充分晚行有
$$
f_{\theta_\xi}[i_\xi^{<\omega}\times V_h]\subseteq i_\xi. \tag{3}
$$
只须用 $\theta_\xi$ 作 (1) 所允许的额外输入或常元，再用 (2)。更强地，可给规则任意有限个来自 $X_\xi$ 的额外序号参数，只要求结果低于 $\theta_\xi$。

因此对于任一一致 OD 的闭无界集族 $C_\theta\subseteq\theta$，$\theta$ 遍历 $M$ 中不超过 $\sigma$ 的无穷正则基数，有
$$
\boxed{\quad \exists\xi_C\ \forall\xi\ge\xi_C\qquad
i_\xi\in\operatorname{acc}(C_{\theta_\xi})\subseteq C_{\theta_\xi}.\quad} \tag{4}
$$
取查找严格更大的下一个 $C_\theta$ 元素的函数，(3) 使 $C_{\theta_\xi}\cap i_\xi$ 在 $i_\xi$ 中无界。给定集合的闭性和无界性在 $M,V$ 间绝对。将固定编号的可数语言中各存在公式的最小见证及函数符号合成一张表，同理对一致 OD 的结构族（论域为 $\theta$）有
$$
\mathfrak A_{\theta_\xi}\restriction i_\xi\prec\mathfrak A_{\theta_\xi}
$$
在尾段成立。这里运用集合满足关系，无需关于全宇宙的真值谓词。

若 $\sigma$ 为 HOD 奇异基数，不可能一般地把 (4) 的 $\theta_\xi$ 换成固定 $\sigma$。例如在 $M$ 内取长 $\gamma=\operatorname{cf}^M\sigma<\sigma$ 的严格递增连续共尾列 $c$。其值域是 $\sigma$ 的闭无界集。充分晚时 $\gamma<i_\xi$，(1) 对 $c$ 给出
$$
\operatorname{ran}c\subseteq X_\xi,\qquad
[i_\xi,\theta_\xi)\cap\operatorname{ran}c=\varnothing. \tag{5}
$$
故标签最终**避开**这一个闭无界集。一般地，每个固定的 $M$ 中大小小于 $\sigma$ 的 $Y\subseteq\sigma$ 都最终包含于 $X_\xi$，由其 $M$ 枚举得到。因此 (5) 给出了整个区间的排除。上一轮对极限基数的保留在奇异分支上有了明确的反向结论。

## 4　正则基数的种类由标签决定

对充分晚的每行，恰有下列两种情形之一。

* 若 $i_\xi$ 在 $M$ 中不是基数，则令 $\rho=|i_\xi|^M$，有 $\theta_\xi=(\rho^+)^M$。
* 若 $i_\xi$ 在 $M$ 中是基数，则 $\theta_\xi$ 是 $M$ 中正则极限基数，且 $i_\xi=\aleph_{i_\xi}^M$。

证明。设 $\theta_\xi=(\rho^+)^M$。其前一基数 $\rho$ 可从 $\theta_\xi$ 一致算出，所以 $\rho\in X_\xi\cap\theta_\xi=i_\xi$，得到 $\rho<i_\xi<(\rho^+)^M$。若 $\theta_\xi$ 是极限基数而 $\rho=|i_\xi|^M<i_\xi$，则从 $\rho\in X_\xi$ 计算 $(\rho^+)^M<\theta_\xi$，必落在 $i_\xi$ 以下，与 $i_\xi<(\rho^+)^M$ 矛盾。剩余的阿列夫不动点结论见[标签闭包 §4](RecordClubs.md)。

进一步，若 $\theta_\xi$ 是 $M$ 中正则极限基数，那么在 $M$ 中该基数以下的阿列夫不动点组成闭无界集。因阿列夫函数在其下取值，反复施加它并取可数上确界就能越过任意给定起点，闭性来自连续性。由 (4) 得 $i_\xi$ 本身还是这批不动点的极限。这里不涉及强极限假设。

## 5　奇异分支上的实际坐标

若 $\sigma$ 在 $M$ 中奇异，给定任一固定严格递增连续共尾列 $c:\gamma\to\sigma$，$c\in M$，对充分晚行令 $k_\xi$ 为 $c(k_\xi)>i_\xi$ 的最小下标。由 (5) 和连续性，$k_\xi$ 是后继，且
$$
c(k_\xi-1)<i_\xi<\theta_\xi\le c(k_\xi).
$$
$k_\xi$ 非降且共尾于 $\gamma$。可沿行号递归抽取一条长 $\nu$ 的共尾子列使这些下标严格增加。具体地，每次要求下标越过先前所取下标的上确界，并要求行号不小于当前递归步及所有先前行号的后继。可行性用 $\operatorname{cf}^V\gamma=\operatorname{cf}^V\sigma=\nu$ 和 $\nu$ 正则。于是各区间彼此分离。

对这条子列，任一固定 OD 规则用有限个早行标签、早行的 $\theta$、本行的 $\theta$ 和低输入算出的序数，只要低于本行的 $\theta$，在充分晚行就严格低于本行的 $i$。因为所有早行参数已经小于当前标签，而当前 $\theta$ 属于当前的 $X$。这为[固定指标乘积](FixedIndexProduct.md)提供了来自实际首种子标签的界，未声称这些正则基数坐标的整列属于 HOD。

**仍缺的反向。** (4) 控制随行变化、由同一规则指定的闭无界集。(5) 控制固定在奇异 $\sigma$ 的小集。两者的底序数不同，不能将其直接拼成矛盾。
