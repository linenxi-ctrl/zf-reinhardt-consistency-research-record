# 第69轮　共同代表的高阶正规分量重复读回（已撤回）

2026-12-29　[共同求值集](CommonHull53.md) · [正规重复](NormalRepetition55.md) · [第68轮固定性](Round68HighCriticalMeasureFixing.md)

## 1　起点

端点下取第53轮的共同代表 $U=E_w$，满足
\[
                         R_U(j(N))=N,
\tag{1}
\]
其中 $N=E_s$。记 $\theta=\operatorname{cf}(w)=\operatorname{cf}(s)$。已有 $\theta=r_\gamma$ 且 $\gamma<\beta<\kappa_1$。因此 $k_2=j^2(j\restriction V_L)$ 固定 $C,\theta,U,N$：对 $U$ 和 $N$ 使用第68轮固定性引理，对层索引使用正则列的纯定义。

## 2　反复取像

$R_U(H)$ 的定义是纯集合公式
\[
 X\in R_U(H)\Longleftrightarrow X^\sharp_U\in H,
\qquad X\subseteq C,
\]
其中 $X^\sharp_U$ 由 $U$ 和后接投影纯定义。因此可对 (1) 使用 $k_2$ 的带集合参数初等性。由于
\[
 k_2(U)=U,qquad k_2(N)=N,qquad k_2(j(N))=j^3(N),
\]
得到
\[
                         R_U(j^3(N))=N.
\tag{2}
\]
对 (2) 继续使用同一个 $k_2$，归纳得
\[
 \boxed{\qquad R_U(j^{2m+1}(N))=N\quad(m<\omega).\qquad}
\tag{3}
\]
这是对同一个 $U$ 的有限次普通取像。没有把 $j^{2m+1}$ 当作 $k_2^m$，只使用 $k_2(j^q(x))=j^{q+2}(x)$。

## 3　与分量表的关系

当 $m=0$ 时，第55轮把 (1) 通过二次表的移秩公式读成一个点 $x_1$，满足
\[
 E^{(2)}_{x_1}=N,qquad x_1\in k(D_0)\setminus(z+1).
\]
对 $m>0$，(3) 形式上对应更高偶次普通复合的分量表，但要得到相应实际点，必须重新核对高次表的序数输入、移秩图和二次允许判据。当前文件只把 (3) 作为纯测度等式，不把任何尚未复核的高次位置写入已证基础。

## 4　为什么重复读回尚未矛盾

$j(N)$ 与 $j^{2m+1}(N)$ 两两不同，但 $R_U$ 只测试形如 $X^\sharp_U$ 的集合族。尚未证明该测试族能区分这些高阶测度，也没有证明 $R_U$ 在所有含闭无界集的测度上单射。因此 (3) 不能推出 $j(N)=j^3(N)$。

若以后能证明存在 $X\subseteq C$ 使 $X^\sharp_U$ 属于 $j(N)\setminus j^3(N)$，就会立即与 (3) 矛盾。构造这样的 $X$ 等价于在同一后接像族中实现高阶分量的可区分性，当前没有无选择的统一表示。

## 5　本轮结论

上述推导因第1节错误地识别了 $U$ 的集中层而撤回。请以[第69轮纠正](../04_审计/Round69Correction.md)为准。本轮不产生高阶重复读回定理，也不改变 P、内部情形和端点二分。
