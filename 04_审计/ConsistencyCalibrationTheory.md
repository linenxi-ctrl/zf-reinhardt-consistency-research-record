# 相对一致性校准　理论与片段的精确定义

2026-12-29　｜　第 47 轮之后的校准阶段　｜　[任务书](ConsistencyCalibrationTask.md) · [秩段证明](../01_主线/CalibrationRankFragments.md) · [校准报告](ConsistencyCalibrationReport.md)

## 1　全域目标

用 $\mathcal L_0=\{\in\}$，$\mathcal L_j=\{\in,j\}$，带等号。$\operatorname{Con}(T)$ 表示没有从 $T$ 导出矛盾的有限形式证明。没有把它解释为存在传递集合模型。目标与秩段来源不附加 AC、DC、可数选择、全局良序或超滤子引理。单独的 AD 对照按其自身定理使用，不向其他模型传递 AD 的后果。

### 一排序 $T_{\rm set}^j$

$j$ 是一元函数符号，语义保证对每个集合有唯一的值。若换作二元图谓词，则另写 $\forall x\,\exists!y\,J(x,y)$。取以下公理。

1. ZF，分离和替代扩至所有 $\mathcal L_j$ 公式，允许任意有限个集合参数。
2. 对每个纯 $\mathcal L_0$ 公式 $\varphi$，加入
   $$E_\varphi\equiv\forall\vec x\,[\varphi(\vec x)\leftrightarrow\varphi(j(\vec x))].$$
   只替换自由参数。没有要求 $j$ 保持含 $j$ 的公式。
3. $\exists x\,j(x)\ne x$，并明确写入
   $$\exists\kappa\,[\operatorname{Ord}(\kappa)\land(\forall \alpha<\kappa)\,j(\alpha)=\alpha\land\kappa<j(\kappa)].$$
   后文可消去唯一临界点的记号 $\kappa$。

外部可以给集合模型配一张作用于全论域的函数图。若模型内部本身有集合图覆盖所有集合，该图的定义域就是全集，分离给出 Russell 矛盾。项目中成集的是 $j\!\upharpoonright a$，例如在 $a\times j(a)$ 上作分离。

写 $\operatorname{Sep}_\psi$ 为 $\forall a,\vec p\,\exists b\,\forall x\,[x\in b\leftrightarrow x\in a\land\psi(x,\vec p)]$。写 $\operatorname{Rep}_\psi$ 为
$$
\forall a,\vec p\big[(\forall x\in a\,\exists!y\,\psi(x,y,\vec p))\to
 \exists b\,\forall y\,(y\in b\leftrightarrow\exists x\in a\,\psi(x,y,\vec p))\big].
$$
全模式下亦得含 $j$ 的收集。对每个输入取最小见证秩，用替代收集秩，再取覆盖全部见证秩的一个秩段。没有挑选见证。

### 两排序 $T_{\rm GB}^J$ 与强类语义

本阶段的无选择 NBG 版本记作 $T_{\rm GB}^J$。采用集合与类两排序的一阶 Henkin 语义。集合部分为 ZF，类外延、只量化集合而允许类参数的初等类理解、类函数对集合的像成集，并允许上述带类参数的集合分离与替代。指定类常元 $J$，写入 $\forall x\,\exists!y\,(\langle x,y\rangle\in J)$、非平凡性、临界点、逐个纯公式的 $E_\varphi$。类变量在给定类域中取值。

**仅对这一具体版本**有 $\operatorname{Con}(T_{\rm GB}^J)\iff\operatorname{Con}(T_{\rm set}^j)$。从两排序模型遗忘其余类即得一排序模型。反过来，对一排序模型 $\mathcal B$ 取所有带集合参数的 $\mathcal L_j$ 可定义子类为类域，$J$ 取函数图。对任意有限多个类参数代入各自定义，初等类理解归结为公式复合，集合分离和类函数替代归结为原模式。类外延由实际子类的相等成立。可在可数语言的模型上做上述展开，无须给每个类同时挑一个定义。这个证明没有给出含任意类量词的非直谓理解，也没有给出全二阶语义下的模型。对 MK 或强制类域等于外部全部子类的版本，本阶段不作相对一致性断言。

### 项目附加记号

$\Theta(X)$ 是不能由 $X$ 的子集满射到的最小序数。它存在，因为部分满射到 $\xi$ 给出 $\xi$ 到 $\mathcal P(X)$ 的纤维单射。对无限的 $V_\alpha$，非零目标可在域外填零，且可把可数无穷子集移位以多容纳一个值，故与来源文献所用满射序数上确界相符。almost supercompact 沿用 [SmallProjection §1](../01_主线/SmallProjection.md) 所引的纯集合定义。定义、该类基数无界和项目指定层的存在是三个不同断言。后两项不加作公理。

$U_b$、$P/U_b$、正规性、$\Gamma$ 和 $s$ 等只在相应参数齐备时定义。完备性指给定的所有长度小于所标基数的序数列都可取交。正规性用大集上退缩函数有大常值纤维表述。后继基数正则性须另证。

## 2　来源与秩段理论

下文用 $W$ 表示来源宇宙，$\mathcal L=L^W(V_{\lambda+1}^W)$，$N$ 表示 Schlutzenberg 的内模型。保留 $M$ 表示项目的正则基数列上确界。$\lambda$ 是文献参数，$\sigma=\kappa_\omega(k)$ 是实际临界序列上确界。

* $S_{\rm ev}$ 取 [Schlutzenberg 2006.01077](https://arxiv.org/abs/2006.01077) 定义 2.1、2.5、2.7 和命题 3.5 的 ZF 加存在偶序数 $\lambda$ 满足 $I_{0,\lambda}$。偶序数为极限序数或零再加有限偶数。见证 $i:\mathcal L\to\mathcal L$，$\operatorname{crit}(i)<\lambda$。使用文中的 proper 见证之集合编码，见 §1.1、定义 2.7 后说明及命题 3.5。若 sharp 存在，proper 要求逐点固定相应 Silver 不可分辨元，否则自动满足。命题 3.5 允许换成由导出测度的超幂给出的 proper 见证。这里引用原定理的形式化，不向纯集合语言加入真类存在量词。
* 若希望完全绕开 $I_0$ 的编码，取中间来源 $S_2$ 为纯一阶 ZF 加
  $$\exists \alpha\,\exists d\,\exists h\,[\operatorname{Ord}(\alpha)\land d=V_{\alpha+2}
  \land\operatorname{Elem}(d,h)\land\exists x\in d\ h(x)\ne x].$$
  $\operatorname{Elem}(d,h)$ 断言 $h:d\to d$ 为集合函数，且对集合结构 $(d,\in)$ 的满足关系，所有纯公式码及相应赋值在逐项映射后真值相同。这是一个一阶句中的集合谓词。定理 8.2 的第 1、3 项给出文献 $\mathsf{ZF}+I_0$ 与 $S_2$ 的等一致性。由 $S_{\rm ev}$ 到 $S_2$ 也可直接用定理 4.2 和推论 4.3(1)。不使用推论 4.3(2) 的 DC 条件。
* $S_{\rm AD}=\mathsf{ZF}+\mathsf{AD}$ 独立用于[截面校准](../01_主线/CalibrationSections.md)。AD 是对自然数上长度 $\omega$ 的二人完全信息博弈的决定性公理。未加到项目理论或 $I_0$ 来源中。没有预设这两套对照可以合并。

## 3　统一的有限枚举规则

固定 ZF 的七条核心公理 $Z_*$，依次为外延、空集、配对、并集、幂集、无穷、基础。其余用模式。三个顺序表分别列出 $E_\varphi,\operatorname{Sep}_\psi,\operatorname{Rep}_\psi$ 的全称闭包。按以下规则使“前 $n$ 条”可复现。

采用前缀词，固定符号顺序为等号、成员、否定、合取、存在量词、函数符号（若有）、各常元（按声明顺序）、变量标记、零、一、结束符。变量下标为无前导零的二进制数，零单写零，随后是结束符。量词后写变量，再写公式。按串长再按字典序枚举合法词。分离预留 $v_0$ 为输入，替代预留 $v_0,v_1$ 为输入输出，其余自由变量按下标列为参数。允许空用。初等性用纯语言，取所有自由变量。复制时先换名以避免捕获。每表先列下方七项，再从首个合法词起按上述规则续列，重复视为同一公理。额外指定实例另计。这只是在元理论中枚举有限字符串。

下表写公式体，$x=v_0$，替代列的 $y=v_1$，其余字母作自由参数。$b$ 也可作纯初等性列的参数。每个单元格取相应模式的全称闭包。$\operatorname{Sat}(d,m,s)$ 是集合结构 $(d,\in)$ 的标准满足谓词，要求 $m$ 为纯公式码、$s$ 为适合的有限赋值。$\operatorname{Inv}(f,a,z)$ 表示 $f$ 为函数且 $z=\{i\in\operatorname{dom} f:f(i)\in a\}$。

| 序号 | 纯初等性 $\varphi$ | 分离 $\psi$ | 纯替代 $\psi$ | 含 $j$ 替代的候选 $\psi$ |
|---|---|---|---|---|
| 1 | $x\in b$ | $j(x)\in b$ | $y=\{x\}$ | $y=j(j(x))$ |
| 2 | $\operatorname{Ord}(x)$ | $x=j(x)$ | $y=\bigcup x$ | $y=\{j(x)\}$ |
| 3 | $b=\mathcal P(x)$ | $j(x)=b$ | $y=\mathcal P(x)$ | $y=j(x)\cap b$ |
| 4 | $b=V_x$，$x$ 为序数 | $b\in j(x)$ | $y=\operatorname{rank}(x)$ | $y=\operatorname{rank}(j(x))$ |
| 5 | $f$ 为函数且 $f(x)=b$ | $j(x)\subseteq b$ | $f$ 为函数且 $y=f(x)$ | $f$ 为函数且 $y=j(f)(x)$ |
| 6 | $\operatorname{Inv}(f,a,b)$ | $\operatorname{Ord}(x)\land x<j(x)$ | $y=\langle x,b\rangle$ | $y=\langle j(x),b\rangle$ |
| 7 | $\operatorname{Sat}(d,m,s)$ | $x\subseteq a\land b\in j(x)$ | $x$ 为序数且 $y=V_x$ | $y=j(x)\setminus b$ |

在 $G_n$ 的第四列替代候选上**先合取** $y\in z$ 再取模式，直到 $H_{n+2}$ 才按同一候选表加入相应前缀的无界版本。在 $T_n^{\rm loc}$ 取分离列和纯替代列各自的前缀，分离列的函数用集合图 $k$ 求值，定义域外约定值 $\varnothing$。两表的第八项起均使用常元语言。初等性列在 $T_n^{\rm loc}$ 中只作相对化，包含满足谓词时连同其定义一起相对化，不主张 $D$ 能正确计算任意集合的满足关系。

### 3.1　固定有界域的 $T_n^{\rm loc}$

固定语言 $\{\in,\sigma,D,k,\kappa\}$，四个常元都是集合。$k(x)$ 为读图缩写。每个 $n\ge0$ 都含 $Z_*$ 和下列固定句。

* $\sigma$ 为非零极限序数，$D=V_{\sigma+2}$，$k:D\to D$，$k(\sigma)=\sigma$，$\omega<\kappa<k(\kappa)<\sigma$，$\kappa$ 以下序数逐点固定。
* 存在 $c:\omega\to\sigma$，$c(0)=\kappa,\ c(m+1)=k(c(m))$，$\sup\operatorname{ran}c=\sigma$。

秩段断言可展开为存在直至指定高度的累积层级递归表，逐阶取幂集，极限取并。再加入常元语言的分离、替代各前 $n$ 条及纯初等性表前 $n$ 条，初等性仅对 $D$ 相对化，两边量词都限于 $D$。最后取下表前 $\min(n,7)$ 条。每行是一个有限合取的全称闭包或存在句，所有定义均可用集合公式展开。

| 项 | 在环境模型内要求的句子 |
|---|---|
| $A_1$ | $U=\{X\subseteq\kappa:\kappa\in k(X)\}$ 存在，且为非主、$\kappa$ 完备的正规超滤子 |
| $A_2$ | 对 $0<\gamma<\sigma$ 及 $b<k(\gamma)$，种子 $U_b^\gamma$ 存在且为 $\kappa$ 完备超滤子。$b=k(t)$ 对某个 $t<\gamma$ 成立时恰为主超滤子 |
| $A_3$ | 对 $0<\gamma<\sigma$、$b<k(\gamma)$ 和长度 $\gamma$ 的非零序数列 $\vec r\in V_\sigma$，按[秩段证明 §3](../01_主线/CalibrationRankFragments.md)定义的乘积商及其求值序嵌入存在，商为良序 |
| $A_4$ | 对 $0<\mu<\sigma,\ a:\mu\to\kappa,\ u<k(\mu)$，若 $k(a)(u)=\kappa$ 则有推前、像集大性和最小行号函数 |
| $A_5$ | 在 $A_4$ 同一前提下，对每个 $\mu\le\nu<\sigma$，同节四个恢复条件等价。另存在同一 $\mu,a$ 下均满足 $k(a)(u)=\kappa$ 而分别可恢复、不可恢复的两个种子 |
| $A_6$ | $\kappa$ 正则，$\Theta(V_\xi)<\kappa$ 对所有 $\xi<\kappa$ 成立，且 $\sigma$ 是临界点以上首个不动序数 |
| $A_7$ | 对任意 $\tau<\kappa$ 和给定的 $\tau$ 个 $\kappa\to\kappa$ 函数，存在一函数逐点严格超过全部成员 |

$A_1$ 至 $A_5$ 的测度及求值均取底集的全部相关子集和函数。$A_3$ 的乘积因子为非零序数，整列属于 $V_\sigma$。$A_4,A_5$ 的底集、参数、函数列及见证限定在 $V_\sigma$。$A_1$ 至 $A_7$ 均由完整背景推出，不声称弱的 $T_0^{\rm loc}$ 自行推出其余各项。并理论记 $T_\infty^{\rm loc}$。不把非标准模型中逐条标准实例与模型内的统一 $\operatorname{Elem}$ 自动等同。

### 3.2　真正的全论域片段 $G_n$ 和 $T_n$

$G_n$ 在原语言 $\mathcal L_j$ 中取 $Z_*$、非平凡性、临界点、前三张表各 $n$ 条，其中分离用 $\mathcal L_j$，替代只用纯 $\mathcal L_0$，初等性用纯公式且量词遍历全域。再加入下列两个具体含 $j$ 的替代实例，使用本文件 §1 的模板。

$$
\psi_0(x,y): y=j(x),\qquad
\psi_1(x,y): y=\langle x,j(x)\rangle.
$$

再按前 $n$ 个 $\mathcal L_j$ 替代公式 $\psi$ 加入 $\operatorname{Rep}_{\psi(x,y,\vec p)\,\land\, y\in z}$，$z$ 为新参数。每条都是真正的原模式实例。$G_n$ 共列出至多 $11+4n$ 条，未合并重复实例前按七条核心、两个存在句、三表各 $n$ 条、两条指定替代和 $n$ 条有输出界替代计数。$G_n\subseteq T_{\rm set}^j$。

令 $T_n$ 在 $G_n$ 上再列入前 $\min(n,7)$ 条项目后果。取 $A_1$ 至 $A_5$ 与 $A_7$ 的全域读法，用 $j$ 替 $k$，删除 $<\sigma$ 与 $V_\sigma$ 的相对化。$A_6$ 只保留正则性和低秩 $\Theta$ 界。每次出现的 $U^\gamma_b$、商、求值图均显式断言相应集合存在。它们是原理论的推论，故 $T_n$ 是带已证后果的有限片段。这里选的实际验证秩段是 $V_\sigma$，$\sigma$ 不作为它自身的元素。两列片段的并记 $G_\infty,T_\infty$，都没有穷尽全替代。特别地，$T_7$ 含全部七项后果，至多 $46$ 条公理。[纤维实例](../01_主线/CalibrationLocalStructures.md)是模型中另行验证的加强，不把其中的特殊分解列为所有 $j$ 都有的公理。

### 3.3　完整目标的穷尽序列 $H_n$

为避免偷换穷尽性，另取 $H_0=T_7$，$H_1=H_0\cup\{\operatorname{Rep}_{\rm iter}\}$。此处 $\operatorname{Rep}_{\rm iter}$ 是[秩段证明 §5](../01_主线/CalibrationRankFragments.md) 的有限轨道替代，输出为从任意参数 $p$ 出发的整段有限轨道图，公式含 $\operatorname{NatSet}(w)$。令 $H_{n+2}$ 为 $H_1\cup T_{n+8}$ 再加所有 $\mathcal L_j$ 替代实例的前 $n+1$ 条。其并与完整 $T_{\rm set}^j$ 演绎等价。此排列特意把可定位的失败放在第一次扩充，不声称有与枚举无关的“第一条”。

[秩段证明](../01_主线/CalibrationRankFragments.md)给出全部 $T_n^{\rm loc},G_n,T_n$ 与 $H_0$ 的模型，并指出所用 $V_\sigma$ 在 $H_1$ 的具体失败。没有推出 $H_1$ 无模型。[内模型障碍](../01_主线/CalibrationExpansionBarrier.md)使用的是 $G_\infty+\operatorname{Rep}_{\rm iter}$，其中 $G_\infty$ 不能省写成 $G_7$。
