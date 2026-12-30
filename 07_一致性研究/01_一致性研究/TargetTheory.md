# 一阶目标与一致性

本轮以 [原项目校准理论第 1 节](../../04_审计/ConsistencyCalibrationTheory.md) 的 $T_{\rm set}^j$ 为准。先前把初等性写成扩展语言的所有公式是实质错误。当前文件和 Lean 的 RJ.ZFJ 一致。

## 语言和公理

语言含等号、二元成员关系和唯一的一元函数符号 $j$。模型为非空域 $D$、二元关系 $r$ 和总函数 $j:D\to D$。不要求外部良基、传递性或标准自然数。没有 AC、DC、全局良序。外部函数不是模型里的全域集合图。

* 七条核心公理为外延、空集、配对、并集、幂集、无穷和基础，编码为一个有限合取。无穷使用归纳集。基础要求每个非空集合有成员极小元。
* 对每个带有限参数的 $\{\in,j\}$ 公式 $\psi(x,\bar p)$ 取分离，所得集合的成员恰为 $a$ 中满足 $\psi$ 的 $x$。
* 替代遍历同一扩展语言的每个 $\varphi(x,y,\bar p)$。每个 $x\in a$ 都有唯一输出时，存在 $b$ 满足 $\forall y\, [y\in b\leftrightarrow\exists x\in a\,\varphi(x,y,\bar p)]$。未要求预先给定输出界。代码把 $y,x$ 依次放在赋值栈首。
* 初等性只取每个纯成员公式 $\theta$ 的 $\forall\bar p\,[\theta(j\bar p)\leftrightarrow\theta(\bar p)]$，在量词下只替换原自由变量。另列 $\exists x\,j(x)\ne x$ 及 $\exists\kappa\,(\operatorname{Ord}(\kappa)\land\forall x\in\kappa\,j(x)=x\land\kappa\in j(\kappa))$。
* 序数按“传递且成员都传递”定义。在 ZF 中为冯·诺伊曼序数。临界点最小性首先表达为无更小移动序数，允许自身。基数性用模型内部不存在较小序数到它的满射表达。满射的图是模型里的集合，按 Kuratowski 对解码。该基数性已由核心、初等性和临界点见证证明，不是额外来源假设。

若用含 $j$ 的临界点公式本身做初等性实例，就令 $j(\kappa)$ 也固定其下所有元素，其中有 $\kappa$，矛盾。[原型](../02_Lean库补充/prototype/ReinhardtPrototype.lean) 的 no_expanded_elementarity 检查这个否决理由。交换律不能代替同一函数。ModelOfZFJ 直接使用结构本身的 A.j。

## 证明系统

[语法](../02_Lean库补充/prototype/JLanguage.lean) 使用 Fin n 的作用域。闭句是零上下文公式。模型满足量化所有赋值，模式对任意 n 全称闭包。[语义桥](../02_Lean库补充/prototype/YBridge.lean) 把排序设为单元素，函数符号按 F 枚举，关系符号仅有二元成员，参数编入 YesMetaZFC 的绑定栈。tr、satisfies_tr、models_iff_read 和 read_present 验证保真。Y.Con(T) 就是 YesMetaZFC.Logic.FirstOrder.Derives.Consistent (theory T) (free := []) []，排除从 T 的有限 Hilbert 推导得到假式。可靠性使用 Derives.sound。完备性用符号的自然数单射编码生成公平调度，调用原签名 consistent_iff_exists_model。没有把 sound 作为前提字段，也没有以语义可满足性定义 Con。

给定模型只推出语法一致性。相对一致性还需从来源的一致性用完备性取来源模型，再构造目标模型。若模型在来源内部恰为 $V_\xi$，仍须写明它是秩段，不能将其自嵌入称为外部真类嵌入。Lean 的 propext、Classical.choice、Quot.sound 属于元理论，未把 AC 或 DC 加入对象公理。

## 候选与阻塞

起步路线 A、B 见 [路线比较](RouteComparison.md)。新增主线研究第二个嵌入给出的集合形成，见 [双嵌入方案](CutConstruction.md)。独立模型存在与条件式必须分开核验。
## 2026-12-30 路线 C 目标桥

对当前固定的 ZF(j)，已编译的条件命题为 Y.Con S_twoRB → Y.Con ZFJ，并有更强的模型存在版本 Y.Con S_twoRB → ∃ M A, ModelOfZFJ A。两个命题只适用于带 SelfGraph 的 rank Berkeley 编码扩展。它们不改写目标理论定义，也不宣称来源相容。标准 rank Berkeley 句子到该编码扩展的非标准模型保真仍待审计。
