# 路线 H　用纯成员语言的秩段反射消去类函数

2026-12-30 02:31。**3 档，限下列明确的纯集合理论。** 对 $B=\mathrm{ZF}$ 及 $B=\mathrm{Zermelo}$，[ReflectPure](../02_Lean库补充/prototype/ReflectPure.lean) 分别证明了
$$
 \operatorname{Con}(S_{\rm ref}(B))\ \longleftrightarrow\
 \operatorname{Con}(T).
$$
具体声明是 pure_equiconsistent 和 pure_equiconsistent_Zermelo。[编译原始输出](../04_验证与日志/runs/20261230-023106-664-ReflectPure-4.36.0.log) 记录两者均退出 0。相容性使用 YesMetaZFC 一阶 Hilbert 假式不可推导。当前结果没有证明任何一侧相容。没有反向解释到双 rank Berkeley 或上方不可达。

## 纯集合理论

$S_{\rm ref}(B)$ 的签名只有等号和成员关系。$B$ 为通常的一阶纯 ZF，或去掉替代的 Zermelo。额外公理按外部标准有限公式表 $\Delta$ 取实例。列表允许任意元数，公式可使用一个辅助一元操作记号。每一实例断言存在

* 两个极限秩段 $D=V_\alpha\in E=V_\beta$，其中 $D$ 有一个归纳集为元素
* 一张集合图 $G$，在 $E$ 上给出总单值操作，限制到 $D$ 后仍为从 $D$ 到 $D$ 的总单值操作
* 高层的操作满足 [测度组合句](TraceTower.md)，即相容的正规细真超滤子、非主层、序型无界和子集截面齐全
* 对每个 $p\in\Delta$ 及来自 $D$ 的全部参数，$(D,G)$ 和 $(E,G)$ 对 $p$ 取值相同。

这里所说的图只检查相应论域平方上的有效条目。低层图和高层图用同一个集合参数，故在低层重合。每次检查都用图关系替换项，用 $D$ 或 $E$ 限制量词。写出来的公理没有类函数符号、没有引用目标自嵌入、目标模型或相容性。代码 [ReflectForward](../02_Lean库补充/prototype/ReflectForward.lean) 的 Test 和 [JCompact](../02_Lean库补充/prototype/JCompact.lean) 的 finiteTheory 将上面有限个固定条件也拆为列表项。两种写法逐有限合取等价。只需有限多个固定条件同时加入列表。没有要求同一来源模型里的一对集合同时反射所有公式，也没有要求它判定所有内部公式码。

高层没有预设扩展模式。即便 $\Delta$ 恰好包含替代实例，测试也只要求两层真值相同。非循环之处是从秩层与有限真值保持推出这些模式，再从纯组合条件恢复 $j$。该组合由项目定义，不把它称作已有命名大基数。

## 正向证明

1. 利用 [Diagram.overBase_realize](../02_Lean库补充/prototype/NestedConsistency.lean)，由来源相容性和 Hilbert 推导的有限支撑，得到一个可能非标准的来源模型及一组参数，满足全部标准测试。对每个有限合取先取同一组参数，通过给参数加名字并使用 Henkin 完备性得到这组统一参数。没有拼接不同的有限图。
2. [ReflectFormula](../02_Lean库补充/prototype/ReflectFormula.lean) 证明全参数语义等价。包含映射 $e:D\to E$ 保持全部标准含函数公式。高层组合句转入低层。极限性与归纳集给出低层七条核心公理。用环境纯分离展开图上的公式，子集闭包给低层扩展分离。
3. [ReflectionCut](../02_Lean库补充/prototype/ReflectionCut.lean) 的 Extension.collect 是关键。设低层对 $a$ 中每个 $x$ 有某个满足 $p(y,x,\vec u)$ 的 $y$。由末端性，高层 $e(a)$ 的每个元素都是某个 $e(x)$。由保持性有对应的 $e(y)$ 为见证。高层的集合 $D$ 包含这些见证，所以“有一个集合为所有见证提供界”在高层成立。把这条带参数的存在公式反射回低层，得到低层收集。对函数式关系从该界分离出值域，得到全部扩展替代。证明没有对见证作同时选择，也不依赖高层的替代。
4. 低层现在满足 $S_{\rm trace}$，按 [路线 G](TraceTower.md) 在其上构造真正的目标一阶模型。样本逆坍缩的测度常值给出同一个 $j$，再由全域真值保持及非主性导出初等性、临界点和基数性。由可靠性得相容性。这个模型在统一参数来源模型中是内部秩段，不声称在给定原模型中必然存在，亦不声称它外部良基。

## 反向证明

1. 从任一 $T$ 模型按种子定义 $U$，得到同一集合域上的测度理论模型。已知其全部含 $U$ 模式和组合句。
2. [ReflectRequests](../02_Lean库补充/prototype/ReflectRequests.lean) 对有限列表收集存在见证和全称反例的请求，另加 $y=U(x)$ 的封闭请求。用 [TupleCollection](../02_Lean库补充/prototype/TupleCollection.lean) 取得对全部有限元组统一的集合界。[ReflectGrowth](../02_Lean库补充/prototype/ReflectGrowth.lean) 取能覆盖请求的最小更高序数，因此不需要依赖选择。
3. [ReflectLimit](../02_Lean库补充/prototype/ReflectLimit.lean) 在模型的内部 $\omega$ 递推取并。每个低层有限元组已经在某个先前高度内，下一个高度就含有需要的见证。由 [ReflectTruth.levy](../02_Lean库补充/prototype/ReflectTruth.lean) 的逐公式归纳得全部指定公式的反射。两次反射包含同一列表和测度组合句，第二层含有第一层。在第二层上用一次分离取 $U$ 的图，见 [ReflectPair.realize_pair](../02_Lean库补充/prototype/ReflectPair.lean)。低层可包含任意给定集合，这比来源要求的存在还强。
4. 目标的纯成员约化本身就满足 $S_{\rm ref}(\mathrm{ZF})$。target_reduct 对任意一阶模型成立，再用完备性和可靠性完成反向。

## 范围和下一步

eliminate 对任意附加闭句 $\sigma$ 成立，说明这是含一元类函数的 ZF 的一般消去定理。专用于测度句时，才有通过路线 G 的非平凡目标解释。双向一致性达到分档上限。不能把它说成每一个给定纯模型都能在原集合域上扩充出 $j$。若要降到单个 rank Berkeley，最小组件是从纯秩段自嵌入取得对给定有限含操作公式同时反射的两层，或另辟途径证明足够的收集。单有纯语言的秩段反射没有给出这一点。
