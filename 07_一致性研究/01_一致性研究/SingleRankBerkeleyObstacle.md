# 单个 rank Berkeley 的量词边界

**01:15 更正。** 本页原稿把“没有第二次可直接使用的量词实例”错误地放大为“即使独立给了更高的闭包也还要高图”。后者撤回。已有 [Berkeley.closed_relative](../02_Lean库补充/prototype/BerkeleyConsistency.lean) 明确给出绕开高图的构造。另一个错误是把由存在量词取出的见证误换为同域任意嵌入。旧尝试编译失败，不进入证明。下述三个声明已通过 [Lean 检查](../04_验证与日志/runs/20261230-011507-782-SingleRBObstacle-4.36.0.log)。

设 $b$ 为 rank Berkeley。给定 $a<b\le\delta$，取 $D=V_\delta$。由 $b$ 的量词可取得某个 $G$ 和 $p$ 见证 $a<p<b$，$G$ 编码 $D$ 上临界点为 $p$ 的初等自嵌入。在 [SingleRBObstacle](../02_Lean库补充/prototype/SingleRBObstacle.lean) 中，RankBerkeley.instance_at 保证这个带界的实例存在。

对这样的实例，如果要把 $p$ 当作高度再调用同一 $b$ 的量词，就必须有 $b\le p$，与 $p<b$ 矛盾。RBInstance.no_second_at_crit 只禁止这种参数配置。没有规定其他自嵌入的临界点。把原图限制到 $V_p$ 则在所需层级计算成立时只得到恒等。

独立给定 $k>b$ 及 ClosedHeight 时，直接在高度 $k$ 调用 $b$ 即可。RankBerkeley.with_upper_closure 得到有同一函数的完整一阶模型。此时替代由值域秩界证明，毋须高图。

分档为 1 档局部障碍。此项不能排除单个 rank Berkeley 通过别的构造给出目标一致性。最小后续组件是从独立的无选择正则性与低秩无满射条件导出 ClosedHeight。
