# Reinhardt 一致性方向研究

本目录研究如何在 Lean 中建立 Reinhardt 相关理论的语义基础、秩段模型接口和可审计的一致性桥接。当前没有完整 Reinhardt 模型或 `Con(S) → Con(ZF(j))` 的证明，因此所有阶段都必须区分接口、条件定理和真正的模型构造。

## 目录结构

- `TASK.md` 研究总任务书
- `OVERNIGHT_TASK.md` 今晚持续运行的具体任务书
- `AI_PROMPT.md` 可直接交给持续模式 AI 的提示词
- `01_一致性研究` 目标理论、依赖矩阵和阶段决策
- `02_Lean库补充` YesMetaZFC 主库补充、Xiang 对照和最小 Lean 原型
- `03_阶段归档` 每轮结束后的报告、暂停点和可恢复记录
- `04_验证与日志` 构建日志、公理审计、路径核验和测试输出

## 当前主库决定

长期语义主干暂定为本地 YesMetaZFC 副本 `D:\lc030\Y`。Xiang / `zfc-forcing-lean` 的本地副本 `D:\lc030\X` 用于正规测度、超幂、力迫和模型语义的对照。`D:\LeanLargeCardinals` 继续承载项目原有的大基数定理和对象理论证明树，不直接替代模型满足层。

## 本地副本和工具链

以下路径已经核实存在，持续任务应优先使用它们，禁止因为远程工具链解析失败而重复下载。

| 用途 | 本地路径 | 远程地址或说明 |
|---|---|---|
| YesMetaZFC 源码 | `D:\lc030\Y` | [lanxinge/YesMetaZFC](https://github.com/lanxinge/YesMetaZFC) |
| Xiang / zfc-forcing-lean 源码 | `D:\lc030\X` | [xccElephant/zfc-forcing-lean](https://github.com/xccElephant/zfc-forcing-lean) |
| YesMetaZFC 消费者 | `D:\lc030\UseY` | 通过 `path = ../Y` 引用本地副本 |
| Xiang 消费者 | `D:\lc030\UseX` | 通过 `path = ../X` 引用本地副本 |
| 混合导入探针 | `D:\lc030\Mix` | 只用于导入和命名冲突检查 |
| 本地主库 | `D:\LeanLargeCardinals` | 本地工作区，工具链声明为 Lean 4.37.1 |
| Lean 4.36.0 | `D:\lc030\lean-4.36.0-windows` | YesMetaZFC 与 Xiang 的本地副本声明为 4.36.0 |
| Lean 4.37.1 | `D:\LC002-verify-20261219\lean-4.37.1-windows` | 已存在的本地工具链归档 |
| Lean 4.37.0 | `D:\LC006-verify-20261219\lean-4.37.0-windows` | 已存在的本地工具链归档 |

`D:\LC015-verify-20261219` 当前不存在。任何任务不得把它当作可用库，也不得为了填补这个路径自动下载。

## 重要边界

Lean 文件成功编译不等于 Reinhardt 一致性已经证明。若没有模型对象、完整满足关系、初等性证明、证明系统 soundness 和公理审计，只能报告为基础设施或条件接口。

## 过夜任务的优先级

本轮以一致性证明路线为主线。库补充只有在它直接解除证明骨架中的阻塞时才优先进行。持续模式应不断回到 `Con(S) → Con(ZF(j))`、秩段模型提升或模型存在到一致性的桥接问题，不能在完成基础 API 后提前结束。

## 与不一致研究的衔接

一致性方向必须读取主项目的不一致研究摘要和相关审计。读取的目的在于复用定义、识别已失败路线并提取障碍，不是把不一致研究的局部结果直接反转为一致性结论。已撤回的轮次不得作为证明依据。
## 近期背景提示

HOD 猜想已经被证伪，Woodin 的 Ultimate L 猜想已经被证伪，ZF 加 Berkeley 基数已经被证明不一致。我们已经对这三项结果完成过多轮研究和审计。详细的本地文件、原文地址和项目链接统一见 `01_一致性研究\RecentDevelopmentsContext.md`。这里仅作背景提示，不新增审计任务，也不要求重复证明。

## 结果价值分档

本项目禁止循环包装的 0 档相对一致性结果。首要目标是来自自然独立理论的 2 档结果，3 档等价是长期最高目标，1 档精确结构归约或障碍定理是合格的中间成果。详细规则见 `TASK.md`。
## 当前阶段结果

路线 C 已取得双 rank Berkeley 的编码版 2 档单向条件桥。当前最稳妥的自然来源 2 档路线是超滤子 Reinhardt 加对偶 Kinna–Wagner。请先读 01_一致性研究/NaturalSourceStatus.md、WeakInnerModel.md、UltraExtender.md 和最新阶段归档。rank Berkeley 的标准公式码保真仍在审计，当前仍无来源相容性证明，不能写成无条件 Reinhardt 一致性。
