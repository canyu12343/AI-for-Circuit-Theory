# 历史 Lean 工程与任务验收

[论文目录](../../memory/papers.md) · [稳定性主线的 Lean 证明](../stability/lean/README.md) · [位宽后续论文及复算包](../widths/README.md)

[历史归档及模块提取](sources/README.md) 保留 2,838 项位宽基线和 18,442 项研究模块的版本索引。两者有交集。[位成本专题](bitcost/BitReviewAll.lean) 另存 190 个模块。下表列出最早整理的九套工程。

此处把九套工程分开，避免把同名但内容不同的模块混在一起。每个文件夹是一个独立的导入根目录。网页上可以直接打开定理，合并入口 `Bundle*.lean` 只负责导入。除了首轮工作，还包括 A01 的第二轮补证、七常数反向减法和加法链的补充模块。源码统一为 UTF-8 与 LF 换行。数字表示文件数，另有每组一个导入入口。

| 问题 | 源文件 | 建议先查 | 合并入口 |
|---|---:|---|---|
| 逐目标最小深度、移位上限和矩阵 | 78 | [A01 · AgExactClosure](shannon/AgExactClosure.lean) | [BundleShannon](shannon/BundleShannon.lean) |
| 位宽、对齐与右移 | 221 | [A03 · AgExponentCRT](width/AgExponentCRT.lean) | [BundleWidth](width/BundleWidth.lean) |
| 固定接线与多常数乘法 | 225 | [B01 · AgFixedReview](fixed/AgFixedReview.lean) | [BundleFixed](fixed/BundleFixed.lean) |
| 星形、二进制和多输入加法链 | 121 | [A02 · AgBinaryReview](fanin/AgBinaryReview.lean) | [BundleFanin](fanin/BundleFanin.lean) |
| 流水图与成本间隔 | 5 | [B05 · AgPipeFullReview](pipeline/AgPipeFullReview.lean) | [BundlePipeline](pipeline/BundlePipeline.lean) |
| 辅助门预算与参数化归约 | 35 | [C01 · ExReview](excess/ExReview.lean) | [BundleExcess](excess/BundleExcess.lean) |
| 单常数乘法 | 44 | [C02 · AgSingleReview](scm/AgSingleReview.lean) | [BundleScm](scm/BundleScm.lean) |
| 路由和稀疏图 | 2 | [C03 · AgFlowReview](flow/AgFlowReview.lean) | [BundleFlow](flow/BundleFlow.lean) |
| 七常数的反向减法 | 13 | [独立例 · AgSevenReview](seven/AgSevenReview.lean) | [BundleSeven](seven/BundleSeven.lean) |

## 如何复算

在仓库根目录使用 Lean 4.36.0 及 Python 3.10 以上。以下例子可单独执行

```sh
python -B -X utf8 tools/replay.py --src topics/formal/shannon AgExactClosure
python -B -X utf8 tools/replay.py --src topics/formal/width AgExponentCRT
python -B -X utf8 tools/replay.py --src topics/formal/shannon BundleShannon
```

大组需要更长时间。脚本在临时目录编译每个模块，再以 `leanchecker --fresh` 重放，并从定理遍历公理依赖。只核对源文件依赖与受限关键词可加 `--index-only`。部分入口带有较大的数据表，网页不能预览时可以下载原文件。以下语义判定依据历史验收时对原题和定理类型的比对。重新编译的结果独立记录。

## 按原题审阅

| 编号 | 判定所指的版本 | 审阅时最重要的条件 |
|---|---|---|
| A01 | 第二轮通过 | [AgExactClosure](shannon/AgExactClosure.lean) 已处理正目标的免费末移位、任意二进有理竞争电路和同一计划的逐门支撑。零目标不在该命题内 |
| A02 | 首轮未闭环 | [AgBinarySchedule](fanin/AgBinarySchedule.lean) 中的 `hDDV` 及计数到极值的连接须单查。复核看 [AgBinaryReview](fanin/AgBinaryReview.lean) |
| A03 | 首轮部分通过 | [AgExponentTransfer](width/AgExponentTransfer.lean) 中的 `href10`、`href11` 是外部前提。CRT 条目检查与从任意最短图推出强制性属于不同环节。后续审阅稿和联合位宽包见[位宽专题](../widths/README.md) |
| A04 | 首轮未闭环 | [单常数第二项](shannon/AgSecondReview.lean) 尚缺完整的构造、碰撞与计数论证 |
| B01 | 首轮部分通过 | [固定拓扑](fixed/AgFixedReview.lean) 的分类条件与匹配下界仍需对照后文 |
| B02 | 首轮未闭环 | [移位帽](shannon/AgCapReview.lean) 中的表长要接到共享电路的真实成本 |
| B03 | 首轮未闭环 | [矩形矩阵](shannon/AgMatrixReview.lean) 还要补转置电路、费用及外部引理的适用条件 |
| B04 | 首轮未闭环 | [多输入链](fanin/AgArityReview.lean) 的排除前提偏强，未覆盖联合规模深度结论 |
| B05 | 首轮部分通过 | [AgPipeReview](pipeline/AgPipeReview.lean) 中 `pmcm_gap_conditional` 同时要求 `hcomplete` 和 `hsound` |
| C01 | 首轮未闭环 | [ExReview](excess/ExReview.lean) 中的 `Excess.Review.Instance` 已携带布局、位置、算术和接线，需要从输入构造这些数据 |
| C02 | 首轮部分通过 | [单常数最小深度成本](scm/AgSingleReview.lean) 需明确输入编号和序列化规模 |
| C03 | 首轮未闭环 | [路由](flow/AgFlowReview.lean) 中的部分费用被预设，完整构造仍缺 |
| C04 | 首轮部分通过 | [方向谱](width/AgMenuFullReview.lean) 只覆盖若干特例，不能推出完整分类 |
| C05 | 首轮未闭环 | [端点计数](fanin/AgTailFullReview.lean) 要把预设序列接到真实去重端点数 |

这些判定只针对相应批次的任务书和当时的形式化覆盖，不评价同题后续论文的真伪。七常数反向减法和稳定性中的七目标振荡是不同问题。

## 公开副本的重编译进度

九组的源文件、导入依赖和受限词检查都已通过。逐组从空目录重放的摘要仅在成功后列出。表中只说明代码验收状态。

| 合并入口 | 输入清单 | 逻辑依赖 |
|---|---|---|
| BundleShannon | [输入](verification/BundleShannon.sources.json) | [结果](verification/BundleShannon.environment.json) |
| BundleWidth | [输入](verification/BundleWidth.sources.json) | [结果](verification/BundleWidth.environment.json) |
| BundlePipeline | [输入](verification/BundlePipeline.sources.json) | [结果](verification/BundlePipeline.environment.json) |
| BundleExcess | [输入](verification/BundleExcess.sources.json) | [结果](verification/BundleExcess.environment.json) |
| BundleSeven | [输入](verification/BundleSeven.sources.json) | [结果](verification/BundleSeven.environment.json) |
| BundleFlow | [输入](verification/BundleFlow.sources.json) | [结果](verification/BundleFlow.environment.json) |
| BundleScm | [输入](verification/BundleScm.sources.json) | [结果](verification/BundleScm.environment.json) |
| BundleFanin | [输入](verification/BundleFanin.sources.json) | [结果](verification/BundleFanin.environment.json) |
| BundleFixed | [输入](verification/BundleFixed.sources.json) | [结果](verification/BundleFixed.environment.json) |

## 位成本专题

[BitReviewAll](bitcost/BitReviewAll.lean) 有 190 个导入模块，公开副本从空目录重建后通过内核重放。审计收录 Lean 归类的 6,413 项定理声明，包含生成的辅助声明。[源码哈希](verification/BitReviewAll.sources.json) · [依赖审计](verification/BitReviewAll.environment.json) · [按模块统计](verification/BitReviewAll.counts.json)

~~~sh
python -B -X utf8 tools/replay.py --src topics/formal/bitcost BitReviewAll
~~~

逻辑依赖中列出的 `WordBits.Op.ctorIdx` 是归纳类型的构造器编号函数，由 Lean 生成。公理集仅含 `propext`、`Classical.choice`、`Quot.sound`。本专题与[全精度乘积的输出位复用](../stability/papers/wires-zh.md)分别验证，不应混用成本定义。
