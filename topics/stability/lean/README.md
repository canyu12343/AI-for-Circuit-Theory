# 稳定性与奇偶振荡的 Lean 4 源码

[审阅入口](QfReview.lean) · [专题页](../README.md) · [统一周期的中文证明](../papers/uniform-period.md) · [三阶分支的中文证明](../papers/order-three.md)

## 请先看结论的类型

| 命题 | 模块和定理 | 复核界限 |
|---|---|---|
| 从任意实际电路提升 | [QfLift](QfLift.lean) 中的 `lift_graph`、`lift_cost` | 以实际的奇部电路、目标表和高度为输入。没有给定斜率，也不要求固定拓扑 |
| 任意辅助预算的统一周期界 | [QfPeriod](QfPeriod.lean) 中的 `transfer_witness`、`periodicity` | 端到端。对每个预算判定，给出有效指标间的周期转移。周期上界通常非常大 |
| 有理直线程序与奇数电路的成本 | [DyadicRun](DyadicRun.lean)、[DyadicEquivalence](DyadicEquivalence.lean) | 处理变号、负移位、零和重复项 |
| 三阶循环恒等式 | [RootThree](RootThree.lean)、[RatThirdFinal](RatThirdFinal.lean) | 后者允许任意非零有理系数。没有写成实系数 Lean 定理 |
| 三阶出口必丢失一分量 | [CyclicRigidity](CyclicRigidity.lean)、[RatThirdExit](RatThirdExit.lean) | 假设已满足题中给定的连接方式及分次条件 |
| 分量收费和支撑分类 | [QfSupport](QfSupport.lean)、[QfSupRotation](QfSupRotation.lean) | 局部引理。从任意程序推到全部分类情形的桥梁仍需数学证明 |
| 七个目标的上界 | [McExact](McExact.lean) 中的 `ParitySeven.witness` | 对 $N\ge 2$ 有实际构造 |
| 七个目标的精确值 | 同页 `lower`、`exactCost` 和 `alternating` | **有条件**，显式要求 `NoShorter`。它排除从免费目标库出发、移位无界的更短程序。外部有限域排除和数学归约见[复算目录](../compute/README.md) |

统一周期界和“周期最多为 2”是强弱不同的结论。检查此入口不会自动验证四辅助分界整篇论证。多个模块包含定义、通用底层定理或编译器生成的声明，文件数和声明数不能当成研究成果件数。

## 从零复算

环境为 Python 3.10 以上、Lean 4.36.0 及其自带的 `leanchecker`，无需 Mathlib。先确认 `lean --version` 与之相符，再在仓库根目录运行

```sh
python -B -X utf8 tools/replay.py QfReview
```

可以把 `QfReview` 换成 `QfPeriod` 或 `RatThirdExit` 只验一个分支。检查器按导入关系在新目录编译，开启 `-DwarningAsError=true`，执行 `leanchecker --fresh`，再从所有本地定理遍历实际逻辑依赖。结束时保留 `.local/audit/` 下的输入哈希与环境摘要，删除刚生成的临时编译缓存。只看导入关系可加 `--index-only`，这个选项不做内核验证。

[本版源码清单](../verification/QfReview.sources.json) · [依赖检查摘要](../verification/QfReview.environment.json) · [按模块统计](../verification/QfReview.counts.json)

核对摘要时看 `graph` 字段。允许的逻辑公理仅为 `propext`、`Classical.choice`、`Quot.sound`。Lean 生成的编译器递归辅助项会出现在 `flags.partialFlag`，应检查这些项是否进入定理的逻辑依赖。原命题是否与这些对象相符仍需审阅者对照定理陈述。
