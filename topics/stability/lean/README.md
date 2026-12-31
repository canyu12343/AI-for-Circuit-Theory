# 稳定性与奇偶振荡的 Lean 4 源码

[审阅入口](QfReview.lean) · [专题页](../README.md) · [统一周期的中文证明](../papers/uniform-period.md) · [三阶分支的中文证明](../papers/order-three.md)

## 当前建议复算的三个入口

| 入口 | 重建模块 | 证据与逻辑范围 |
|---|---:|---|
| [QfOnset](QfOnset.lean) | 84 | [审计](../verification/QfOnset.environment.json) · [输入](../verification/QfOnset.sources.json) · 从任意实际电路推出最终周期和四辅助分界，给出新的统一门槛 |
| [FsReview](FsReview.lean) | 124 | [审计](../verification/FsReview.environment.json) · [输入](../verification/FsReview.sources.json) · 含上一个入口及两族的单点条件定理 |
| [BwSharp](BwSharp.lean) | 4 | [审计](../verification/BwSharp.environment.json) · [输入](../verification/BwSharp.sources.json) · 全精度位级复用和一门增量的精确例族 |

~~~sh
python -B -X utf8 tools/replay.py FsReview
python -B -X utf8 tools/replay.py BwSharp
~~~

目标表高度上界为 $M$。在 `Breakpoint.Onset` 命名空间中，$k=0,1,2,3,4$ 时，源端充分门槛依次为 $2,5,14,54,222$ 乘以 $\lfloor\log_2((2^{k+1}+1)M)\rfloor$。源端必须严格超过门槛。见 [main_constants 与转移定理](QfOnset.lean) 和[中文手证](../papers/tighter-zh.md)。

[FsThreshold](FsThreshold.lean) 中的两项 `pivot_test` 直接以各自的 `Seed` 为前提。[FsDualCases](FsDualCases.lean) 的 `coverage` 将递归化为有限的末端测试。[FsBothJobs](FsBothJobs.lean) 给出具体表及充分性。[FsReview](FsReview.lean) 的 `pivotSeven` 和 `pivotFour` 仍分别要求 `sevenJobs` 和 `fourJobs`。末端枚举的数值结论尚未成为无条件 Lean 证明。[有限测试](../residues/README.md)中 51 类是另一路压缩，不要照编号逐项替换。下方的较早入口保留原条件和当时的门槛。

[BwCircuit](BwCircuit.lean) 的 `stable` 针对任意信号池，`stable_cost` 和 `at_most_one` 针对二输入网络。见[模型和证明](../papers/wires-zh.md)。审计中的 `SpacedBits.Carry.ctorIdx` 是 Lean 为归纳类型生成的构造器编号函数。所有定理的逻辑公理依赖均限于下方列明的三项。

## 四辅助分界的完整形式化证明

[QfDichotomy](QfDichotomy.lean) 是较早的主入口。它从 [Gap.Circuit](Circuit.lean) 上的最小门数出发，不依赖具体实例的枚举结果。[中文手证](../papers/projection-zh.md) 逐步说明对应关系。

| 定理名 | 结论 |
|---|---|
| `Breakpoint.transfer_minimum` | 源端超过 $W_k$，实际辅助门数不超过 $k\le4$。当 $k\le3$ 或两端同奇偶时，有效目的端的最优值不增 |
| `Breakpoint.clipped_three` | 两端超过 $W_3$，$\min(\mu,4)$ 相同 |
| `Breakpoint.clipped_four` | 两端超过 $W_4$ 且同奇偶，$\min(\mu,5)$ 相同 |
| `Breakpoint.exact_alternation` | 给定一次跨过四辅助预算的观测且便宜端超过门槛，可推出以后所有有效参数严格按奇偶交替取 4、5。未假定哪个奇偶类便宜 |

`Valid` 和 `demand` 的定义见 [QfPeriod](QfPeriod.lean)。[QfMinimum](QfMinimum.lean) 证明了最小值存在且等于目标数加上 `extra`，包括目标表为空的情况。[QfFour](QfFour.lean) 处理偶数位移。证明所需的同余条件、宽度条件和出口形状均由源端的实际电路导出。

四辅助分界不使用三阶循环方程分类。两个自配门之后的联合出口可以交换乘子顺序，见 [CyclicNorm](CyclicNorm.lean) 中的 `norm_compress`。它与[出口复用](QfJoint.lean)和[按序续算](QfBypass.lean)共同处理有多个齐次后继的情况。第 4 行是“**如果**观察到跨界”的定理，具体跨界实例的有限排除单列于下。

复算入口为 `python -B -X utf8 tools/replay.py QfDichotomy`，本版 50 个依赖模块已从源码逐个构建并通过 `leanchecker --fresh`。[源码清单](../verification/QfDichotomy.sources.json) · [依赖审计](../verification/QfDichotomy.environment.json) · [模块统计](../verification/QfDichotomy.counts.json)

## 完整最优值的周期性

[QfGlobal](QfGlobal.lean) 中的 `Breakpoint.optimum_periodic` 针对固定表的完整最少门数。辅助门预算由表的系数绝对值和确定。若只有固定预算的判定要求，见 [QfPeriod](QfPeriod.lean)，该界与表长和次数无关。两者的详细条件见[证明](../papers/uniform-period.md)。

复算入口为 `python -B -X utf8 tools/replay.py QfGlobal`。[源码清单](../verification/QfGlobal.sources.json) · [逻辑审计](../verification/QfGlobal.environment.json)

## 其他入口与局部引理

| 命题 | 模块和定理 | 复核界限 |
|---|---|---|
| 从任意实际电路提升 | [QfLift](QfLift.lean) 中的 `lift_graph`、`lift_cost` | 以实际的奇部电路、目标表和高度为输入。没有给定斜率，也不要求固定拓扑 |
| 任意辅助预算的统一周期界 | [QfPeriod](QfPeriod.lean) 中的 `transfer_witness`、`periodicity` | 端到端。对每个预算判定，给出有效指标间的周期转移。周期上界通常非常大 |
| 有理直线程序与奇数电路的成本 | [DyadicRun](DyadicRun.lean)、[DyadicEquivalence](DyadicEquivalence.lean) | 处理变号、负移位、零和重复项 |
| 三阶循环恒等式 | [RootThree](RootThree.lean)、[RatThirdFinal](RatThirdFinal.lean) | 后者允许任意非零有理系数。没有写成实系数 Lean 定理 |
| 三阶出口必丢失一分量 | [CyclicRigidity](CyclicRigidity.lean)、[RatThirdExit](RatThirdExit.lean) | 假设已满足题中给定的连接方式及分次条件 |
| 分量收费和支撑分类 | [QfSupport](QfSupport.lean)、[QfSupRotation](QfSupRotation.lean) | 局部引理。现行主证明只需其中的支撑计数，其他分类可供查阅 |
| 七个目标的上界 | [McExact](McExact.lean) 中的 `ParitySeven.witness` | 对 $N\ge 2$ 有实际构造 |
| 七个目标的精确值 | 同页 `lower`、`exactCost` 和 `alternating` | **有条件**，显式要求 `NoShorter`。它排除从免费目标库出发、移位无界的更短程序。外部有限域排除和数学归约见[复算目录](../compute/README.md) |

## 三辅助与四辅助的转移

[QfTransfer](QfTransfer.lean) 已将三个辅助的稳定性接到实际电路。查看 `Breakpoint.Project.three`、`stable`、`four_loss` 和 `obstruction`。任一有效目的参数都允许负位移。预算为 4 时，这一入口保证至多多用一门，更强的同奇偶结论见上方的 `QfDichotomy`。

[QfGrade](QfGrade.lean) 逐个系数处理分次。[QfProject](QfProject.lean) 处理免费复用和零。[QfLast](QfLast.lean) 处理最后一个混合节点，特别包括两个输入相同的门。[QfCharge](QfCharge.lean) 把分摊的成本计入完整的有理电路。

复算入口为 `python -B -X utf8 tools/replay.py QfTransfer`。[源码清单](../verification/QfTransfer.sources.json) · [审计摘要](../verification/QfTransfer.environment.json)

## 四目标与七目标的加强归约

[QfCuts](QfCuts.lean) 收入两份更短的有限前提。以下两项均为**有条件的精确成本**。给定的数字是充分门槛。

| 实例 | 形式化命题 | 成本与仍需复查的输入 |
|---|---|---|
| 原七目标 | [FsCompact](FsCompact.lean) 中的 `compact_exact` | 偶 $N>335$ 用 11 门，奇 $N>1512$ 用 12 门。只需对 $p=43$ 排除 4 门和 5 门两个预算 |
| 四目标四次第一例 | [FsTrim](FsTrim.lean) 中的 `exact_from_trimmed` | 偶 $N>559$ 用 8 门，奇 $N>2160$ 用 9 门。需在 $(2^{61}+1)/3$ 下排除两个有限逆向搜索 |

[FsTinyMinor](FsTinyMinor.lean) 证明了所用非零分母绝对值至多 48 且不被 43 整除。[FsQuarticUpper](FsQuarticUpper.lean) 给出四目标的无条件上界。[FsTrim](FsTrim.lean) 将逆向搜索直接写成具体整数，不含“所有移位下都找不到”的无限前提。有限排除本身及 C++ 压缩算法与递归的对应仍要另查。这里的“七目标”始终指最早的 58 次目标表。

复算入口为 `python -B -X utf8 tools/replay.py QfCuts`。[源码清单](../verification/QfCuts.sources.json) · [审计摘要](../verification/QfCuts.environment.json)

## 七目标的单点归约与双点归约

[FsOne](FsOne.lean) 给出一个完全具体的有限前提 `Seed` 和 $N=1$ 的精确门数条件定理。[FsSeed](FsSeed.lean) 使用四辅助分界，仅用这个前提即可推出 $N>26880$ 的精确奇偶规律。[FsTwo](FsTwo.lean) 再加一个小偶数前提，将门槛改为奇数 $N>1512$、偶数 $N>335$。检查项均为模 $(2^{61}+1)/3$ 的 [Back 递归](FsTrim.lean)。

[外部验证器与手证](../residues/README.md) · [有限输出](../verification/seeds.json) · [FsTwo 输入清单](../verification/FsTwo.sources.json) · [FsTwo 依赖审计](../verification/FsTwo.environment.json)

运行 `python -B -X utf8 tools/replay.py FsTwo`。两项有限否定由外部穷举支持，尚未转换成内核证明。四辅助的一般转移定理不依赖这两项有限否定。

## 七目标下界的前一版归约

[FsSharp.seven_finite](FsSharp.lean) 将同一七目标的代价结论归约到三个显式的有限前提。此处用统一阈值 $N>26880$，分开时偶数只需 $N>2304$。原始数学稿的较低门槛使用了额外论证。

- 偶指数排除 `Search 53 0 4`。
- 奇指数同时排除 `Search 43 1 5` 和 `Search 53 1 5`。
- [Search 的定义](FsFinite.lean) 只在有限步内选有限下标、正负号和循环移位。允许重复父输入、零中间值和末端自由移位。
- [FsResidue](FsResidue.lean) 把二进有理数按剩余类处理。[FsProject](FsProject.lean) 和 [FsReduction](FsReduction.lean) 负责投影。[FsSeven](FsSeven.lean) 指定本例的目标表。
- 三个否定命题仍为外部输入。C++ 穷举采用了拓扑压缩。压缩器和 Lean 中直接递归之间的等价性仍须按数学证明审阅。

复算入口为 `python -B -X utf8 tools/replay.py FsSharp`。[源码清单](../verification/FsSharp.sources.json) · [审计摘要](../verification/FsSharp.environment.json)

统一周期界和“周期最多为 2”是强弱不同的结论。检查此入口不会自动验证四辅助分界整篇论证。多个模块包含定义、通用底层定理或编译器生成的声明，文件数和声明数不能当成研究成果件数。

## 从零复算

环境为 Python 3.10 以上、Lean 4.36.0 及其自带的 `leanchecker`，无需 Mathlib。先确认 `lean --version` 与之相符，再在仓库根目录运行

```sh
python -B -X utf8 tools/replay.py QfDichotomy
```

可以把 `QfDichotomy` 换成 `QfReview`、 `QfPeriod` 或 `RatThirdExit` 只验一个分支。检查器按导入关系在新目录编译，开启 `-DwarningAsError=true`，执行 `leanchecker --fresh`，再从所有本地定理遍历实际逻辑依赖。结束时保留 `.local/audit/` 下的输入哈希与环境摘要，删除刚生成的临时编译缓存。只看导入关系可加 `--index-only`，这个选项不做内核验证。

[较早的 QfReview 源码清单](../verification/QfReview.sources.json) · [依赖检查摘要](../verification/QfReview.environment.json) · [按模块统计](../verification/QfReview.counts.json)

核对摘要时看 `graph` 字段。允许的逻辑公理仅为 `propext`、`Classical.choice`、`Quot.sound`。Lean 生成的编译器递归辅助项会出现在 `flags.partialFlag`，应检查这些项是否进入定理的逻辑依赖。原命题是否与这些对象相符仍需审阅者对照定理陈述。
