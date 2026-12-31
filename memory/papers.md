# 论文与审阅稿索引

这里收录项目撰写的研究稿和在研版本。相近标题、分拆稿与不同版本可能有大段重合。这里不以 PDF 数量计成果，不把题名所述结论当作已经独立验收。第三方论文不在仓库内。

[回到首页](../README.md) · [当前稳定性证明与复算](../topics/stability/lean/README.md) · [证据范围](verification.md)

## [稳定性与数字间距](../topics/stability/README.md)

新增中文证明可直接在网页中核对。[四辅助分界](../topics/stability/papers/projection-zh.md)讨论最优值，[一般门槛](../topics/stability/papers/tighter-zh.md)给出较小的充分界，[单点归约](../topics/stability/residues/README.md)列明有限前提，[位级复用](../topics/stability/papers/wires-zh.md)和[六组电路](../topics/stability/rtl/README.md)说明不同成本下的差异。

| 研究问题 | 页数 | 审阅提示 |
|---|---:|---|
| [数字间距的精确界](../topics/stability/papers/Sharp-Radix.pdf) | 12 | 无辅助门的起点 |
| [三个辅助门时最优实现的奇偶变化](../topics/stability/papers/Three-Auxiliary-Parity.pdf) | 15 | 成本可不变，达到该成本的图仍可改变 |

## [位宽与右移](../topics/widths/README.md)

| 研究问题 | 页数 | 审阅提示 |
|---|---:|---|
| [精确 MCM 的八项联合界](../topics/widths/papers/A03-All-Widths.pdf) | 79 | 按原文区分保留一个解与保留全部解 |
| [最优电路中被迫出现的右移](../topics/widths/papers/A03-Right-Shifts.pdf) | 61 | 25 位和 27 位实例的详细证明 |
| [十一门和三个阈值](../topics/widths/papers/Eleven-Gates.pdf) | 21 | 查对齐项成本模型 |
| [移位项少一位的影响](../topics/widths/papers/One-Bit-Off.pdf) | 41 | 八目标实例的另一项资源权衡 |
| [两辅助的系数与对齐位宽](../topics/widths/papers/Coefficient-Alignment.pdf) | 86 | 早期独立长稿，与联合定理有重合。原文件标为在研 |
| [强制长右移的辅助对数目](../topics/widths/papers/Simultaneous-Pairs.pdf) | 37 | 同时计数与单一极端例有不同量词 |
| [移位加减图覆盖的 3k 指数](../topics/widths/papers/Rank-Covers.pdf) | 20 | 研究无界移位下的覆盖计数 |
| [何时必须减掉移位输入](../topics/widths/papers/Reverse-Subtraction.pdf) | 30 | 关注最优电路中减法的方向 |
| [九目标与无界最优图](../topics/widths/papers/SmallRays.pdf) | 27 | 区分某个最优解和所有最优解 |
| [稀疏乘数之间的加法器共享](../topics/widths/papers/Sparse-Multipliers.pdf) | 23 | 稀疏目标允许的共享结构 |
| [至多五个辅助门的最优图有限性](../topics/widths/papers/Five-Helpers.pdf) | 49 | 主张全部最优数值解有界，需复查证明范围 |

## [层数与门数](../topics/layers/README.md)

| 研究问题 | 页数 | 审阅提示 |
|---|---:|---|
| [三层电路的位宽与刚性](../topics/layers/papers/Three-Layer-Search.pdf) | 72 | 受深度约束的最优解 |
| [何时可以省掉两个加法器](../topics/layers/papers/Three-Round-MCM.pdf) | 64 | 三轮版本的极值集合 |
| [两层电路少一位的代价](../topics/layers/papers/Two-Layer-MCM.pdf) | 27 | 两层版本的构造与下界 |
| [不同深度的精确门数](../topics/layers/papers/Depth-Frontier.pdf) | 33 | 把深度限制作为成本曲线的参数 |

## [指定拓扑与判定复杂性](../topics/topology/README.md)

| 研究问题 | 页数 | 审阅提示 |
|---|---:|---|
| [固定拓扑在三层处的字长增长](../topics/topology/papers/Depth-Three-MCM.pdf) | 36 | 连线已经指定 |
| [固定乘数的层数和规模下界](../topics/topology/papers/Two-Paths.pdf) | 40 | 两条路径的比较 |
| [固定接线的二层网表](../topics/topology/papers/Depth-Two.pdf) | 37 | 区分指定连线与自由综合 |
| [对数稀疏度下的最优加减森林](../topics/topology/papers/Sparse-Shift-Add.pdf) | 25 | 森林结构与一般有向无环图须分开看 |
| [位宽分界与短证书](../topics/topology/papers/Width-Thresholds.pdf) | 71 | 区分判定复杂性与最优解结构 |
| [算术级数覆盖的强 NP 完全性](../topics/topology/papers/AP-Covers.pdf) | 19 | 组合归约中的独立子问题 |
| [算术级数划分的找解与计数](../topics/topology/papers/XCAP.pdf) | 25 | 注意覆盖和划分的差别 |

## [循环移位及精确恢复](../topics/cyclic/README.md)

| 研究问题 | 页数 | 审阅提示 |
|---|---:|---|
| [循环恢复的第四个通用倍数](../topics/cyclic/papers/Fourth-Multiplier.pdf) | 12 | 延续循环恢复问题 |
| [循环移位加减电路的精确恢复](../topics/cyclic/papers/Cyclic-Recovery.pdf) | 20 | 先读这份稿件，注意取模与精确数值的区别 |
| [中间轨道强制的位宽](../topics/cyclic/papers/Observed-Width.pdf) | 13 | 保留指定中间状态所需的表示范围 |

## [加法链](../topics/addition-chains/README.md)

| 研究问题 | 页数 | 审阅提示 |
|---|---:|---|
| [有界扇入加法链的长度和深度](../topics/addition-chains/papers/Addition-Chains.pdf) | 83 | 与免费移位模型分开 |
| [二进制加法链最大长度的第三项](../topics/addition-chains/papers/Binary-Third-Term.pdf) | 14 | 渐近结论须连同文献前提审阅 |

## [组合数学](../topics/combinatorics/README.md)

| 研究问题 | 页数 | 审阅提示 |
|---|---:|---|
| [Langford 与 Skolem 配对序列的增长常数](../topics/combinatorics/papers/Pairing-Growth.pdf) | 25 | 独立组合问题，和电路下界分开审阅 |

## [历史版本](../topics/versions/README.md)

| 研究问题 | 页数 | 审阅提示 |
|---|---:|---|
| [两层电路的另一稿](../topics/versions/papers/Two-Layer-variant.pdf) | 27 | 当前稿见层数专题 |
| [三层精确综合初稿](../topics/versions/papers/Depth-Three-v1.pdf) | 24 | 后续推广见层数专题的不同深度门数 |
| [覆盖指数短稿](../topics/versions/papers/Rank-preliminary.pdf) | 12 | 长稿见位宽专题 |
| [二层指定接线的另一稿](../topics/versions/papers/Depth-Two-variant.pdf) | 37 | 主稿见固定拓扑专题 |
