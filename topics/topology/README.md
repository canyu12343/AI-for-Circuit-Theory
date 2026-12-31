# 拓扑与路径

- [固定连线的深度问题](fixed.md) · [审阅稿](papers/Depth-Three-MCM.pdf)。在连线已定的模型下，三层就可能强制指数级的位宽。自由重接线时结论不能直接套用。
- [路径下界与反例](paths.md) · [审阅稿](papers/Two-Paths.pdf)。先核对常数 178957613 的六门构造，再检查下界的假设。

各篇中间结果与渐近推广的证据等级有差别。请结合正文的验证范围阅读。

## 形式化分支

| 论题 | 可复算源码 |
|---|---|
| 深度约束何时迫使移位有界 | [一般情形](evidence/Depth-Finiteness-Lean.zip) · [单向移位](evidence/Depth-Left-Lean.zip) |
| 三层接线的超多项式位宽 | [参数族](evidence/Width-Thresholds-Lean.zip) |
| 稀疏目标的最优图何时只能是森林 | [森林结构](evidence/Sparse-Forests-Lean.zip) |

另外两份是相关的组合归约，和上表的位宽结论分开。见[三边着色与两层目标](reductions/Depth-Two-Lean.zip)及[部分拉丁方与等差数列覆盖](reductions/Arithmetic-Progressions-Lean.zip)。请按各自 README 中明确列出的定理范围使用。
