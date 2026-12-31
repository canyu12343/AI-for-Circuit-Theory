# 位宽与右移

想做精确综合，最直接的限制是只允许和目标一样宽的中间系数。有些最短程序会因此全部消失。

| 主题 | 中文阅读入口 | 审阅稿 |
|---|---|---|
| 两辅助常数的八项联合安全界 | [联合定理、表格和验证边界](joint.md) | [All Widths](papers/A03-All-Widths.pdf) |
| 25 位、27 位任意辅助对及最短图 | [四组具体实例](right-shifts.md) | [Right Shifts](papers/A03-Right-Shifts.pdf) |
| 八个目标的多项资源交换 | 两个版本的目标和资源阈值需按各自的定义读取 | [Eleven Gates](papers/Eleven-Gates.pdf) · [One Bit Off](papers/One-Bit-Off.pdf) |

主线问的是能否保留至少一个最优程序。对于 $n$ 个非平凡目标且最少门数不超过 $n+2$，存储幅值的 $3w-7$ 位界从 $w\ge 11$ 起成立。八项同时使用的联合版本从 $w\ge 14$ 讨论。要求保留全部最优解、限制深度或固定连线，都会改变问题。

历史复核记录按稿件版本区分，中文导读出现的内部文件名是原版证据的定位信息。归档范围见[验证索引](../../memory/verification.md)。

## 已校验归档

- [八项联合定理及 Lean 源码](evidence/A03-All-Widths.zip) 约 27.2 MiB。内含大量生成的小型分支，整体打包以免散落上万份文件。
- [八目标的 11 门权衡](evidence/Eleven-Review.zip) · [八目标的位宽代价](evidence/Four-Layer-Review.zip)。
- [三辅助的具体下界实例](evidence/Quartic-Witness.zip) 讨论 22 个目标的构造。不能由这个实例推出一般三辅助情形的精确上界。

解压后先看各自的 README。联合包没有收录右移专题中的所有附属计数实验。
