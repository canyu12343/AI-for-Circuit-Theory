# 位宽与右移

想做精确综合，最直接的限制是只允许和目标一样宽的中间系数。有些最短程序会因此全部消失。

| 主题 | 中文阅读入口 | 审阅稿 |
|---|---|---|
| 两辅助常数的八项联合安全界 | [联合定理、表格和验证边界](joint.md) | [All Widths](papers/A03-All-Widths.pdf) |
| 25 位、27 位任意辅助对及最短图 | [四组具体实例](right-shifts.md) | [Right Shifts](papers/A03-Right-Shifts.pdf) |
| 八个目标的多项资源交换 | 两个版本的目标和资源阈值需按各自的定义读取 | [Eleven Gates](papers/Eleven-Gates.pdf) · [One Bit Off](papers/One-Bit-Off.pdf) |

主线问的是能否保留至少一个最优程序。对于 $n$ 个非平凡目标且最少门数不超过 $n+2$，存储幅值的 $3w-7$ 位界从 $w\ge 11$ 起成立。八项同时使用的联合版本从 $w\ge 14$ 讨论。要求保留全部最优解、限制深度或固定连线，都会改变问题。

历史复核记录按稿件版本区分，中文导读出现的内部文件名是原版证据的定位信息。归档范围见[验证索引](../../memory/verification.md)。
