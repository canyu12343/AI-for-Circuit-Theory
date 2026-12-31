# AI-for-Circuit-Theory

这里研究如何用更少的加法器，让同一输入同时乘上多个固定常数。核心问题是，当综合工具限制移位或中间数的位宽时，怎样知道它还保留了真正的最优解？

**新结果** · [四辅助门的精确分界](topics/stability/papers/projection-zh.md) · [充分门槛的改进](topics/stability/papers/tighter-zh.md) · [单点检验](topics/stability/residues/README.md) · [位级复用定理](topics/stability/papers/wires-zh.md) · [电路和实测结果](topics/stability/rtl/README.md)

**中文入口** · [论文目录](memory/papers.md) · [当前 Lean 证明](topics/stability/lean/README.md) · [历史 Lean 工程](topics/formal/README.md) · [当前研究](topics/stability/README.md) · [项目记忆](memory/README.md) · [证据标记与复算](memory/verification.md) · [下一步](memory/open.md)

| 从哪个问题读起 | 主要内容 | 阅读建议 |
|---|---|---|
| [扩大数字间距会改变最优门数吗？](topics/stability/README.md) | 参数化多常数乘法、四辅助分界和奇偶振荡 | 本轮主线。先看七目标的两个电路，再看为什么不能更短 |
| [综合器可以安全地限制到多少位？](topics/widths/README.md) | 两辅助精确界、对齐临时量、强制右移、八目标实例 | 关心全局最优性和搜索空间时先读 |
| [限制层数后会怎样？](topics/layers/README.md) | 两层、三层、全部最优解与深度代价 | 区分保留一个解和保留全部解 |
| [如果不能改接线呢？](topics/topology/README.md) | 固定拓扑、乘法器的路径下界与反例 | 固定接线可能使所需位宽大幅增加 |
| [翻倍也计费的加法链](topics/addition-chains/README.md) | 经典加法链的第三项研究 | 独立模型，仍有待复审的渐近论证 |

## 阅读前的约定

从常数 1 出发。一个二输入门完成一次加法或减法，允许重复输入和任意扇出。乘除二的整数次幂、变号与精确取奇部不另计门。每个不同的非平凡目标至少需要一个门。若共有 $n$ 个这样的目标，最少门数为 $n+k$，就称多出的 $k$ 个为辅助门。各专题有额外限制时在文中单列。

这是数学成本模型。门数、系数位宽、数据通路位宽、逻辑深度、FPGA LUT 和 ASIC 面积反映不同成本。仓库中的稿件供研究复核，包含 AI 辅助推导、精确计算和 Lean 4 证明。不同版本可能覆盖相同结论，不按文件数量统计成果。文献优先权与正式同行评议均需另行确认。

## 仓库组织

- `topics/` 按数学问题保存中文说明、审阅稿、代码和可供复查的证据。
- `memory/` 记录结论的条件、证明进度、关键选择和仍需验证的问题。恢复研究从这里读起。
- `tools/` 放置仓库级校验工具。各课题的执行方法写在对应目录中。

本仓库只收录可分发的项目材料。第三方原文通过链接引用。编译缓存、运行环境、设备配置、私人记录与未整理的临时输出不随仓库发布。
