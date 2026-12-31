# 证据索引

| 说法 | 最低可核验内容 |
|---|---|
| 构造上界 | 给出按拓扑序排列的合法门，可代数展开并重算 |
| 数学证明 | 给出从模型到结论的推理及所有适用条件 |
| 有限排除 | 同时说明为什么有限搜索覆盖原问题，以及每个有限实例如何判断 |
| Lean 无条件结论 | 检查实际定理类型、依赖、公理和指定入口的内核重放 |
| Lean 条件结论 | 完整保留外部输入。即使条件命题通过重放，也要另外验证前提 |
| 候选加强 | 允许展示推导或试算，未验收前不改变主结论 |

## 当前可复算材料

- [改进的统一门槛](../topics/stability/verification/QfOnset.environment.json)、[单点检验归约](../topics/stability/verification/FsReview.environment.json)和[位级复用](../topics/stability/verification/BwSharp.environment.json)均从公开源码独立重建并由内核重放。有限条件必须单独验收，详见[复算说明](../topics/stability/residues/README.md)。
- [硬件实测](../topics/stability/rtl/README.md) 逐实例给出加减门、映射查找表与路径级数。已验算功能，未证明该映射全局最优。
- [四辅助分界](../topics/stability/lean/QfDichotomy.lean) 已由 50 个模块在公开副本从空构建并重放。重点看[实际逻辑依赖](../topics/stability/verification/QfDichotomy.environment.json)和完整定理类型。
- [历史九个源码组](../topics/formal/README.md) 的合并入口均从公开源码重建并重放。这里的通过只表示提交的 Lean 命题通过内核，不把未完成的课题算成闭环。
- [七目标有限域检查](../topics/stability/compute/README.md) 含 Python 驱动和两个 C++ 实现。构造和计算下界的责任分开记录。
- 早期专题的 PDF 及中文导读按研究模型归档。历史材料中提到的模块总数、日志和压缩包摘要对应当时的完整本地复算包，不代表每一项已在当前仓库内重新执行。目录内公开的证据才可直接用本仓库复算。
- 检查器的正对照应找到确实存在的电路。哈希用来识别文件版本，不能代替内容正确性证明。

## 复核原则

不把“没搜到”当成无解。精确下界需要完整的搜索空间归约。机器验证的最小对象是定理陈述及其前提，文件个数不表示覆盖程度。对任何一个精确门数都要分别找到上界和下界，逐项核对两个方向采用的模型。

## 仓库本身的完整性

在项目根目录运行 `python -B tools/verify.py`，逐个核对已登记文件的 SHA-256、压缩包 CRC 与文档相对链接。包含归档包时，每个包还保留了原始的 `SHA256.json` 或 `SHA256SUMS`。入库前逐个比对过这些内部清单。历史包没有全部重编或重做计算。不要在自己的副本上用 `--write` 代替验证。

当前可用的证据按课题列在[位宽](../topics/widths/README.md)、[稳定性](../topics/stability/README.md)、[层数](../topics/layers/README.md)和[拓扑](../topics/topology/README.md)下。部分引理和自动生成的分支被多个研究版本共用。模块数不能直接相加。
