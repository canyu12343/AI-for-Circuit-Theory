# 层数限制与最优解集合

层数指依赖路径上的二输入门数。并行门可以放在同一层。深度限制、全局最少门数与位宽限制是不同约束。

1. [两层综合](papers/Two-Layer-MCM.pdf) 研究少一位的代价，以及最优图需要多大的中间数。
2. [三层搜索域](papers/Three-Layer-Search.pdf) 研究保留最短图和继续构造最优程序时的精确范围。
3. [三轮与四轮的区别](papers/Three-Round-MCM.pdf) 给出增加一层就能省掉两个门的例子，并研究达到极值的目标集合。

在允许的层数内，求出一个最优解与枚举全部最优解有不同的位宽需求。不能混用这两个量词。各篇的有限计算和手证范围请以稿内声明为准。

## 复算包

[两层](evidence/Two-Layer-MCM-evidence-r2.zip) · [三层搜索域](evidence/Three-Layer-Search-evidence.zip) · [三轮差距](evidence/Three-Round-MCM-evidence.zip)

各版本自带文稿、源码和校验清单。三层搜索域的两个历史生成脚本含 Windows 磁盘可用空间检查，异平台复算前应阅读该包 README。
