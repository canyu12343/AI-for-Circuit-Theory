# 一个奇数参数就能检验两侧下界

目标表与模型见[主线](../README.md)。令 $X=2^N$。先免费给出 $1$ 和前六个目标，问剩下的 $T$ 能否在奇数参数下用五门得到，或在偶数参数下用四门得到。即使原电路先产生 $T$，删去六个目标各自首次出现的一门，其余节点也能在这个更宽松的问题中复用。优化方向从头至尾都是求最少加减门数。

## 最新的单点归约

| 问题 | 只需的有限排除 | 可推出的最优门数 | 归约 |
|---|---|---|---|
| 七目标 | [$N=1$，五门 51 类](../verification/seven-one.json) | 偶数 $N>128$ 为 11，奇数 $N>480$ 为 12 | [Seven.pivot_test](../lean/FsThreshold.lean) |
| 四目标 | [$N=11$，五门 51 类](../verification/quartic-eleven.json) | 偶数 $N>288$ 为 8，奇数 $N>864$ 为 9 | [Quartic.pivot_test](../lean/FsThreshold.lean) |

四目标的前三个值为 $2X-1,2X+15,2X+11$，余项为 $363-122X-20X^2-88X^3+32X^4$。给出前三项和 1 后做同样的五门排除。每个实例选一个奇数点，若大参数处能再省一门，提升后将得到该奇点被排除的五门以内方案。偶数侧假设能省一门时，允许一次跨奇偶的转移代价。两侧的构造另有独立上界。

[七目标偶数补算](../verification/seven-even.json) 检查 $2,4,\ldots,192$ 全部 96 个参数，每个有 14 类。利用 $N\bmod 2H$ 代换，仅需 74 个剩余类任务，实际查询 880 行，覆盖 1,344 个参数与类的组合。按先后次序，$H=61$ 覆盖 1,318 项，$H=73$ 补足 26 项。这项补算没有作为单点归约的假设。

~~~sh
python -B -X utf8 topics/stability/residues/evidence.py
python -B -X utf8 topics/stability/residues/run.py --out .local/seven1 --family 7 --start 1 --stop 1 --rings 61
python -B -X utf8 topics/stability/residues/evidence.py seven-one --compare .local/seven1
python -B -X utf8 topics/stability/residues/run.py --out .local/four11 --family 4 --start 11 --stop 11 --rings 61
python -B -X utf8 topics/stability/residues/evidence.py quartic-eleven --compare .local/four11
python -B -X utf8 topics/stability/residues/run.py --out .local/seven2 --family 7 --parity 0 --stop 192 --rings 61 73 --jobs 2
python -B -X utf8 topics/stability/residues/evidence.py seven-even --compare .local/seven2
python -B -X utf8 tools/replay.py FsReview
~~~

单独运行 [evidence.py](evidence.py) 只核对记录和覆盖关系。重跑 [run.py](run.py) 后再用 `--compare` 才核对了新的 C++ 计算。内核证明的另一条路线把递归归约为 [275 个任务](../lean/FsDualCases.lean)，[两个任务清单](../lean/FsBothJobs.lean)仍是显式条件。51 类的拓扑压缩和 275 项的反向递归来自不同枚举。不要把其中一个计数当作另一个的验收结果。

## 较早的双点方法

| 有限前提 | Lean 内部已经证明的推论 | 核对入口 |
|---|---|---|
| 仅 $N=1$ 的 51 类全部排除 | $N=1$ 的最少门数为 12 | [at_one](../lean/FsOne.lean) |
| 同一个前提 | 结合一个大偶数的构造，对 $N>26880$，偶数恰 11 门，奇数恰 12 门 | [seed_exact](../lean/FsSeed.lean) |
| 再加 $N=2$ 的 14 类全部排除 | 奇数 $N>1512$、偶数 $N>335$ 时分别恰 12、11 门 | [two_probes](../lean/FsTwo.lean) |

表中“有限前提”是外部检查应证明的内容。精确定义是 Lean 的 `Seed` 和 `EvenSeed`，分别否定一项 [Back](../lean/FsTrim.lean) 递归。递归与下文公式的对应由数学论证和检查程序支持。这里没有把 C++ 运行结果当成公理，也没有在 Lean 内核中完成最后的枚举。第一条推到第二条只用全局的四辅助转移定理，无须把大参数的电路直接送到有限环。第三条使用带免费输入的另一套提升。

## 复算

在仓库根目录运行。需要 Python 3.10 以上、支持无符号 128 位整数的 g++ 和 C++17。Lean 部分使用 4.36.0。不要关闭断言。

~~~sh
python -B -X utf8 topics/stability/residues/control.py
python -B -X utf8 topics/stability/residues/run.py --out .local/probes --stop 2 --rings 61 --jobs 2
python -B -X utf8 topics/stability/residues/run.py --out .local/probes --stop 2 --rings 61 --report
python -B -X utf8 tools/replay.py FsTwo
~~~

第一个命令重新生成表格，对照独立按有序图枚举的结果，并要求 $N=2$ 的已知五门构造通过第 46 类。第二个命令从头计算，若目录已有记录则核对输入和日志摘要后续算。需要独立重跑时指定新的空目录。第三个命令只读检查点，再次核对参数、实际模数、免费输入值、目标值、行号序列和日志哈希。最后一个命令从源代码复核 72 个 Lean 模块。

[本轮搜索记录，略去时间](../verification/seeds.json) · [Lean 输入哈希](../verification/FsTwo.sources.json) · [环境审计](../verification/FsTwo.environment.json)

| $N$ | $T\bmod M$ | 单项数 | 二项和数 | 三项和的轨道数 | 排除类数 |
|---|---:|---:|---:|---:|---:|
| 1 | 285973025227178009 | 855 | 347457 | 724647 | 51/51 |
| 2 | 18016606664000355 | 855 | 347457 | 724894 | 14/14 |

## 为什么覆盖了所有接线

取 $M=(2^{61}+1)/3=768614336404564651$。移位与变号都落在 $G=\{2^i\bmod M:0\le i<122\}$，因为 $2^{61}=-1\bmod M$。带符号负移位也适用。令 $R$ 为各免费输入乘 $G$ 的并集，再加入零。令 $P=R+R$、$D=P+R$。这些集合在 $G$ 作用下封闭。

从一个目标反向追踪。每一步选一个需求值，指定产生它的一门，以它的两父替换这个值的全部需求。到底时所有需求由免费输入给出。这正是 `Back` 的方向。从底往上读，给每个被替换的需求接到同一输出，先前提出的未替换需求继续保留，得到每门都被使用的一张有向无环图。允许相同的数值有多个生产者。若门数不足，可插入 $2^{-1}z+2^{-1}z$ 补齐。

记门数为 $g$，由免费输入直接占用的父输入位置数为 $p$，每次出现分别计。内部边有 $2g-p$ 条。除输出外，每门选一条通向消费者的边，共 $g-1$ 条。按拓扑逆序重标定每门，使被选边的乘子为 1。其余内部边只剩 $f=g+1-p$ 个乘子 $u_j\in G$。端口的乘子由 $R$ 吸收。

每个端口 $i$ 向输出展开。用二进制向量记录一路经过的未选边，得到掩码集合 $S_i$。同一端口的不同路径首次分叉时至少有一条未选边，且路径不再返回分叉点，因此不会得到相同掩码。于是必须有

$$
T=\sum_{i=1}^p L_i x_i,\qquad L_i=\sum_{m\in S_i}\prod_{j=1}^f u_j^{m_j},\qquad x_i\in R .
$$

同一门的两个初始端口有相同的路径列表，所以可把相同系数的一对移到最前。变量换序、同一位在所有掩码中取反、去掉单端口的公共因子、端口换序均保留必要条件。取反对应取逆和提取公共群元素。[生成器](../peer/atlas4/shape_gen.py) 按无序父对生成，[独立检查](../peer/atlas4/four_check.py) 从有序父对出发，在自由交换群内核对每条路径的重标定。先后得到 155、2073 张有序有效图，压缩成 [14、51 类](mask_data.hpp)。

## 如何查每一类

令 $\kappa(x)$ 为 $Gx$ 的最小非负代表。任取非零的一项可把三项和整体除以该项的群乘子，所以生成 $\kappa(D)$ 只需将一个原始输入与 $P$ 相加再取代表，另加零。类似地，$w\in P+P$ 当且仅当 $\kappa(w)$ 出现在 $\{\kappa(p+q):p\in\kappa(P),q\in P\}$ 中。实际检查会合并多个这样的查询。

| 端口数 | [verify.cpp](verify.cpp) 检查的集合 |
|---:|---|
| 6 | $D+D$ |
| 5 | 四门时查 $P+D$。五门时 $j=2,3,4,5$ 个端口共用 $h=1+u$，分别查 $hP+D,\ hD+P,\ h(P+P)+R,\ h(D+P)$ |
| 4 | 每组系数查 $lP+mR+nR$，相同系数可先合并 |
| 3 | 查 $lP+mR$ |
| 2 | $T\ne0$ 时，查公共系数是否属于 $\{T/p:0\ne p\in P\}$ |

程序遍历内部乘子。两端口时，只有直接检查置换保持掩码多重集以后才给变量排序。每次求逆均乘回验证，零单独处理。若 $T$ 在环中为零，保守保留全部类。预过滤表会对每个插入值反查，阳性还要在排序表中精确匹配。结论以最后一行 `remaining` 为准，前面的部分查询延后到共享批次执行。若出现命中，只表示此模数未排除，不能据此断言存在整数电路。

`--family 4`、`--family 6`、`--rings 73` 和扩大参数范围可用于其他实验。较早的双点方法只用默认目标表、`--rings 61` 和 `--stop 2`，没有把其他实验的全部参数算作已证。
