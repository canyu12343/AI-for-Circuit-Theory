# 一般图上的四辅助起点与斜率族的极限

记 $M\ge1$ 为目标多项式的系数高度界，各目标满足原有的有效性条件。令

$$
 L=\lfloor\log_2(33M)\rfloor .
$$

**四个辅助门时，$N>222L$ 足以提升，公共分母满足 $0<|q|\le135$。** 例如 $M=1$ 时要求 $N>1110$，$M=2$ 时要求 $N>1332$。这是一般目标族的充分条件，无需单输出投影、七目标特有的系数排列或额外的秩假设。$N'$ 的专化只需目标仍有效且满足整除条件，无需控制 $|(N'-N)/q|$。

下文接续 [一般 $k$ 的两标签赋值论证](cyclic-sharper.md)。一般 $k$ 可取

$$
 L_k=\lfloor\log_2(M(2^{k+1}+1))\rfloor,\qquad
 N>L_k\max(2B_k,E_{k+1}),
$$

其中 $B_k$ 是区间矩阵界，$E_n=\sum_{a=0}^n\binom na D'_a$ 是每行至多一个超额位置的界。四辅助时 $B_4=135$，$E_5=194$。下面把原来消耗 $270L$ 的稀疏分支减到 $222L$。另一分支只用 $194L$，保持不变。

## 1. 提升中需检查的行列式

设辅助移位为 $u$，每一条需要保持的近项关系写成

$$
 a\cdot u=Nc-b,\qquad
 a_j\in\{-1,0,1,2\},\qquad -L\le b\le 2L .
$$

这里 $c$ 与原始指数中 $N$ 的系数符号相反，$b$ 是近项残差的相反数。斜率 $v$ 要满足 $a\cdot v=qc$。在稀疏分支中，有一条指定的行 $p$，其辅助系数至少一个非零，且

$$
 |b_p|+L\sum_j |a_{pj}|\le 2L .
$$

固定这条行，取包含它的最大阶非零系数子式。记选中的列为 $A$，阶数为 $r$。附加任意一行后，其他每个系数列与 $A$ 拼成的行列式都为零，因为否则交换前两行就有含指定行的更高阶非零子式。由线性关系得到

$$
 \det[b,A]=N\det[c,A].
$$

只需对每种附加行证明 $\det[c,A]=0$，原来的余子式构造即给出 $q$ 及全部斜率，同时 $0<|q|\le B_r\le135$。若 $r\le3$，沿指定行展开有 $|\det[b,A]|\le2LB_3=54L$。只剩下 $r=4$。

若一个辅助列在指定行以外的四行中取过 $0$ 或 $1$，即称该列有内点。其余位置仍允许任意区间内的整数。接下来分别估计四阶余子式中有一个和两个内点列的情形。

## 2. 一个内点列时的 $117$ 界

设四阶矩阵为 $F$，各列有正权重 $w_j$，每项落在 $[-w_j,2w_j]$，权重积为 $P$。指定列权重为 $1$，有一项为 $0$ 或 $1$。令 $C=2F-\mathbf1 w^\mathsf T$。行列式对秩一修正呈仿射函数，因此

$$
 3\det(2F)=2\det C+\det(C+3\mathbf1w^\mathsf T).
$$

对 $C$ 中其余三列，分别提出 $3w_j$，再由多重线性把每个取值在 $[-1,1]$ 内的列归约到符号列。指定列的绝对值至多为 $3$，其中至少一个位置至多为 $1$。按这列展开，以三阶符号行列式界 $4$ 得

$$
 |\det C|\le(1+3+3+3)\cdot4\cdot27P=1080P .
$$

另一项由加边恒等式

$$
 \det(C+3\mathbf1w^\mathsf T)
 =\det\begin{pmatrix}
 1&-3w^\mathsf T\\
 \mathbf 1&C
 \end{pmatrix}
$$

化到五阶。对其余三列同样提出 $3w_j$ 并归约到符号列。因此只需估计四列全是符号，特殊列 $x$ 满足 $|x_i|\le3$ 且某个 $|x_j|\le1$ 的五阶行列式 $D$。

记 $x_j$ 的余子式为 $d$。若 $d\ne0$，四阶符号行列式都可被 $8$ 整除，将其后三列各减去第一列即知。把 $x_j$ 分别增加和减少 $2$，两个新行列式绝对值都不超过 $3\cdot48=144$。因此

$$
 |D|+2|d|\le144,\qquad |D|\le128 .
$$

若 $d=0$，把特殊列提出因子 $3$ 后也归约到符号列。此时证明全符号行列式绝对值至多为 $32$。反设大于 $32$，对其他任意一列 $y$，将特殊列换成 $x-y$ 或 $x+y$。在去掉第 $j$ 行后的四个位置，若 $x$ 与 $y$ 的相同位置数或不同位置数至多为一，则展开只剩至多一个系数绝对值为 $2$ 的贡献，第 $j$ 行因 $d=0$ 不贡献。四阶符号界为 $16$，矛盾。因此相同与不同各有两个位置。将四个位置分成两对且忽略组序，只有三种分法，故四个 $y$ 列中有两列在这四个位置上相同或互为相反数。两列作差或作和后也只剩至多一个系数绝对值为 $2$ 的贡献，仍与 $32$ 矛盾。乘回因子 $3$ 也仅为 $96$。

由此得 $|\det(C+3\mathbf1w^\mathsf T)|\le128\cdot27P=3456P$。代回得

$$
 |\det F|\le\frac{2\cdot1080+3456}{3\cdot16}P=117P.
$$

## 3. 两个内点列时的 $105$ 界

在四阶矩阵 $[w,x,y,z]$ 中，$w_i\in[-R,2R]$，其他三列为 $[-1,2]$ 中的整数，$x,y$ 各有一项属于 $\{0,1\}$。取定两项内点，交换行后可设第一项在第一行，第二项在第一行或第二行。

其余各项只需检查端点 $\{-1,2\}$。具体说，若 $r\in\{-1,0,1,2\}$，取 $h_n(r)=2$ 当 $n\le r$，否则 $h_n(r)=-1$。则 $h_0(r)+h_1(r)+h_2(r)=3r$。整列同时变换，保留指定内点不动，逐列应用多重线性即可。这个步骤没有改变内点指定位置。

记 $m_1,\ldots,m_4$ 为第一列的四个带符号余子式，只依赖于 $x,y,z$。设 $S(a)=\max(-a,2a)$。则

$$
 |\det[w,x,y,z]|\le R\max\left(\sum_i S(m_i),\sum_i S(-m_i)\right).
$$

直接检验两种位置，每种 $16^3=4096$ 组整数列。两项内点在同行时右侧常数最大为 $99$，不同行时最大为 $105$。下面的独立复算只用整数加减乘和比较。Lean 定理只使用两种情形统一的 $105$ 界。

~~~python
from itertools import product

def choices(mark):
    return list(product(*[(0, 1) if i == mark else (-1, 2) for i in range(4)]))

def bound(x, y, z):
    p = lambda i, j: x[i]*y[j] - x[j]*y[i]
    m = []
    for i in range(4):
        a, b, c = [j for j in range(4) if j != i]
        m.append((-1)**i * (p(a,b)*z[c] - p(a,c)*z[b] + p(b,c)*z[a]))
    return max(sum(max(-s*t, 2*s*t) for t in m) for s in (1, -1))

for row in (0, 1):
    print(max(bound(x, y, z) for x, y, z in
              product(choices(0), choices(row), choices(None))))
~~~

因此两个内点列使行列式绝对值至多为 $105R$。在 §4 删除残差列时取 $R=1$，其余时候取 $R=L$。

## 4. 模 3 排除与稀疏行展开

若 $3\mid\det[c,A]$，沿指定行用原 $135$ 界得 $|\det[b,A]|\le270L$。一个非零的 $\det[c,A]$ 需要 $3N\le270L$，在 $N>222L$ 时不可能。

以下假设 $3\nmid\det[c,A]$。不含内点的辅助列在指定行以外都模 $3$ 同余于 $-1$。故不含内点的列至多两条，否则这三列在模 $3$ 下张成的空间至多二维。指定行上系数为零的辅助列至少两条，其中至多一条没有内点，否则两列模 $3$ 完全相同。

于是可选有内点的列 $x$ 且 $x_p=0$。另选有内点的列 $y\ne x$，可使 $|y_p|\le1$。若某辅助列在指定行的绝对值为 $2$，其他三列在指定行的系数全为零，这三列中至少两列有内点。若没有这种列，任意第二条有内点的列都满足条件。

沿指定行展开。删除 $x$ 的项为零，删除 $y$ 的项只需一个内点列界 $117L$。其余项都保留两个内点列。于是

$$
 \begin{aligned}
 |\det[b,A]|&\le105\left(|b_p|+L\sum_j |a_{pj}|\right)
                      +(117-105)L|y_p|\\
             &\le210L+12L=222L.
 \end{aligned}
$$

当 $N>222L$ 时，恒等式 $\det[b,A]=N\det[c,A]$ 强迫 $\det[c,A]=0$。这完成四辅助分支。

## 5. 为什么同一套宽约束无法再降低系数

对任意正整数 $L$，取 $N=222L$ 和

$$
 u=L(69,69,189,212).
$$

下面五行满足 $a\cdot u=Nc-b$。每行的残差 $-b$ 均在 $[-2L,L]$，首行即一条稀疏关系。

| $a_1$ | $a_2$ | $a_3$ | $a_4$ | $c$ | $b/L$ |
|---:|---:|---:|---:|---:|---:|
| 1 | −1 | 0 | 0 | 0 | 0 |
| 1 | 2 | −1 | 2 | 2 | 2 |
| 2 | 2 | 1 | 2 | 4 | −1 |
| 2 | 2 | 2 | −1 | 2 | 2 |
| −1 | −1 | 2 | 2 | 3 | 2 |

若有斜率，首行给出 $v_1=v_2$。将后四行的斜率等式依次乘 $42,-48,26,19$ 并相加，左边恰为零，右边为 $q$，与 $q\ne0$ 矛盾。这个例子精确给出稀疏分支使用的全部近项约束族的边界。没有主张这些行可以同时出现在一张电路中，也没有据此给出实际最小起点。后续若希望再压低系数，需要进一步利用可实现行之间的约束，或改变提升方法。

## 6. Lean 4 入口

一般 $k$ 的模块为 `CyclicSharper`，四辅助最终模块为 `CyclicSharperExact`，其中包含统一入口 `Breakpoint.Sharper.Exact.general_program`。直接使用四辅助结论可写成

~~~lean
import CyclicSharperExact

namespace Breakpoint

example {W : List PolyZ} {a : PolyZ → Int} {N M : Nat}
    (h : Valid W N a) (bound : ∀ p∈W, Height p M)
    (m : 1 ≤ M) (late : 222 * (33*M).log2 < N) (c : demand W a 4) :
    ∃ q : Int, q ≠ 0 ∧ q.natAbs ≤ 135 ∧ ∃ G : Cells,
      Formal G ∧ G.length ≤ W.length + 4 + 1 ∧ ∀ p∈W, lifted p N q ∈ G := by
  have t : Sharper.Exact.onset M < N := by
    rw [(Sharper.Exact.four_constants M).2]
    exact late
  exact Sharper.Exact.program h bound m t c

end Breakpoint
~~~

主要证明的位置如下。

| 内容 | 定理 |
|---|---|
| 稀疏关系与受限斜率二分 | `Sharper.rates` |
| 先把全部目标放入集合的赋值不变量 | `Sharper.stable_plan` |
| 仅一个坐标可超出通常界的私有斜率 | `Sharper.Restricted.align` |
| 一内点列的 $117$ 界 | `Sharper.interior_minor` |
| 二内点列的 $105$ 界 | `Sharper.TwoMark.table`、`Sharper.TwoMark.two_interior` |
| 剩余行模 $3$ 与 $222$ 界 | `Sharper.Exact.pivot_four`、`Sharper.Exact.sparse_solve` |
| 四辅助提升与同余传递 | `Sharper.Exact.program`、`Sharper.Exact.periodicity` |
| 旧约束族的边界例子 | `Sharper.Four.example_sparse`、`Sharper.Four.no_broad_rates` |

全部定理都在 `Breakpoint` 命名空间下。为区分中间结果，`Sharper.Four` 保留了只用一个内点列的 $234L$ 版本和边界例子。最终 $222L$ 版本的命名空间是 `Sharper.Exact`。一个内点列在后续证明中依旧需要，因而 `CyclicSharperSign`、`CyclicSharperInterior` 是最终版本的依赖。

从仓库根目录可复核 [QfOnset](../lean/QfOnset.lean)，该入口把上述参数接到真实的最优门数和统一周期定理。

~~~sh
python -B -X utf8 tools/replay.py QfOnset
~~~

[CyclicSharperTwoMark](../lean/CyclicSharperTwoMark.lean) 的有限检验分成十六个小引理，每个引理在内核中归约两种位置。上面的 Python 复算是另一项检查。[本版输入清单](../verification/QfOnset.sources.json) · [内核与依赖审计](../verification/QfOnset.environment.json)
