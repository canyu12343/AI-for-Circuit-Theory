> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# Three linear targets and one quartic attain the parity threshold

Use the model of [Four targets](four.md). A gate adds two previously supplied values after multiplication by independent signed powers of two. The root is one. Each nonzero result can be stored up to a signed power of two, and stored values may be reused.

**Theorem.** Put $Y=2^r$, and let
$$
 \begin{aligned}
       H&=1-2Y,& J&=15+2Y,& K&=11+2Y,\\
       R&=3-2Y,& T&=R(K^2-4YH^2).
 \end{aligned}                                               \tag{1}
$$
The four targets $-H,J,K,T$ have minimum cost eight for every even integer $r>3360$ and nine for every odd integer $r>3360$. All four are primitive over $\mathbb Z[1/2]$.

The maximal degree is four. The [three-target obstruction](three.md) and the [cubic obstruction](cubic.md) show that four targets and maximal degree four are both best possible when the number of targets is minimized first.

### Computations attaining the two bounds

The first three gates form $H,\ J=16-H,\ K=J-4$. Signs are free. Expansion gives
$$
                T=363-122Y-20Y^2-88Y^3+32Y^4.              \tag{2}
$$
Primitivity follows at once from the coefficients. At $Y\ge16$ the four values are positive with $1<-H<K<J<T$. For the last inequality in this range, $32Y^4-88Y^3>24Y^4$ already dominates the remaining subtractions and $J$. All values are odd.

If $r$ is even, $X=2^{r/2}$ is a legal multiplier. After the three linear targets, take the five gates
$$
 \begin{aligned}
       F&=K-2XH,&G&=X^3F-2F,\\
       L&=4XG-F,&M&=2XL-L,\\
       T&=M-16G.
 \end{aligned}                                               \tag{3}
$$
Indeed the multiplier of $F$ in (3) is
$$
 (2X-1)\big[4X(X^3-2)-1\big]-16(X^3-2)
       =(3-2X^2)(K+2XH).
$$
This proves the identity since $Y=X^2$.

For either parity, six gates after the three linear targets suffice. The equality $K+H=12$ gives
$$
          K^2-4YH^2=12K-H(K+4YH).
$$
Use
$$
 \begin{aligned}
     U&=K+4YH,& V&=U-2YU,&W&=8K+4K,\\
     Q&=W-V,&D&=2Q+Q,&T&=D-2YQ .
 \end{aligned}                                               \tag{4}
$$
Every multiplier here is legal. Replacing any intermediate by its positive odd part simply changes later edge multipliers.

### Lower bounds

We apply the finite reduction and topology enumeration of [Four targets](four.md), specifying every change in the instance. Grant $1,H,J,K$ as free inputs. If the four targets cost at most $3+g$, then $T$ costs at most $g$ from these free inputs. In the ancestry of $T$, cut off each occurrence of one of the granted values. All three linear target gates are excluded whether or not they preceded $T$.

Suppose $g\le5$. Normalize the first edge of each gate to multiplier one and retain a free output multiplier. The signed sum obtained by expanding the computation and subtracting (2) has at most
$$
              32\max(3,17,13)+625=1169<2^{11}
$$
terms, counting ordinary coefficient masses. A term's exponent has the form $p\cdot s+ir$ with $p$ a binary mask of length at most six. Consecutive gaps of at least eleven split this identity into separately vanishing blocks. For pairwise exponent distances at most ten impose $(p-p')v=i'-i$.

The determinant argument for equation (4) of [Four targets](four.md) is unchanged. Every minor has magnitude at most 48, using the special output coordinate in dimension six. A dependence given by pivot minors involves at most seven rows. Its right side, multiplied by $r$, has magnitude at most $7\cdot48\cdot10=3360$. Thus the system is consistent for the stated parameters and a rational solution has common denominator $q\le48$.

Replace $Y$ by $2^r z^q$ and the multiplier of coordinate $j$ by its old value times $z^{qv_j}$. This preserves every block identically. Work modulo
$$
          m=(2^{61}+1)/3,\qquad
          \mathcal H=\{2^j\bmod m:0\le j<122\}.
$$
Take $k=11$ for odd $r$ and $k=12$ for even $r$. Since $1\le q<61$, an integer $b$ solves $r+2bq\equiv k\pmod {122}$. The substitution $z=2^{2b}$ sends $Y$ to $2^k$ and every multiplier to $\mathcal H$. This gives a necessary test for each parity, independent of the original shifts.

Write $\mathcal L$ for zero and all $\mathcal H$-multiples of the four free inputs at $2^k$, $\mathcal P=\mathcal L+\mathcal L$, and $\mathcal D=\mathcal P+\mathcal L$. Let $\kappa$ select the least nonnegative element in a multiplicative orbit under $\mathcal H$. All useful diagrams with exactly five gates, or exactly four in the even test, suffice by padding a nonzero output by doubling. The changes of internal units, the 51 and 14 normalized formulas, and the tests by port count in [Four targets](four.md) depend only on these sets and the target residue. Every division in the tests is checked by multiplication, with the zero cases treated separately.

The exact results are
$$
\begin{array}{c|r|r|r|r|r|r}
 k&T\bmod m&|\mathcal L|&|\mathcal P|&|\kappa(\mathcal P)|&
 |\kappa(\mathcal D)|&\text{feasible formulas}\\ \hline
 11&562193955041643&489&112485&923&131913&0/51\\
 12&9001151604744555&489&112485&923&131912&0/14
\end{array}
$$
Thus at odd parameters $T$ cannot be supplied from the granted inputs in at most five gates. At even parameters at most four gates are impossible. These are the two required lower bounds. Equations (3) and (4) attain them. $\square$

### Reproduction

[quartic_check.py](quartic_check.py) checks the polynomial identities, coefficient masses, residue labels, one- and two-term sets, and the normalized topology coverage. [quartic_verify.cpp](quartic_verify.cpp) includes the unmodified [topology verifier](four_verify.cpp) and supplies the new inputs. Keep assertions enabled. From this directory the commands are

~~~powershell
python -B -X utf8 quartic_check.py
g++ -std=c++17 -O3 -Wall -Wextra quartic_verify.cpp -o quartic_verify.exe
& .\quartic_verify.exe 11 5
& .\quartic_verify.exe 12 4
~~~

The records are [symbolic checks](quartic_checks.txt), [odd parameters](quartic_odd.txt), and [even parameters](quartic_even.txt).
