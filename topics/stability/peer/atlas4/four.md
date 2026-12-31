> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# Four targets of degree at most eight with a parity change in shift–add cost

## Result

A computation starts with $1$. Each gate adds two earlier values after independent multiplication by signed powers of two. The two earlier values may coincide. We keep the positive odd part of a nonzero result and permit reuse. Multiplication by a signed power of two is therefore free, and the cost of a target list is the minimum number of gates needed to supply it.

**Theorem.** Write $Y=2^r$, and set
$$
 \begin{aligned}
      A&=1-Y, & B&=(1-Y)(1+Y^2), & C&=B-YA,\\
      R&=2+3Y+2Y^2, && T=R(4C^2-Y^3).
 \end{aligned}
$$
For every integer $r>2688$, the four targets
$$
                      -A,\quad -B,\quad -C,\quad T/8
$$
have minimum cost eight for even $r$ and nine for odd $r$.

The degrees are $1,3,3,8$. Every target is primitive over $\mathbb Z[1/2]$, and the final target is reducible. Thus the minimum of five targets among degree-at-most-two lists established in the [main paper](submission.md) does not extend to arbitrary degree. For arbitrary degree the least possible number is now three or four. Only the lower bound of three uses the main paper. All assertions about the explicit example are proved here independently.

The proof of optimality reduces unbounded integer shifts to an exact finite computation. The reduction uses a single integer circuit, and the finite calculation treats all topologies, including those with a gate common to every path.

## Upper bounds

The first three targets cost one gate each, in the order shown. We may use either sign of each. The expansion
$$
 T=8-20Y+24Y^2-18Y^3+5Y^4-18Y^5+24Y^6-20Y^7+8Y^8        \tag{1}
$$
shows that $T/8$ has odd integral value for $r\ge4$. The four values are distinct positive odd integers different from one at the stated parameters. Indeed $1<-A<-C<-B$ for $Y>2$, and the leading term of (1) dominates the others and $8(-B)$ there for $Y\ge16$. Primitivity of $T/8$ already follows from its constant coefficient one.

At even $r$ take $X=2^{r/2}$, so $X^2=Y$. Five gates suffice after the three preliminary targets. They are
$$
 \begin{aligned}
      F&=1-2X^{-3}C,\\
      J&=F-2X^3F,\qquad I=J-2Y^{-1}F,\\
      K&=I+2X^{-3}I,\qquad T=Y^4(K-2YJ).
 \end{aligned}                                             \tag{2}
$$
To check the product, put $a=-2Y^{-1},\ b=-2X^3,\ c=-2Y,\ d=2X^{-3}$. Then
$$
       (1+d)(1+a+b)+c(1+b)=-Y^{-1}R(1+2X^{-3}C).
$$
Multiplication by $F$ gives $Y^{-4}T$.

At either parity six gates suffice after the preliminary targets. Separate the even and odd powers of $X$ in (2), writing $J=J_0+XJ_1$ and $I=I_0+XI_1$. The six gates are
$$
 \begin{aligned}
       J_0&=1+4C, & J_1&=-2Y^{-2}C-2Y,\\
       I_0&=J_0-2Y^{-1}, & I_1&=J_1+4Y^{-3}C,\\
       K_0&=I_0+2Y^{-1}I_1, & T&=Y^4(K_0-2YJ_0).
 \end{aligned}                                              \tag{3}
$$
Here $K_0$ is the even component of $K$. All multipliers in (3) have integral binary exponents. Any powers of two lost by storing odd parts can be absorbed into subsequent multipliers. A zero intermediate, if encountered, may be bypassed in these upper bounds.

## From one integer computation to a finite ring

Grant the root and $A,B,C$ as free inputs. If the four targets cost $3+g$ gates or fewer, the last target has a computation in at most $g$ gates from this free supply. To see this, stop its ancestry at each encounter with one of the free inputs. The other three target gates are excluded even if they originally came later. Multiplication by eight recovers $T$.

Suppose $g\le5$. Normalize the first edge multiplier at every gate to one, rescaling that gate and adjusting its later uses. Keep one free final multiplier to obtain exactly $T$. We now have at most six signed binary multipliers whose exponents form a vector $s$. Expand the output as an addition tree, copying a shared gate once per use, and subtract (1). Every term has binary exponent
$$
                          p\cdot s+i r.
$$
A path has a binary mask $p$ recording the second edges it takes and a final coordinate one. A term on the subtracted side has $p=0$. The index $i$ is the degree of a monomial of the corresponding input or target. Count coefficients by repetitions of signed terms. Since the masses of $A,B,C,T$ are $2,4,6,145$, there are at most $32\cdot6+145=337<2^9$ terms. Split the zero sum at every consecutive exponent gap of at least nine. Each block vanishes separately, since after clearing denominators the sum below a gap is divisible by the first power above it and has smaller magnitude.

For each pair of terms at exponent distance at most eight impose
$$
                          (p-p')v=i'-i.                    \tag{4}
$$
There is a rational solution with a common denominator $1\le q\le48$. We give the determinant argument explicitly. Up to order four, all minors on the left have absolute value at most sixteen by Hadamard's inequality. In order five the maximum over the whole entry cube $[-1,1]$ is attained at a sign matrix by multilinearity. Its determinant is divisible by sixteen by subtracting its first row from all the others. Hadamard's bound $5^{5/2}<56$ gives at most 48. In order six orient the rows with nonzero final entry to have final entry one. The other coordinates of these rows are binary. Subtract the first such row from the others of this kind, then expand down the last column to reduce to order five.

Take a row basis and pivot columns. Express any additional row through this basis and clear the determinant, using one for the empty minor. The resulting integer dependence involves at most seven coefficients of magnitude at most 48. Applying the same combination to the right sides of (4) gives an integer $d$ with
$$
                         |d r|\le7\cdot48\cdot8=2688
$$
by the distance condition. Thus $d=0$, proving consistency. Setting nonpivot variables to zero gives the common denominator by Cramer's rule.

Replace $Y$ by $2^r z^q$, and multiply each circuit multiplier by $z^{qv_j}$ using its own coordinate of $v$. Each previously vanishing block still vanishes, since consecutive terms now have the same power of $z$ by (4). This yields an exact circuit identity over $\mathbb Z[1/2][z^{\pm1}]$.

Set
$$
           M=(2^{61}+1)/3,\qquad
           \mathcal H=\{2^j\bmod M:0\le j<122\}.
$$
This cyclic group contains $-1=2^{61}$ and has 122 elements. Indeed the order divides 122 and is neither 1, 2 nor 61. Since $M$ is odd, the identity can be reduced modulo $M$. Choose $k=7$ for odd $r$, and $k=8$ for even $r$. Since $q<61$, we may choose an integer $b$ with
$$
                          r+2bq\equiv k\pmod {122}.
$$
Specializing $z$ to $2^{2b}$ sends $Y$ to $2^k$ and every multiplier to $\mathcal H$. Thus a hypothetical computation would have to survive one of two entirely finite tests, both in $\mathbb Z/M\mathbb Z$. We use no primality assumption on $M$.

## All five-gate and four-gate topologies

For a fixed $k$ all labels in the rest of the proof mean their residues at $Y=2^k$. Write
$$
 \begin{aligned}
   \mathcal L&=\{0\}\cup\mathcal H\{1,A,B,C\},\\
   \mathcal P&=\mathcal L+\mathcal L,\qquad
   \mathcal D=\mathcal P+\mathcal L .
 \end{aligned}
$$
We allow zero as an input for a necessary test. Each set is stable under multiplication by $\mathcal H$. Write $\kappa(x)$ for the least nonnegative residue in $\mathcal Hx$, and use $\kappa(S)$ for the set of representatives for $S$.

We test five gates for $k=7$ and four for $k=8$. It is enough to use exactly these gate counts, requiring every gate to be used. Discard unused gates and, if necessary, append gates summing two copies of the current output, absorbing the powers of two in a final free multiplier. Such a multiplier can in turn be absorbed in the two multipliers at the output gate.

A port is a parent slot occupied by a supplied label, counted before unfolding. For $g$ gates and $p$ ports there are $2g-p$ internal edges, counted with multiplicity. For every gate other than the last choose one edge on which it is used. These $g-1$ edges form a tree directed to the output. Starting at the output and going back, change the representatives of the earlier gates to put multiplier one on all chosen edges. Thus there are just
$$
                               f=g+1-p
$$
remaining internal multipliers, denoted by $u_1,\ldots,u_f$. Port multipliers are free and are absorbed into the members of $\mathcal L$.

Each path to a port has a mask $m\in\{0,1\}^f$, recording exactly which of those internal multipliers it takes. For each port collect its masks in a row. Distinct paths to the same port give different masks. Indeed after removing a common initial segment from the port toward the output, the two uses of the next gate cannot both be selected tree edges. At least one distinguishing edge is recorded, and the other path cannot traverse that edge later because the circuit is acyclic. If the rows are $S_i$, every computation yields
$$
              T=\sum_{i=1}^p L_i X_i,\qquad
              L_i=\sum_{m\in S_i}\prod_{j=1}^f u_j^{m_j},
              \quad X_i\in\mathcal L,\quad u_j\in\mathcal H . \tag{5}
$$
At least two rows are identical, since the two ports of the first gate have the same continuations. We place an equal pair first.

Here is a complete enumeration rule for the rows. At gate $i=1,\ldots,g$ take each unordered pair with repetition from $0,\ldots,i-1$. Each occurrence of zero stands for its own port. Every positive index $1,\ldots,g-1$ must occur. Traverse the gates in reverse order, using the smaller parent index first within a gate. For each internal source choose its first use encountered as its tree edge. Assign bits to the other internal edges, and unfold the output to obtain the rows.

Permuting bits preserves (5), as does complementing any chosen bits in every row. Complementation inverts the corresponding multipliers and changes each coefficient only by a factor in $\mathcal H$. A bit common to every mask of a particular row may be deleted in that row, because its factor can be absorbed into that port. The script [shape_gen.py](shape_gen.py) tries all bit permutations and complements, deletes all such common bits, sorts the rows and takes the least tuple. This gives the following counts.
$$
\begin{array}{c|c|r|r}
   g&p&\text{useful diagrams}&\text{formulas}\\\hline
   4&2&7&4\\
    &3&13&6\\
    &4&13&3\\
    &5&5&1\\\hline
   5&2&38&12\\
    &3&82&21\\
    &4&99&13\\
    &5&60&4\\
    &6&16&1
\end{array}
$$
The generated [formula table](mask_data.hpp) records a row as an integer with bit $m$ set for each mask $m$, identifying the binary mask with its integer value. For example, rows $7,7,3,1$ give
$$
          (1+u_1+u_2)(X_1+X_2)+(1+u_1)X_3+X_4 .
$$
The check [four_check.py](four_check.py) starts from all ordered diagrams. It also reconstructs every formal path multiplier from the normalized edge and port exponents in the free abelian group on the original parent slots. It recovers the same 14 and 51 formula classes.

## Finite test for a formula

For clarity, we specify the set computations in [four_verify.cpp](four_verify.cpp). The following tests are equivalent to (5) with zero admitted. The sets are small enough after taking representatives. For instance,
$$
 \kappa(\mathcal D)=\{0\}\cup
          \{\kappa(a+p):a\in\{1,A,B,C\},\ p\in\mathcal P\}.
$$
This follows by choosing any nonzero leaf of a triple and removing its group multiplier from the whole triple. Similarly a value $w$ lies in $\mathcal P+\mathcal P$ if and only if
$$
          \kappa(w)\in
          \{\kappa(p+q):p\in\kappa(\mathcal P),\
                              q\in\mathcal P\}.              \tag{6}
$$
A zero first summand is included. Equation (6) allows all required membership questions for one row to be tested in a single pass without storing a fourfold sumset.

* **Six ports.** Test $T\in\mathcal D+\mathcal D$. For every $v\in\kappa(\mathcal D)$ and $s\in\mathcal H$ ask whether $\kappa(T-sv)\in\kappa(\mathcal D)$.
* **Five ports.** With four gates test $T\in\mathcal P+\mathcal D$. With five gates only one multiplier $u$ is present. Exactly $j$ rows, with $2\le j\le5$, have coefficient $h=1+u$. The other coefficients are one. Thus the four possible tests are
  $$
  \begin{array}{c|l}
  j&\text{membership required of }T\\\hline
  2&h\mathcal P+\mathcal D\\
  3&h\mathcal D+\mathcal P\\
  4&h(\mathcal P+\mathcal P)+\mathcal L\\
  5&h(\mathcal D+\mathcal P).
  \end{array}
  $$
  Try every $u\in\mathcal H$, replacing $h$ by its representative. When $h\ne0$, divide through if convenient. At $j=4$, for example, use (6) with $w=(T-x)/h,\ x\in\mathcal L$.
* **Four ports.** For every assignment of the at most two multipliers, the test is
  $$
                 T\in l\mathcal P+m\mathcal L+n\mathcal L ,
  $$
  where $l=L_1=L_2,\ m=L_3,\ n=L_4$. The three coefficients can be replaced independently by representatives. For unequal coefficients try both single leaves and test the residual against $l\mathcal P$. If $l=m$ or $l=n$, use a triple and a single. If $m=n$, compare $\kappa(T-m\mathcal P)$ with $\kappa(l\mathcal P)$ for a nonempty intersection. In case of three equal nonzero coefficients, (6) applies directly.
* **Three ports.** Try the at most three multipliers. Test $T\in l\mathcal P+m\mathcal L$ with $l=L_1=L_2,\ m=L_3$, again replacing each coefficient by its representative. A single loop over $\mathcal L$ suffices. For $l=m$ one may also test a scaled triple.
* **Two ports.** Try the at most four multipliers. Test whether $L_1=L_2$ belongs to $\{T/p:p\in\mathcal P,\ p\ne0\}$. The only ordering restriction on the multiplier loops is to quotient by transpositions of variables that preserve the multiset of rows. These transpositions are checked directly on the masks. For the innermost loop each coefficient is of the form $a+b u_f$, so the successive values use one modular doubling each.

Every division in these tests is checked by multiplication. A zero coefficient simply removes the relevant contribution, and $T$ itself is checked nonzero. The code uses unsigned 64-bit residues and an unsigned 128-bit product before reduction. Its fast negative membership filter is checked on every element of each stored set. All positive queries require exact equality in a sorted vector. Neither a hash collision nor a floating-point approximation can establish the negative result.

The two calculations give
$$
\begin{array}{c|r|r|r|r|r|r}
 k &T\bmod M&|\mathcal L|&|\mathcal P|&|\kappa(\mathcal P)|&
 |\kappa(\mathcal D)|&\text{feasible formulas}\\\hline
 7&565306689180792328&489&111875&918&129445&0/51\\
 8&102812421456740638&489&111875&918&129445&0/14
\end{array}
$$
Hence at odd $r$ there is no five-gate computation from the free inputs. At even $r$ there is no four-gate computation. The reduction to the ancestry of $T$ gives the required lower bounds of nine and eight. Equations (2) and (3) attain them. $\square$

## Reproduction

Use a C++17 compiler with unsigned 128-bit integers and the Python standard library. Runtime assertions must remain enabled. The following commands run from the review directory. All calculations use one thread.

~~~powershell
python -B -X utf8 'peer/atlas4/shape_gen.py' |
  Set-Content -Encoding UTF8 -LiteralPath 'peer/atlas4/mask_data.hpp'
python -B -X utf8 'peer/atlas4/four_check.py'
g++ -O3 -std=c++17 'peer/atlas4/four_verify.cpp' -o 'peer/atlas4/four_verify.exe'
& 'peer/atlas4/four_verify.exe' 7 5 1 51
& 'peer/atlas4/four_verify.exe' 8 4 1 14
~~~

The last four arguments give $k$, the gate count, and the first and last formula indices to test. The records are [symbolic checks](four_checks.txt), [odd cases](four_odd.txt) and [even cases](four_even.txt). The Python checks independently verify the identities, supports, coefficient masses, finite input residues, single and pair counts, and the normalization of every useful topology. Exhaustive rejection of the formulas in (5) is the C++ part of the proof.
