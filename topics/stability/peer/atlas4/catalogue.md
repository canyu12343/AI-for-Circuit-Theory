> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# The three quartic classes at the four-target threshold

## 1. Statement

We use the gate model of [the main paper](submission.md). The input is one. An addition of two earlier values with independent signed binary shifts costs one, and reuse is unrestricted. A list consists of four polynomials over $\mathbb D=\mathbb Z[1/2]$, each with odd integral constant term. At every sufficiently large integer $r$ the values at $Y=2^r$ must be distinct positive odd integers greater than one. Write $C(r)$ for the minimum cost of supplying them.

Two lists are equivalent if, allowing Laurent representatives, we may permute the targets, multiply each independently by a unit $\pm2^aY^j$, and make a single common substitution
$$
                 Y\longmapsto 2^bY^\delta,\qquad
                 b\in\mathbb Z,\quad \delta\in\{1,-1\}.       \tag{1}
$$
The sign of the coefficient in (1) is positive. Such substitutions compose and invert within the same class. The signed powers of two in the individual units may have either sign. The distinction matters because the parameter is positive.

**Theorem.** Suppose the four degrees are at most four. The truth value of $C(r)\le 8$ fails to be eventually constant if and only if the list is equivalent to one of these three rows.
$$
\begin{array}{c|ccc|l}
        &H&J&K&T\\ \hline
 1&1-2Y&15+2Y&11+2Y&(3-2Y)(K^2-4YH^2)\\
 2&1-2Y& 7+2Y&11+2Y&(3-2Y)(K^2-4YH^2)\\
 3&1+4Y&4+15Y&4+11Y&(1-3Y)(H^2-YK^2)
\end{array}                                                  \tag{2}
$$
For ordinary target lists take $-H$ in rows 1 and 2 and divide both $J$ and $K$ by four in row 3. Each row then has cost eight at every even $r>3360$ and nine at every odd $r>3360$. With (1) applied to the displayed row, replace the parity of $r$ by that of $b+\delta r$ at sufficiently large parameters.

In particular the three rows are inequivalent, and every list at this threshold has degree multiset $\{1,1,1,4\}$ and primitive entries over $\mathbb D$. Primitivity is a conclusion. It is not an assumption of the enumeration. The [three-target obstruction](three.md) gives minimality in the number of targets without a degree bound.

The proof is computer-assisted in two places. A finite residue calculation excludes cheaper computations for (2). A classification of Laurent identities with arbitrary integer coefficient heights shows that every other list admits propagation between the two parities.

## 2. Exact costs for the three rows

Write $s=15,7$ respectively in the first two rows. Take $H,\ J=s+1-H,\ K=J+(11-s)$ as the first three gates. In row 3 take $H,\ J=4H-Y,\ K=J-4Y$. The two distinct quartics are
$$
\begin{array}{c|l}
1,2&363-122Y-20Y^2-88Y^3+32Y^4\\
3&1-11Y-48Y^2+95Y^3+363Y^4 .
\end{array}
$$
The entries have no common odd coefficient factor within any polynomial. The listed sign and power-of-two adjustments give odd positive distinct targets above one for $r\ge4$, by direct comparison.

For even $r$, put $X=2^{r/2}$, so $Y=X^2$. Use five more gates as follows.
$$
\begin{array}{c|ll}
     &1,2&3\\ \hline
 F&K-2XH&H+XK\\
 G&X^3F-2F&F+X^3F\\
 L&4XG-F&G-8X^4F\\
 M&2XL-L&L-4XL\\
 T&M-16G&M+X^2G
\end{array}
$$
The multiplier of $F$ is $(3-2X^2)(K+2XH)$ in the first case and $(1-3X^2)(H-XK)$ in the second. For either parity, use the following six gates.
$$
\begin{array}{c|ll}
     &1,2&3\\ \hline
 U&K+4YH&H-4YK\\
 V&U-2YU&U+4YU\\
 W&8K+4K&K+4K\\
 Q&W-V&V+Y^2 W\\
 D&2Q+Q&Q-4YQ\\
 T&D-2YQ&D+YQ
\end{array}
$$
Here $K+H=12$ in rows 1 and 2, while $4H-K=5Y$ in row 3. Hence $Q$ is exactly the difference of squares with the factor $Y$ shown in (2).

### 2.1. Reduction to finite probes

Grant $1,H,J,K$ as free inputs for $T$. A cost of at most $3+g$ for all four targets at a regular parameter would give a cost of at most $g$ for this reduced problem. Indeed, cut the ancestry of $T$ at the granted labels, excluding all three linear target gates. Every target and the root are distinct up to a signed power of two.

We apply the finite reduction and topology enumeration of [Four targets](four.md), as specialized to row 1 in [the quartic proof](quartic.md). For $g\le5$, expanding on the granted inputs and subtracting $T$ gives coefficient mass at most
$$
     32\max_{U=1,H,J,K}\|U\|_1+\|T\|_1
       \ \le\ \max(32\cdot17+625,\ 32\cdot19+518)<2^{11}.
$$
Here $\|U\|_1$ sums absolute values of the ordinary integer coefficients before adjusting signs and powers of two. Gaps of at least eleven in the binary exponents split the equality into vanishing blocks. Using the normalized first input at each gate and a free final multiplier, the determinant bound of the quartic proof gives a common denominator $1\le q\le48$ for preserving all distances at most ten when $|r|>7\cdot48\cdot10=3360$. We obtain a Laurent identity with argument $2^r z^q$ and each multiplier changed by a power of $z$. This argument also works for negative $r$, since integer binary exponents may be negative and clearing a common shift preserves all distances.

Modulo $m=(2^{61}+1)/3$, put $\mathcal H=\langle2\rangle$ of order 122. For every $k\equiv r\bmod 2$ solve $r+2bq\equiv k\bmod 122$ and specialize $z=2^{2b}$. All multipliers are in $\mathcal H$, and $Y$ becomes $2^k$. The circuit and its normalized topology remain fixed at every probe. Thus we may intersect the sets of surviving formulas for different $k$. The coefficients realizing hits need not be the same at the different probes.

Let $\mathcal L$ consist of zero and all $\mathcal H$-multiples of the four granted inputs, $\mathcal P=\mathcal L+\mathcal L$, and $\kappa$ select the least residue of an orbit. Padding by doubling permits exactly five gates at odd parameters and exactly four at even ones. The 51 and 14 normalized formulas in the cited topology enumeration give these results, with $|\mathcal L|=489$ throughout.
$$
\begin{array}{c|r|r|r|r|l}
 \text{row}&g&k&T\bmod m&|\mathcal P|&\text{hits among formulas tested}\\\hline
 1&5&11&562193955041643&112485&0/51\\
 1&4&12&9001151604744555&112485&0/14\\
 2&5&11&562193955041643&112607&0/51\\
 2&4&12&9001151604744555&112607&0/14\\
 3&5&11&6386779376560129&112851&2/51\quad (8,23)\\
 3&5&17&213920157664889473&112851&0/2\\
 3&4&12&102181944090906625&112851&0/14
\end{array}
$$
Two hits for row 3 at $k=11$ make the second odd probe essential for this certificate.

The implementation for rows 2 and 3 shares some four-term queries among formulas. At four ports with equal transfer coefficients $l\ne0$, the query is $T/l\in\mathcal P+\mathcal P$. In the fifth-order formula numbered 4 it is $(T-x)/l$ for $x\in\mathcal L$, using the common coefficient $l$ of the other four ports. Zero coefficients are handled separately. Keep every requesting formula at each orbit representative of a query. Test a small batch by scanning $p\in\mathcal P$ for $z-p\in\mathcal P$. For a large batch generate $\kappa(q+p)$ with $q\in\kappa(\mathcal P)$ and $p\in\mathcal P$. A common rotation puts the first summand in this form while leaving the second in $\mathcal P$, so all hits are detected and returned to every requester. The other tests are the port-count tests of [Four targets](four.md). Divisions are checked by multiplication. These exclusions and the displayed constructions prove the costs in (2). After (1) use $r'=b+\delta r$ in the reduced-problem lower bound and the constructions. Regularity of the transformed list supplies distinct labels when cutting the ancestry. This proves sufficiency.

## 3. Necessary identities

Apply the product reduction of §3 of [the main paper](submission.md). At a sufficiently large source of parity $\epsilon$ take $Y=2^\epsilon X^2$. Units in this section are signed powers of two times Laurent monomials in $X$. Even and odd refer to the exponent of $X$. A failure of propagation at cost eight requires
$$
  T=FP,\qquad F=A+B,\quad P=E+O,\quad AO+BE=0,\quad T=AE+BO,       \tag{3}
$$
where $A,E$ are even, $B,O$ odd, and all four are nonzero. The representatives of $A,B$ are available from earlier target gates, after removing an odd unit from $B$. We may transfer a unit between $F$ and $P$, exchanging the two representatives when necessary. A computation of $T$ in five more gates using only even units removes the failure.

By Proposition 2 of [the three-target proof](three.md), both representatives together must require three earlier gates. All three other targets thus occur before $F$. Each has span at most eight in $X$, where span means largest minus smallest exponent. No two earlier labels including the root are equivalent up to a unit, since specialization at the source would give the same positive odd value. The smaller target spans through four were disposed of in §§4–5 of the main paper, which require at most three earlier gates and constrain only the final span. The spans still to test for $T$ are six and eight.

Projection on the two representatives suffices when $w(P)\le6$, where $w$ counts signed binary monomials. The four-gate reduction of §2.2 of the three-target proof leaves the forms
$$
\begin{array}{c|l|c}
 t&P&\text{odd letters}\\\hline
 0&(1+a+b)(1+c+d)-ac&b,d\\
 1&(1+a)(1+b)(1+c)+d&a,b,c\\
 2&(1+a)(1+b)(1+c)(1+d)&a,b,c,d .
\end{array}                                                     \tag{4}
$$

### 3.1. Four binomials

In type 2 invert letters if needed to make their degrees positive. The span of $P$ is a sum of four odd numbers at most seven, since $F$ is mixed. If two letters are opposite, remove their even binomial product, project the other two binomials acting on $F$ in at most three gates, then apply that even binomial in one gate. This projection is exact because the omitted factor is even and nonzero.

Assume there is no opposite pair. Write $P^-=P(-X)$. Evenness of $T$ shows that $P^-/\gcd(P,P^-)$ divides $F$ in the rational Laurent ring.

If the span is six, the widths are $1,1,1,3$. The cubic and its conjugate have no common root. A linear factor of $P$ cannot match a linear factor of $P^-$, by the absence of an opposite pair. Each cubic has just one real root, and that root is simple. Matching linears on one side to the cubic on the other thus contributes at most one to the gcd degree in each direction. The divisor of $F$ has span at least four, whereas $F$ has span at most two.

If the span is four, all widths are one and the gcd is a unit. Therefore up to an even power of $X$ we have $F=\lambda P^-$, with $\lambda\in\mathbb D$ because $P^-$ has constant coefficient one. Writing the four letters as $a_i X$, we need only
$$
                       \lambda\prod_{i=1}^4(1-a_i^2X^2).
$$
This takes at most five gates if $\lambda$ is available up to an even unit or can be supplied in at most one gate. Suppose $w(\lambda)\ge3$. The even component $A$ of $F$ needs at least three raw terms at **each** extreme degree. The odd component cannot be a shifted root, since every coefficient is divisible over $\mathbb D$ by the nonunit $\lambda$.

Normalize the three earlier gates as in §2 of [the cubic proof](cubic.md):
$$
 V_0=1,\quad V_1=H=1+u,\quad
 V_2=J\in\{1+v,H+v,H(1+v)\},\quad K=V_i+wV_j,\quad 0\le i\le j\le2.  \tag{5}
$$
The letters $u,v,w$ are even units. Only $K$ has room for the required six raw terms, so it represents $A$. The other representative is $H$ or $J$, since a repeated representative is covered by the unit-ratio reduction. When $J=H(1+v)$, the six-term condition forces $i\ge1$. Everything used after $H$ is computed from $H$ without a root input. Regard $H$ as the root and apply the three-target proof to the two subsequent gates.

The only remaining six-term case is $J=H+v,\ K=J(1+w)$. For scalar $w$, each raw endpoint multiplicity in $K$ is even, requiring at least four terms at each endpoint, impossible. For nonconstant $w$, the lower and upper endpoints are inherited from separate copies of $J$. If $J$ has positive span, each of its two endpoints would already need three terms, whereas $J$ has only three terms in total. If $J$ has span zero, its coefficient up to a binary unit is one endpoint of $K$, so $\lambda$ is available from $J$. This settles type 2.

### 3.2. Degree and coefficient enumeration for types 0 and 1

We specify the entire change to §§2–4 of [the cubic proof](cubic.md), whose unrestricted height algorithm and symbolic replacement tests are used here. Put $D=8$. Use the same 44 diagrams (5) and the two orders of the representatives $K,V_l$, $0\le l\le2$, with the same symmetry and common-factor reductions. Denote the representatives by $A,B_0$, and write $B=xB_0$. For a unit $z$ let $d_z$ be its degree in $X$.

* In type 0 every raw degree survives, as removing two of eight raw terms makes projection sufficient. All four absolute degrees are at most seven, with the parities of (4). Exchange the factors or reverse $X$ as in the cubic proof.
* In type 1 we may take $1\le d_a\le d_b\le d_c\le7$ and $|d_d|\le6$. Reverse $X$ if needed to make the number of negative binomial widths even, then invert those factors. The highest product exponent is odd and survives. If the degree-zero endpoint vanishes, $d_d=0$, and no other degree can disappear without leaving at most six terms. The span is then at least $d_b+d_c$. These facts give the stated ranges.
* Orient $0\le d_u\le D$. In the three cases of (5) use $0\le d_v\le D,\ d_u-D\le d_v\le D,\ 0\le d_v\le D-d_u$, respectively. With $\ell$ the least degree, require $|d_w+\ell(V_j)-\ell(V_i)|\le D$. Only even degrees occur in (5). These bounds follow from the earlier spans and disjointness of intervals farther apart, exactly as in the cubic proof.
* Test the possible endpoints of $K,E,O$ as in §2.3 there. Writing $s$ for span, require
$$
\begin{aligned}
 d_x&=\ell(A)-\ell(B_0)+\ell(O)-\ell(E),\\
 s(A)-s(B_0)&=s(E)-s(O),\\
 2s(P)+s(A)-s(E)&\in\{6,8\}.
\end{aligned}                                                 \tag{6}
$$
Indeed the first two conditions compare endpoints of $AO=-BE$, and the last left-hand side equals $s(P)+s(F)$.

The fixed degrees give degree groups of the raw terms in $AO+BE$. The algorithm of §3 of the cubic proof tests all signs modulo $X\mapsto-X$ and all integer heights $h_j$ in the representation $(-1)^{\tau_j}(-2)^{h_j}X^{d_j}$ for the eight letters. It first applies the necessary congruences modulo nine. At each step, terms with fixed relative heights in a degree group are combined. If that group has a surviving coefficient, at least two surviving classes must share the least binary valuation. Branch on every pair by imposing equality of the two valuations, adding an independent affine height constraint. The degree vector annihilates every added row, so the depth is at most seven. Terminal records describe full affine families after the elementary replacement tests, with no height bound.

The figures below count degree assignments, distinct partitions without singletons, surviving sign choices, affine systems explored, terminals passing integrality and nonvanishing, and distinct records after the early tests. Each row covers 44 diagrams.
$$
\begin{array}{c|r|r|r|r|r|r}
 t&\text{degrees}&\text{partitions}&\text{signs}&\text{affine}&\text{terminals}&\text{records}\\\hline
 0&112283&76841&264017&13\,536\,223&238335&22143\\
 1&35569&28561&57025&3\,875\,497&30271&1133
\end{array}
$$

## 4. The last 211 records

Each record is checked as a formal Laurent identity before the tests in §4 of the cubic proof. The counts are
$$
\begin{array}{l|r|r}
 &t=0&t=1\\\hline
 \text{coincident earlier labels}&12189&24\\
 \text{six terms on the root}&2295&8\\
 \text{ratio}&1460&32\\
 \text{transposition and a binomial}&3854&1069\\
 \text{direct norm and two gates}&714&0\\
 \text{separate pieces}&1008&0\\
 \text{repeated pairs}&220&0\\
 \text{five identities in the cubic proof}&192&0\\
 \text{additional identities below}&208&0\\
 \text{rows of (2)}&3&0\\\hline
 \text{total}&22143&1133
\end{array}
$$
Every one of the last 211 records has just one free coordinate. Write the eight letter representatives as $(-1)^{\tau_j}(-2)^{h^0_j}Z^{p_j}$. The checker verifies $\gcd_j p_j=1$ and the prescribed parities of $p_j$. The integer degree vector and the change of height from $h^0$ are both in the one-dimensional kernel. By Bézout's identity they equal $\ell p$ and $a p$ for integers $\ell,a$, with $\ell$ odd. Consequently
$$
                 Z=(-2)^a X^\ell,\qquad
                 Y_0=Z^2=2^{2a}X^{2\ell}.                   \tag{7}
$$
All the earlier labels and $T$ have only even powers of $Z$, so units in $Y_0$ with signed binary coefficients are legal even multipliers in $X$.

### 4.1. Canonical coordinates and positive identities

Write each polynomial as its ordered tuple of exponent-coefficient pairs. Try both orientations $Y_0\mapsto 2^s Y_0^\delta$. For each orientation choose the unique integer $s$ making the binary valuation of the top coefficient of $T$ minus that of the lowest coefficient lie in $(-d,0]$, where $d>0$ is its span in $Y_0$. Changing $s$ by one changes this difference by $\delta d$. Independently translate each polynomial to lowest exponent zero, make its lowest coefficient positive, and scale by a binary power to make its minimum coefficient valuation zero. Keep the root first, sort the three previous labels, put $T$ last and select the lexicographically smaller tuple of the two orientations. This key is invariant under (1) and independent units, since each orientation allows all integer rescalings before the valuation condition is imposed. Equality of keys conversely exhibits an equivalence.

The [36 additional identities](catalogue_templates.txt) are certificates of five-gate replacements. Each line lists blocks $(f,L)$. With $D_0=1,D_1,D_2,D_3$ the four inputs of the normalized tuple, a leaf $(j,i,h)$ contributes
$$
    b(h)Y_0^iD_j,\qquad b(h)=(-1)^{h\bmod 2}2^{\lfloor h/2\rfloor}.
$$
Add the leaves of $L$. If $f=(i,h)$, multiply their sum by $1+b(h)Y_0^i$ using one more gate. With a null factor there is no multiplication. Add the block values. The cost bound is the total number of leaves minus one plus the number of non-null factors. For example, the first certificate computes
$$
  (1+4)(-8D_1+Y_0D_1)+64-2Y_0^2D_1+Y_0^3D_1
$$
in five gates. Exact rational arithmetic checks the resulting polynomial against the normalized target, with cost at most five, for 208 records. Undoing (1) and the unit normalizations preserves every certificate as an even computation by (7). Only the verified identities are used, so a search for all possible replacements is unnecessary.

### 4.2. The three exceptions

The other three records are precisely lines 14899, 14907 and 14919 of [the type 0 file](catalogue_grid.txt). Their common diagram code is 10211. Their canonical earlier labels and final targets, with the root omitted, are
$$
\begin{array}{c|l|l}
1&1-Y_0,\ 1+11Y_0,\ 1+15Y_0&2-11Y_0-5Y_0^2-61Y_0^3+363Y_0^4\\
2&1-Y_0,\ 1+7Y_0,\ 1+11Y_0&2-11Y_0-5Y_0^2-61Y_0^3+363Y_0^4\\
3&1+4Y_0,\ 4+11Y_0,\ 4+15Y_0&1-11Y_0-48Y_0^2+95Y_0^3+363Y_0^4 .
\end{array}
$$
These are exactly the three distinct keys of (2). The quartic is distinguished by its span, so arbitrary permutations of all four targets give no further identifications. In each record the target span in $Y_0$ is four. Its actual span in $X$ is therefore $8|\ell|\le8$, forcing $\ell=\pm1$. In terms of the original argument, (7) now gives $Y_0=2^{2a-\epsilon\ell}Y^\ell$, an allowed substitution (1). The individual normalizations are units in $Y$. Thus the original list itself is equivalent to the displayed row. This proves necessity. Since the original constant terms are nonzero, spans agree with degrees. The equivalences preserve primitivity over $\mathbb D$, which proves the remaining claims. $\square$

## 5. Reproduction and scope of verification

All arithmetic is exact. Keep assertions enabled in Python and C++. From this directory, use

~~~powershell
python -B -X utf8 catalogue_check.py
python -B -X utf8 catalogue_run.py
python -B -X utf8 catalogue_partition.py
python -B -X utf8 catalogue_audit.py
g++ -std=c++17 -O3 -Wall -Wextra catalogue_verify.cpp -o catalogue_verify.exe
& .\catalogue_verify.exe 2 4
& .\catalogue_verify.exe 2 5
& .\catalogue_verify.exe 3 4
& .\catalogue_verify.exe 3 5
~~~

[The identity checker](catalogue_check.py) verifies the three constructions and normal forms, the residue inputs and pair sets, and all replacement certificates. [The enumeration driver](catalogue_run.py) rebuilds [the cubic enumerator](cubic_families.cpp) in a temporary directory, changing only the degree cap and the permitted target spans in (6), and compares both multisets of records with the supplied files. The integer bounds and implementation checks of §5 of [the cubic proof](cubic.md) are unchanged, since the number of letters, masks and independent rows is unchanged. The files are [type 0](catalogue_grid.txt), [type 1](catalogue_triple.txt), [per-diagram counts for type 0](catalogue_grid_log.txt), [per-diagram counts for type 1](catalogue_triple_log.txt), [totals](catalogue_enumeration.txt) and [identity checks](catalogue_results.txt).

[The degree audit](catalogue_partition.py) repeats the independent degree-tuple and sign calculations of [the cross-check](crosscheck.md) at the new spans. [The height audit](catalogue_audit.py) repeats its integral-lattice calculation on the new degree partitions, without the mod-nine elimination. It reached all 22143 and 1133 records, respectively. See the [degree log](catalogue_partition.txt) and [height log](catalogue_audit.txt). These tests use the same mathematical reductions and provide separate arithmetic checks.

[The residue verifier](catalogue_verify.cpp) includes the [original topology verifier](four_verify.cpp). The two new rows have separate logs for [row 2 even](catalogue_2_even.txt), [row 2 odd](catalogue_2_odd.txt), [row 3 even](catalogue_3_even.txt) and [row 3 odd](catalogue_3_odd.txt). The row 1 commands and records are in [the quartic proof](quartic.md). The enumeration and exclusions are finite calculations in ordinary code and have not been formalized in a proof assistant.
