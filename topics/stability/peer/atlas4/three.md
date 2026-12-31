> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# Four targets are necessary for a parity change at four auxiliary gates

## 1. Statement

Let $\mathbb D=\mathbb Z[1/2]$. Start from $1$. A gate adds two previous values after independent multiplication by signed powers of two. Either input can be reused. A nonzero result is stored up to multiplication by a signed power of two, so one may keep its positive odd part.

Fix $n$ polynomials over $\mathbb D$ with odd integral constant terms. Suppose that for every sufficiently large integer $r$ their values at $2^r$ are distinct positive odd integers different from one. Write $C(r)$ for the fewest gates supplying all the values.

**Theorem 1.** If $n\le3$, the truth value of $C(r)\le n+4$ is eventually constant. This holds without a degree bound or a primitivity condition. Four is the least possible number of targets for an eventual change with parity, even when all targets must be primitive over $\mathbb D$.

For sharpness, [Four targets](four.md) gives degrees $1,3,3,8$ and costs eight at even parameters and nine at odd parameters for every $r>2688$. This settles the alternative left open in that appendix. The least possible maximum degree **with four targets** remains a separate question. It lies between three and eight by the quadratic obstruction of the [main paper](submission.md).

We use the product reduction and the unrestricted parts of the short-circuit analysis in §§3, 4 and 6 of the main paper. The new step is a finite classification of an identity between sums of signed binary monomials. It handles both integer exponents of each monomial without assuming any upper bound on either. After the classification, the largest certificate needed in an individual case is a computation by five additions.

## 2. The identity to be classified

Let $X$ be a Laurent variable. Units are $\pm 2^h X^d$ for arbitrary integers $h,d$. Even and odd refer to $d$ modulo two. Only even units are allowed as free multipliers in the desired replacement computation. Whenever an odd component is stored, we mean its quotient by a fixed odd unit. Changing this choice is free.

The product reduction in §3 of the main paper says that failure of eventual constancy at this budget requires
$$
       T=FP,\qquad F=A+B,\qquad P=E+O,                        \tag{1}
$$
where $A,E$ are even and $B,O$ odd. All four components are nonzero. The representatives of $A,B$ have been supplied from one in at most $n-1$ earlier gates with even multipliers. The multiplier $P$ is obtainable from one with at most four gates allowing both grades. The target $T$ is even. In other words,
$$
                     AO+BE=0,\qquad T=AE+BO.                \tag{2}
$$
Computing $T$ in at most five further gates with even multipliers from the earlier supply suffices to rule out the failure. Any earlier gate used below is present before $F$ was made. A zero intermediate can be bypassed.

We prove the following assertion, which is the entire remaining lower bound.

**Proposition 2.** Under the conditions of (1) and (2), suppose that the two representatives are supplied jointly by at most two earlier gates. The required five-gate computation always exists.

### 2.1. Elementary reductions

Write $w(U)$ for the minimum number of signed binary monomials adding to $U$. We will only need upper bounds on $w$.

* If $w(E)+w(O)\le6$, expand $AE+BO$. Each term is an even shift of a stored representative, giving at most five additions.
* If $A/B$ or $B/A$ is a unit or the sum of two units, Lemma 6 of the main paper applies after a common factor is removed. For example if $Q=A/B$, write $F=(B/x)(xQ+x)$ for any odd unit $x$. The factor $B/x$ and its multiple by $xQ$ are available. One can regard $B/x$ as the root of the computation in that lemma, since the proof is linear in the stored inputs. For $Q=B/A$ first exchange the grades of $F$ by transferring an odd unit to $P$. In particular $w(A)+w(B)\le3$ suffices.
* If $E=A R$ for an even Laurent polynomial $R$ computable from one in at most two gates with even units, then $O=-BR$ by (2). The transposition of Lemma 1 of the main paper makes $A^2-B^2$ in at most three gates. Apply the circuit for $R$ to this value in at most two more. The same argument applies to $O/B=-R$.

For the second reduction here and below, a quotient of opposite grades that is a polynomial is necessarily odd. Indeed its even component would give a nonzero product in the wrong grade unless that component vanishes.

### 2.2. Normal forms for the two factors

Moving an overall unit between $F$ and $P$ is harmless. Moving an odd unit exchanges the representatives up to even shifts. A common even multiplier of $T$ is free.

The analysis of exposed binomials and of four-gate forms in Lemma 2 of the main paper, **before** imposing any span restrictions, leaves only these multipliers.

$$
\begin{array}{c|l|l}
 t&P&\text{odd letters among }a,b,c,d\\ \hline
 0&(1+a+b)(1+c+d)-ac& b,d\\
 1&(1+a)(1+b)(1+c)+d& a,b,c\\
 2&(1+a)(1+b)(1+c)(1+d)& a,b,c,d
\end{array}                                                   \tag{3}
$$
Each letter is a unit. In row 1, if the correcting unit is odd, divide through by one of the three odd letters and invert that letter. This keeps the product form and makes the correction even. In row 0 we have $E=1+a+c+bd,\ O=b+d+bc+ad$. In row 1 we have $E=1+ab+ac+bc+d,\ O=a+b+c+abc$.

For the other factor write $B=xB_0$ with $x$ odd and use even unit letters $u,v$. Put
$$
 H=1+u,\quad J=1+v,\quad S=H+v,\quad M=H(1+v).
$$
Apart from the elementary reductions, all possibilities are
$$
\begin{array}{c|cc|c}
 f&A&B_0&\text{earlier gates in their original order}\\\hline
 0&1&S&H,S\\
 1&S&1&H,S\\
 2&1&M&H,M\\
 3&M&1&H,M\\
 4&H&J&H,J\\
 5&H&S&H,S\\
 6&S&H&H,S
\end{array}                                                   \tag{4}
$$
Indeed the first gate is a binomial $H$ up to a free unit. The second gate is a binomial independent of the first, a sum of the first and a root term, or a sum of two copies of the first. These give $J,S,M$, respectively. Using $H$ with $M$ falls under the second elementary reduction. The cases of no second gate, a repeated representative, and a root with one binomial fall there too. The same normalization of $H$ is used in $S$ and in the earlier gate producing $H$.

### 2.3. Orientations in the product case

In row $t=2$, invert individual letters as needed, transferring the extracted units to $F$, and permute the factors so that their degrees satisfy
$$
                     0<d_a\le d_b\le d_c\le d_d.             \tag{5}
$$
Both extreme degrees of $P$ are even. Extreme terms of a product cannot cancel, so both extreme degrees of $F$ are even too. The support of $B$ lies strictly inside the interval spanned by $A$. Thus $f=0,2$ are impossible. If a whole exponent disappears from the three raw terms of $S$, at most one term remains. Whenever $S$ is used in (4), this falls under the second elementary reduction. We may therefore use its full raw span. This excludes $f=5$, since $S$ spans at least the interval of $H$.

Besides (5), in each remaining diagram we may impose $d_x>0$ and the indicated conditions
$$
\begin{array}{c|l}
 f&\text{additional conditions}\\\hline
 1&0\le d_u\le d_v,\quad d_x<d_v\\
 3&0\le d_u\le d_v,\quad d_x<d_u+d_v\\
 4&0\le d_v,\quad d_x+d_v<d_u\\
 6&0\le d_u,\quad d_x+d_u<d_v.
\end{array}                                                   \tag{6}
$$
For row 1 take the lowest of the three terms as the initial unit. For row 3 orient both binomials from their lower ends. For row 4 orient the two binomials independently and absorb their relative shift in $x$. In row 6 orient $H$ consistently inside both components. The extra term $v$ must lie outside the interval of $H$. If necessary reverse $X$ and reorient all four product factors, which transfers an even unit since there are four. This puts $v$ above $H$.

A reorientation of rows 1 or 3 could change the intermediate gate $H$. In the product case the proof uses only the two representatives, never the choice of that intermediate. For rows $t=0,1$ we retain the original earlier gates and impose no degree inequalities.

One further shortcut applies to row $t=2$. If two of $a,b,c,d$ are opposites, take their even factor $1-a^2$ last, with letters renamed. The other two factors have four raw terms. The even projection after multiplying $F$ by them costs at most three additions, and the last factor costs one.

## 3. Finite classification in two exponent coordinates

We give the enumeration in detail because checking a large finite range of exponents would leave the essential quantifier unresolved.

Index the seven letters by $a,b,c,d,u,v,x$, in that order. For integer vectors $h,d$ and a bit vector $\tau$, write their values as
$$
                      z_j=(-1)^{\tau_j}(-2)^{h_j}X^{d_j}.
$$
The use of $-2$ separates a useful congruence from the height variables $h$. The parity vector of $d$ is prescribed by (3) and (4). Each expanded term of $AO+BE$ is a product of distinct letters with coefficient $+1$ before substitution. It has a mask $m\in\{0,1\}^7$ and represents
$$
                 (-1)^{m\cdot\tau}(-2)^{m\cdot h}X^{m\cdot d}.
$$
Call the set of these masks $\mathcal M$. There are at most forty masks. They are distinct, including across the two summands since only $BE$ uses $x$.

### 3.1. The degree coordinate

A degree space $D$ is a rational row space spanned by differences $m-m'$ of masks in $\mathcal M$. We impose $Dd=0$. Masks are grouped together when their difference lies in $D$, and we require the coefficient sum in each such group to vanish. This is stronger than merely requiring vanishing at a particular $d$, which may identify more groups.

For every actual solution there is a degree space with these properties. Take the span of all differences of masks at equal degree. Among the degree spaces with these properties for that solution choose one minimal by inclusion. Its rank is at most six, since at least one coordinate of $d$ is odd.

Enumerate spaces from the zero space by the following recursion.

1. Reduce the row system by rational elimination. Reject an integral row whose dot product with the prescribed parity vector is odd. In the product case reject an inconsistent system of the homogeneous inequalities (5) and (6) on the remaining free coordinates. Use exact elimination over the reals, retaining strict inequalities.
2. If there is a singleton group, choose one such group and join it in turn to every other group by adding the difference between representatives. Do not test the current space for cancellation.
3. Otherwise test the current space by §3.2. Also try all further single joins of distinct groups.
4. Stop extending at rank six. Cache each reduced space once per diagram.

Every required space is reached. Indeed at any proper subspace of it visited along the recursion, a singleton must join another group in the required space. If there is no singleton, some pair of distinct groups must join because the required space is spanned by mask differences. Representatives suffice by linearity. Every join increases rank. Both rejection tests are necessary at each subspace of a required space. For the inequality test, eliminate a coordinate by retaining the inequalities with zero coefficient and combining every lower bound with every upper bound. A resulting comparison is strict if either bound was strict.

### 3.2. The coefficient coordinate

For a space $D$ with no singleton, try all $2^7$ sign vectors $\tau$. In each group $G$ require
$$
                       \sum_{m\in G}(-1)^{m\cdot\tau}
                         \equiv0 \pmod 3.                    \tag{7}
$$
This follows by reduction in $\mathbb D$, since $-2\equiv1\pmod3$ even for negative powers.

Start with an empty affine system $Lh=b$. Its rational row space $D_L$ will always lie in $D$. Within each $G$ group the masks again, now modulo $D_L$. For such a subgroup of masks $K$ choose a representative $m_K$. Its sum of coefficients is
$$
 c_K(-2)^{m_K\cdot h},\qquad
 c_K=\sum_{m\in K}(-1)^{m\cdot\tau}(-2)^{(m-m_K)\cdot h}.    \tag{8}
$$
Every relative height in (8) is fixed by the current affine system. A nonintegral relative height makes an integer solution impossible. Omit subgroups with $c_K=0$.

If exactly one subgroup survives in any $G$, reject the branch. Otherwise choose any $G$ with at least two survivors, preferably one with the fewest. In a vanishing sum the least binary valuation must occur at least twice, by dividing out that valuation and reducing modulo two. Branch over all pairs of surviving subgroups $I,J$, adjoining
$$
          (m_I-m_J)\cdot h=v_2(c_J)-v_2(c_I).                \tag{9}
$$
Some pair is correct for every solution. The new difference lies in $D$ but outside $D_L$, so each step increases rank. Within each fixed $D,\tau$, identical reduced affine systems are treated only once. An inconsistent integer row is discarded. We may also discard any branch on which the same grouping test already proves $A,B,E$ or $O$ identically zero. Indeed $D_L\subseteq D$, so masks grouped in that test have equal degree as well as fixed relative height.

**Lemma 3 (why full rank suffices).** In the branch covering a solution at its minimal degree space $D$, if every subgroup sum in (8) is zero, then $D_L=D$.

*Proof.* The rows used to generate $D_L$ are differences of masks from (9). This space annihilates the solution's degree vector. Its classes refine the classes of $D$, and (8) says exactly that each refined class vanishes. Thus $D_L$ is itself a permissible degree space for the given solution. Minimality proves equality. $\square$

Consequently we record only terminals with $\operatorname{rank} L=\dim D$. The degree search and the affine search both have depth at most six. This deals in particular with solutions in which a large equal-degree group splits into several independent vanishing sums whose relative heights are unrestricted.

### 3.3. Encoding an entire family by one line

At full rank the two systems for $d$ and $h$ have the same homogeneous row space. Choose the nonpivot coordinates as parameters. Let $\Delta$ be the least common multiple of the denominators in the reduced homogeneous system. The homogeneous solutions are given by a matrix with integer rows $p_j\in\mathbb Z^k$ divided by $\Delta$, where $k=7-\dim D$. On the free coordinates the rows are $\Delta$ times the coordinate vectors.

Check integrality for the affine system by trying all free residues modulo $\Delta$, and keep any one integral solution $h^0$. Check the degree system with the required parities by trying the prescribed free parities modulo $2\Delta$. These finite tests suffice since changing a free coordinate by $\Delta$ changes every dependent coordinate by an integer. Changing it by $2\Delta$ preserves parity as well. Degree inequalities need not be enforced again. Any extra cases only increase the burden of supplying constructions.

Use formal Laurent variables $Z_1,\ldots,Z_k$ and substitute
$$
                    \widehat z_j=(-1)^{\tau_j}(-2)^{h^0_j}
                                      Z^{p_j}.               \tag{10}
$$
For any actual solution on this branch, the substitution on the lattice generated by the $p_j$ is
$$
              Z^{p_j}\longmapsto
                   (-2)^{h_j-h^0_j}X^{d_j}.                 \tag{11}
$$
It is well defined. Every integral relation among the $p_j$ annihilates both $h-h^0$ and $d$, since both lie in the parameterized kernel. Thus all identities certified on the lattice survive, including those in which more degrees coincide after specialization. The grade of every lattice monomial is the prescribed parity of its degree under (11). All operations with homogeneous pieces below use differences of exponents in this lattice.

When $k=1$ the seven projected integers have greatest common divisor one. Indeed they include $\Delta$ and a common factor would contradict the least denominator. The image of $Z_1$ therefore exists in (11), and its degree is odd since one of the $d_j$ is odd. All powers of $Y=Z_1^2$ are legal even multipliers. This last observation justifies the univariate certificate table below. No roots of binary units are taken.

The enumeration first discards by the two short weight tests of §2.1. To test a weight, combine terms with equal formal exponent, remove a common power of two separately from each coefficient, and use an ordinary signed binary expansion. Any expansion of length within the limit proves the required upper bound. The surviving line records $t,f,k,\tau$, followed by the seven blocks $(h^0_j,p_j)$, with $\tau$ encoded as a mask, the first letter in the least significant bit.

## 4. Verifying the remaining constructions

For every line the verifier reconstructs (10) using exact rational arithmetic and checks (2), including nonvanishing. It uses the following sufficient tests in the listed order, except that every row of type 2 is settled directly by the opposite-pair test. The tests need only verify successful identities.

* **Ratio.** If $A=BQ$, then $T=(B-QA)O$. The checker requires $w(Q)\le2$ and $w(O)\le4$. The first parenthesis, stored after removing one odd unit, costs at most two gates. Its product by $O$ then costs at most three. For $B=AQ$ the same test uses $T=(A-QB)E$.
* **Transposition.** Check the third reduction in §2.1. The quotient has an exact expansion in at most three signed units, or an expansion $s_1+s_2+s_3+s_4$ with $s_1s_4=s_2s_3$. In the latter case it is $s_1(1+s_2/s_1)(1+s_3/s_1)$. These are explicit two-gate certificates. All four units have even grade. Quotients are accepted only upon verifying the polynomial product.
* **Repeated pair.** Expand $AE+BO$ in seven terms on the two representatives. Look for two disjoint pairs with the same ordered input labels and the same ratio of second to first multiplier. Compute one pair in one gate. Its even translate supplies the other, leaving five terms and at most four more gates. Ratios between the raw terms of $E,O$ can be compared before absorbing the fixed unit of the odd representative, since the same ordered labels are required in both pairs.
* **Root.** If $w(T)\le6$, use the root alone.
* **Six summands.** In the remaining cases $k=1$. Use the ordered inputs $1,H$ and the last column's second entry in (4). The file [three_verify.py](three_verify.py) contains twenty lists, each of at most six triples $(j,i,c)$. Each triple denotes $cY^i$ times normalized input $j$, with $j=0,1,2$ and $c$ a signed power of two. The checker adds the indicated terms and tests exact equality with the normalized target.
* **Exceptional identity.** The last cases use
$$
 \begin{aligned}
 D&=1-Y,\quad L=1-Y+2Y^2,\\
 T_*&=1-2Y-Y^2-Y^3+2Y^4-Y^5+2Y^6-4Y^7+8Y^8\\
    &=(1+Y)\big[(2Y^4-1)L+Y^3D\big]+(2-8Y^7)D .
 \end{aligned}                                               \tag{12}
$$
Both $D,L$ are among the normalized inputs. The right side uses five gates, one each for the first binomial times $L$, the bracket, the multiplication by $1+Y$, the last binomial times $D$, and the final sum.
* **Opposite pair.** For row 2 check directly that two of $a,b,c,d$ add to zero. Apply the shortcut of §2.3.

In the two univariate tests the normalization is common substitution $Y\mapsto\pm 2^lY^{\pm1}$, followed by individual free rescaling of each input and the target. This substitution and its inverse both preserve the class of permitted multipliers. The checker chooses $l$ from $-6,\ldots,6$ to keep the coefficient displays small. This range concerns only the coordinate system in which a supplied identity is read. The exponents of the circuits classified in §3 are unrestricted.

### Counts

The complete enumeration gives the following numbers. The first column after $t$ counts visited degree spaces, summed over diagrams before the cone test. The next column counts spaces reaching the sign test. Then come the pairs of spaces and masks passing (7), the affine systems visited, the full terminals passing the integrality and nonvanishing tests, and the lines remaining after the weight tests.

$$
\begin{array}{c|r|r|r|r|r|r}
t&\text{spaces}&\text{tested}&\text{signs}&\text{affine}
   &\text{terminals}&\text{lines}\\ \hline
0&1\,256\,953&94\,385&120\,560&9\,422\,706&152\,352&5\,040\\
1&2\,173\,274&172\,037&41\,168&3\,037\,204&37\,408&1\,440\\
2&158\,171&4\,407&8\,592&190\,510&4\,196&880\\ \hline
 &3\,588\,398&270\,829&170\,320&12\,650\,420&193\,956&7\,360
\end{array}
$$
These are counts of search records. Families may overlap. Even the number of full terminals may depend on which group is chosen for (9), since a nonminimal degree space can lose a terminal under a different choice. Lemma 3 applies to the minimal spaces. For reproducibility the implementation sorts degree groups by cardinality and then by their first mask in the original expansion. The numbers of remaining lines in dimensions $1,2,3$ are $6712,520,128$, respectively. The construction types give

$$
\begin{array}{l|r}
 \text{ratio}&1480\\
 \text{transposition}&3928\\
 \text{repeated pair}&224\\
 \text{root}&624\\
 \text{six summands}&216\\
 \text{identity (12)}&8\\
 \text{opposite pair}&880\\ \hline
 \text{total}&7360
\end{array}
$$

Thus every family retained by the classification admits an even computation in at most five gates. Sections 2 and 3 show that all possibilities have been covered. This proves Proposition 2, and hence Theorem 1. $\square$

## 5. Arithmetic and reproduction

The enumeration source is [degree_three.cpp](degree_three.cpp), using exact integer arithmetic. The independent polynomial reconstruction and positive tests are in [three_verify.py](three_verify.py). Assertions must remain enabled in both programs.

A row system is kept in reduced echelon form with primitive integral homogeneous rows and integral right sides. If the gcd of the homogeneous coefficients does not divide the right side, no integral solution exists. The initial homogeneous rows are mask differences. For rank $r\le6$, all $r$-row square minors have magnitude at most $r^{r/2}\le216$ by the determinant bound using the row lengths. By Cramer's rule the common denominator $\Delta$ divides a nonzero pivot minor. After scaling the reduced rows to this common denominator, each coefficient has magnitude at most 216 as well.

The key of a cached degree space stores the pivot set in seven bits, $\Delta$ in at most eight, and the $r(7-r)\le12$ nonpivot coefficients in nine bits each, biased by 216. This fits in 128 bits. Different possible counts $r(7-r)$ are $0,6,10,12$, separated by at least two fields of nine bits. The positive prefix has between eight and fifteen significant bits, so no two different lengths can give the same key. With equal lengths the pivot set determines the layout. The hash table compares full keys. Affine systems are compared by their complete reduced rows.

Intermediate elimination arithmetic uses widened products followed by checked bounds. The code checks every affine right side used for a projection against $100000$. After multiplication by $\Delta$, adding at most seven such entries, and taking a difference, the magnitude is bounded by $2\cdot7\cdot216\cdot100000$. All these integers and their subsequent normalized valuations fit signed 32-bit arithmetic. In (8) only the valuation or zero status of $c_K$ is needed. Sort relative heights, add coefficients at the current height, and divide an even carry by two when passing to the next height. A nonzero odd carry gives the valuation immediately. A zero carry permits skipping any gap. At most forty raw signs contribute. The separate weight test declines to shorten a coefficient if the relative shift exceeds 56. Each component used in that test has at most eight terms, so the signed sum fits in 64 bits. The cap of 1,500,000 cached spaces per diagram aborts the program on exhaustion. The largest recorded count is 849,487.

To repeat the calculation from this appendix's directory, use Python 3.9 or later and a C++17 compiler supporting 128-bit integers. Both commands use only one thread.

~~~powershell
python -B -X utf8 three_verify.py
python -B -X utf8 three_run.py
~~~

The first checks the positive certificates in the distributed files. The second [rebuilds the enumeration](three_run.py) with g++, compares every record with the supplied files as a multiset, checks the counts by rank, and repeats the positive verification. The enumeration's first argument selects $t$, the next two give the inclusive range of $f$, and the fourth requests family records on standard output. Standard error gives the counts by rank.

The distributed outputs are [row 0](grid_all.txt), [row 1](triple_all.txt), [row 2, diagram 1](odd1.txt), [diagrams 3 and 4](odd34.txt) and [diagram 6](odd6.txt). The file for diagram 2.1 is intentionally empty. The corresponding rank records are [0](grid_all_log.txt), [1](triple_all_log.txt), [2.1](odd1_log.txt), [2.3–4](odd34_log.txt), [2.6](odd6_log.txt). The [certificate counts](three_results.txt) give the constructions by diagram. The [rebuild record](three_rebuild.txt) also includes all aggregate search counts.
