> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# Five targets suffice for a parity change at four auxiliaries

## Statement

A shift–add gate adds two earlier nonzero values after free choices of signs and binary shifts, and keeps the positive odd part of a nonzero result. Shifts in both directions are free. The two parents may coincide. The only initial value is $1$. The cost of a finite list of distinct positive odd targets is the least number of gates that produce all of them.

**Theorem.** There are five explicit integral polynomials in $Z$, of degrees $0,0,0,1,2$ and with positive odd constant terms, whose minimum cost at $Z=2^r$ is
$$
                 C(r)=
 \begin{cases}
           9& r\ \mathrm{even},\\
          10& r\ \mathrm{odd}
 \end{cases}
 \qquad(r>10485552).
$$
The quadratic has nontrivial odd content. This feature matters. Under a primitivity assumption on quadratic targets, six targets are necessary, as proved in the [main theorem](submission.md).

The proof below is independent of any continuation result. Its lower bound lifts a single hypothetical integer circuit to a Laurent identity, uses an irreducible factor to control shared gates, then checks small diagrams by exact arithmetic over finite fields. The associated scripts perform finite checks only. In particular no restriction is placed on the original shifts.

## The five targets

Set
$$
 \begin{gathered}
    K=2400,\qquad u=2^K,\qquad V=u^6Z,\\
    R_2=1+u,\qquad R_4=(1+u)(1+u^2),\\
    C=u^4R_2-1,\qquad A=1+VR_4,\\
    S=A^2-ZC^2,\qquad T=(u-1)S .
 \end{gathered}
$$
The targets are $R_2,R_4,C,A,T$. The first four cost one gate each. All five are integral polynomials in $Z$ with positive odd constant terms.

Temporarily write $X^2=Z$. At even $r$ we may multiply by $X$ for free. Take
$$
     F=A+XC,\qquad J=F+u^6XF,\qquad I=J-uF,\qquad
     Q=I+I/X,\qquad T=X(u^4J-Q).
$$
These are five gates. To check the identity, write
$$
 P=(1+u^6 X)(1-u^4+X^{-1})-u(1+X^{-1}).
$$
Then $XP=(1-u)(A-XC)$ and $FP=Q-u^4J$.

For both parities six gates suffice. Use
$$
 \begin{aligned}
      J_0&=A+VC, & J_1&=C+u^6 A,\\
      I_0&=J_0-uA, & I_1&=J_1-uC,\\
      Q_0&=I_0+Z I_1, & T&=u^4 ZJ_1-Q_0 .
 \end{aligned}
$$
Indeed $J=J_0+XJ_1$, $I=I_0+XI_1$, and the result comes from the even part of the preceding last equation. All multipliers in these six gates have integral binary exponents. The signs and powers of two lost by taking odd parts can be absorbed into later uses. A zero intermediate, if it occurred, could simply be omitted.

## One computation gives a Laurent identity

Treat $u,V$ as independent letters, so that $Z=u^{-6}V$. The sums of absolute coefficients of the five formal targets are $2,4,3,5,18$. All their exponent pairs $(i,j)$ lie in $[-6,7]\times[0,2]$. Write
$$
                       \omega=(K,6K+r).
$$
We shall use the separation
$$
       v\in\mathbb Z^2,\quad \|v\|_\infty\le4368,\quad
       |\omega\cdot v|\le2352
               \quad\Longrightarrow\quad v=0 .             \tag{1}
$$
The bound on $r$ forces $v_2=0$, since $10485552=4368K+2352$. Then $K>2352$ forces $v_1=0$. In particular all distinct formal monomials in the targets are widely separated on evaluation. The targets, distinct from one another and from the root as formal polynomials, remain distinct. Each difference has at most forty signed terms counting multiplicities, so its largest remaining power dominates. All targets are positive at the stated parameters, since their respective leading terms are positive.

Suppose all five targets were produced by $4+g$ gates with $g\le5$. Supply the first four targets for free and stop the ancestry of $T$ at every encounter with one of them or the root. This gives a computation of $T$ in at most $g$ gates even if some of the supplied targets were originally made later. Normalize the first input multiplier of each remaining gate to one by changing its output representative and adjusting its later uses. Keep a final free multiplier to obtain exactly $T$.

Let $s$ be the vector of the remaining binary exponents, including the last free exponent. Expand the computation and subtract $T$. Each signed term has exponent $p\cdot s+\omega\cdot v$. Here $v$ is a monomial vector in one of the target polynomials or the root. For a path in the computation, $p$ is its binary mask of second-edge choices followed by a final one. For a term of the target on the other side, $p=0$. There are at most $32\cdot5+18=178<2^8$ signed terms counting repetitions. Split the vanishing sum at each consecutive gap of at least eight. Each resulting block vanishes separately. At such a gap the sum on the lower side, after clearing denominators, is divisible by the first power above it and has smaller absolute value.

For each pair with distance at most seven impose
$$
                         (p-p')L=v'-v .                    \tag{2}
$$
We claim a rational matrix $L$ exists with a common denominator $1\le q\le48$. First every minor on the left has absolute value at most 48. This is immediate by Hadamard's inequality up to order four. In order five the maximum on the entry cube $[-1,1]$ is attained at a sign matrix by multilinearity. Its determinant is divisible by $16$ after subtracting its first row from the four others. Hadamard's bound $5^{5/2}<56$ then gives 48. In order six orient all rows with nonzero last entry to have last entry one. Their remaining entries are binary. Subtract one such row from the others with last entry one and expand along the last column to reduce to the order-five case.

Take independent rows and a nonsingular pivot minor. Expressing each further row using those pivots and clearing the determinant gives an integer dependence with at most seven coefficients of magnitude at most 48, nonzero on the further row. The same combination of the right sides gives a vector $v_*$ of sup norm at most $7\cdot48\cdot13=4368$. By the distance test,
$$
                       |\omega\cdot v_*|\le7\cdot48\cdot7=2352 .
$$
Equation (1) gives $v_*=0$, proving consistency. Setting nonpivot unknowns to zero gives the claimed denominator by Cramer's rule. Use the empty determinant one at rank zero.

Replace the letters by $u=2^K z^q,\ V=2^{6K+r}w^q$, with independent Laurent variables $z,w$, and multiply the circuit multipliers by the monomials whose exponent vectors are the corresponding rows of $qL$. Each block has a common new exponent by (2), so the identities hold as Laurent polynomials over $\mathbb D=\mathbb Z[1/2]$. Every circuit multiplier is still a unit, meaning a signed power of two times a Laurent monomial.

## The factor that depends on the parameter

Put $B=-C=1-u^4-u^5$. We need the following factorization in the lifted ring.

**Lemma 1.** At odd $r$, $S$ is irreducible over $\mathbb Q[z^{\pm1},w^{\pm1}]$. In any parity, over the extension obtained by adjoining complex constants and a square root of $w$, its two factors
$$
                  1+VR_4\ \pm u^{-3}\sqrt V\, B            \tag{3}
$$
are irreducible and not associates.

*Proof.* First view (3) as quadratics in $\sqrt V$ over $\mathbb C(z)$. Their discriminant up to a square is
$$
                         B^2-4u^6 R_4 .
$$
It is not a square in $\mathbb C(z)$. A rational square root of this polynomial would be a polynomial of degree $5q$. Choose its sign to have constant term one. Its difference from $B$ is divisible by $z^{6q}$, since its sum with $B$ has nonzero constant. The degree bound would then force equality with $B$, which is impossible.

To handle the power substitution, reverse the quadratic. A root $Y$ satisfies
$$
                      Y^2\pm u^{-3} B Y+R_4=0 .
$$
At any point $z_0$ with $u=-1$, $R_4$ has a simple zero and $B=1$. In formal series in $z-z_0$ there is a root of order one. Indeed its constant term is zero, and the nonzero linear coefficient of $Y$ determines each subsequent series coefficient successively. The first is nonzero by simplicity of the zero of $R_4$. This embeds the quadratic extension generated by that root in the series field, with an integer valuation giving $Y$ value one. Hence adjoining a $q$-th root of $Y$ has degree $q$, by Eisenstein at the valuation. The same holds after multiplication by a nonzero complex constant. This proves irreducibility after the substitution $\sqrt V=2^{3K+r/2}(\sqrt w)^q$, first over the rational function field and then in the Laurent ring by the constant coefficient one.

The two factors have the same finite support and different signs at the middle level, so they are not associates. At odd $r$ conjugation of $\sqrt2$ exchanges them. A rational factor of $S$ must therefore take both or neither. This proves the lemma. $\square$

## Small supports in characteristic three

Reduce the lifted identity modulo 3. This preserves units. Use $U=z^q,\ v=w^q$ as coordinates and allow exponents in $q^{-1}\mathbb Z^2$. At odd $r$ the letters $u,V$ become $U,-v$, because $K$ is even. Up to free signs the supplied list becomes
$$
 \mathcal L=\{1,\ 1+U,\ R,\ A_*,\ B_*\},\qquad
 R=1+U+U^2+U^3,\quad A_*=1-vR,\quad B_*=1-U^4-U^5 .
$$
The two polynomials of interest, up to an overall sign, are
$$
                S_*= A_*^2+U^{-6}v B_*^2,\qquad
                T_*=(1-U)S_* .                             \tag{4}
$$
At even $r$ the corresponding ordinary integral-exponent expressions are obtained by reversing the sign of $v$. We explain the transfer of the small support tests to that parity below.

Call a signed monomial multiple of a member of $\mathcal L$ a leaf. An unfolded circuit is obtained by copying every shared gate once per use, giving a binary tree. A gate is common if all paths from supplied symbols to the output go through it.

**Lemma 2.** The following finite support assertions hold for (4).

* Each polynomial requires at least eight leaves. At exactly eight leaves no four-gate computation of $S_*$ or five-gate computation of $T_*$ is possible.
* Neither polynomial is of the form $(1+h)Q+Y$, where $h$ is a signed monomial of nonzero exponent, $Q$ is Laurent and $Y$ one leaf.

*Proof.* We describe the exact checks in `five_small.py`. For the leaf count, retain only shifts with integer coordinates. The other fractional cosets sum to zero separately. In a shortest representation no two occurrences have the same label and shift, since they could be combined or dropped over $\mathbb F_3$.

Start with the target as residual. Choose its first nonzero point in lexicographic order with the $v$-coordinate first. Any solution must cover this point with some shifted label. Try each position of each supplied label at that point and both signs, subtract and continue with up to eight leaves in total. One may reject a residual whose support cannot be covered by the remaining number of translates, ignoring coefficients. The latter covering test is the same recursion with the covered points removed. This is exhaustive by the required contact at every step. The two targets have 13 and 17 support points, respectively. No solution occurs below eight leaves. At eight there are 19 sets of signed leaves for $S_*$ and seven for $T_*$. The lower bound also holds for the even signs since reversing $v$ is an automorphism on the integral lattice after the other cosets are dropped.

To check addition counts, group pairs of leaves with the same two labels, relative shift and relative sign. Replace any selection of at least two disjoint pairs of the same kind by occurrences of one new symbol. Keep their respective overall shifts and signs. Try every such contraction and charge one gate. If the number of remaining leaves is at most the remaining gate budget plus one, accept the expression. These rules are necessary. If a binary tree uses fewer additions as a circuit than its number of leaves minus one, some gate is repeated in the unfolding. Choose such a gate earliest in chronological order. Its two parents must be supplied symbols, because any earlier gate feeding it would also be repeated in the unfolding. Its occurrences are among the tried contractions. At each contraction duplicate labelled shifts are impossible for an original eight-leaf minimum, since expanding them would give duplicate original labelled shifts. None of the 19 or seven sets passes with the indicated budget.

For the second assertion reduce exponents modulo the translation of $h$, using $h=-1$. On the integer lattice the subgroup of identified translations is generated by a vector $(d,e)$ with $e>0$ or $e=0,d>0$. Indeed it is the intersection of the integer lattice with the cyclic subgroup generated by the exponent of $h$. The induced relation is $U^d v^e=\pm1$. This reduction is valid in characteristic three even when a multiplicity is divisible by three. One simply sums coefficients along each coset with the prescribed signs.

If the projected target and leaf are nonzero, some two terms meet. Thus the leaf shift can be taken integral up to the relation, and it suffices to match one of the projected label points with one fixed projected target point and try both signs. The case in which both vanish must also be checked. Only $|d|\le18,\ e\le3$ need be tested. Outside those bounds no two terms coalesce within either support, and the target has more terms than a leaf. For each of these finitely many translations and both signs of the relation, the check gives neither an equal projected pair nor simultaneous vanishing. These tests apply also with the sign of $v$ reversed. For the projected singleton test both signs of every relation are already included. At exactly eight leaves all shifts are integral after absorbing any overall monomial. For the software the first coordinate is packed with stride $256$ on the second one. The search starts in $[-6,7]$ and each of eight contacts changes the first coordinate by at most five, so the encoding is injective even for differences of shifts. In a normalized eight-leaf circuit the integral leaf shifts also make every second-edge shift integral. Follow a path to that gate, take each of its two branches and thereafter only first branches. The difference of the two total shifts is exactly the shift in question. Thus $v\mapsto -v$ is available on the entire normalized circuit in the eight-leaf case. This proves Lemma 2. $\square$

## Removing common gates

We first exclude computations of $T$ with at most four gates after the free supply, for either parity. We also show that a five-gate computation on odd $r$ could have no common earlier gate.

Choose a shortest circuit from the full supply computing any divisor $D$ of $T$ in the dyadic Laurent ring that contains $S$ as a factor. Certainly $T$ itself qualifies. If a common earlier gate is present, then $D=K_0 R_0$, where $K_0$ is the value of that gate and $R_0$ is computed from one by the subsequent gates. Both are dyadic divisors of $T$, computable in strictly fewer gates. At odd $r$ one contains $S$, by Lemma 1, a contradiction. Here and below divisibility by $S$ may first be tested over the complex Laurent ring after the power substitution. For a dyadic divisor containing both factors of (3) the quotient is a monomial in $w$ times a Laurent polynomial in $z$, since all remaining factors divide $u-1$. Its coefficients are dyadic by taking the lowest $w$-coefficient and using $S|_{w=0}=1$.

At even $r$ and at most four gates, the only other possibility is that $R_0$ contains exactly one of the two factors (3). It would be computed from one in at most three gates. Repeatedly split at any common earlier gate in this one-input computation and keep the part containing that factor. We obtain a polynomial equal, up to a monomial, to (3) times a nonzero Laurent polynomial $f$ in $z$, computed from one in at most three gates with no common earlier gate. It has at least six monomials. Indeed for monomial $f$ it has eight. Otherwise each of $f,fB,fR_4$ has at least two terms, since spans add, and they lie in distinct levels of $\sqrt w$. Yet three useful gates without a common earlier gate have at most five leaves. The only way to reach six with distinct final parents is to add a four-leaf second gate to the two-leaf first, making the first gate common. A repeated final parent is itself common. This contradiction disposes of even $r$ as well.

It remains to count the leaves needed for $D$. Up to monomials $D=fS$, where $f$ divides $u-1$ and depends only on $z$. Work modulo 3, where all divisors remain nonzero because $T$ remains nonzero. The span of $f$ in $U$ is at most one. At full span one the complementary factor has span zero, so $f$ is $1-U$ up to a monomial and scalar. At smaller span each coset modulo the integers contains at most one of its terms. If two or more cosets occur, each therefore contains a single monomial. Each corresponding slice of $D$ is a translate of $S_*$ up to signs, requiring at least eight leaves of its own. Thus with fewer than sixteen leaves the computation reduces to one of $S_*,T_*$ up to a free multiplier and the choice of signs described above.

A **port** is a direct occurrence of a supplied symbol as a gate parent, counted before unfolding. Normalize first multipliers and record a binary mask for each path marking every second edge on the path. The total shifts are affine functions of these masks. If two masks ending at the same port have a given difference, their leaf multipliers have a fixed ratio $h$, independent of the port. Pairs with the same oriented nonzero mask difference are disjoint because a binary cube contains no three equally spaced distinct points.

The small topology enumeration below gives just four useful four-gate diagrams with no common earlier gate and at least eight leaves. Two have eight leaves. In the other two, eight of the nine leaves form four pairs with the same ratio. The first two are excluded by Lemma 2. In the latter diagrams a nonzero exponent difference gives the forbidden form $(1+h)Q+Y$. Otherwise combining the pairs leaves at most five leaves. Thus the chosen shortest computation of $D$ has at least five gates.

In particular $T$ needs at least five gates from the full supply in either parity. At odd $r$ any proposed five-gate computation of $T$ would be shortest even among the divisors $D$ considered above, so it has no common earlier gate.

## From diagrams to thirteen formulas

We spell out the exact enumeration. At gate $i$ take each unordered pair with repetition of indices in $\{0,\ldots,i-1\}$, where each zero stands for a fresh port. Retain only diagrams using all gates, with no common earlier gate. The sets of used and common gates are both empty at a port. At a gate take respectively the union and intersection of the two parent sets and insert the gate itself. Unfold the last gate and group the binary masks by terminal port.

Through three gates there are no such diagrams with eight leaves. At four gates we obtain the four diagrams used above. At five gates there are 161 with at least eight leaves. Of these, 52 have exactly eight leaves and are excluded by Lemma 2. A further 19 have all but one leaf paired at a common mask difference. Again a nonzero exponent difference is impossible. If the exponent difference is zero and there are at most thirteen leaves, combination gives at most seven leaves. The only remaining diagrams of this kind have seventeen leaves. Their two eight-mask rows are translates of a cube with three directions, each giving eight pairs. If all three map to exponent zero, those two rows each collapse to at most one leaf. This is impossible as well.

The remaining 90 diagrams are covered by the following table. Each row means
$$
                   T_*=L(X_1+X_2)+M X_3+N X_4,             \tag{5}
$$
where each $X_i$ is a leaf and each of $a,b,c$ a signed monomial. In this table alone abbreviate
$$
       D=1+a,\quad E=1+b,\quad H=1+a+b,\quad J=H+c,
       \quad K_0=DE,\quad M_0=K_0+c .
$$
$$
\begin{array}{c|r|lll}
 \text{row}&\text{diagrams}&L&M&N\\\hline
 1&16&J&1&0\\
 2&9 &J&D&0\\
 3&13&M_0&1&0\\
 4&5 &J&H&0\\
 5&4 &M_0&D&0\\
 6&2 &M_0&D+c/b&0\\
 7&2 &D(E+c)&E&0\\
 8&2 &M_0&K_0&0\\
 9&13&H&D&1\\
 10&11&K_0&1&1\\
 11&5&H&H&1\\
 12&6&H&D&D\\
 13&2&H&H&D
\end{array}
$$

Here is a small check of this conversion, implemented in `five_patterns.py`. Treat each coefficient as a set of exponent vectors in $a,b,c$. In the four-port rows $c$ is absent. The first coefficient always contains zero and all the relevant standard basis vectors. Map these affinely into one actual mask row of the same length, trying every ordered choice of their images. Apply the resulting linear part to all coefficient sets. Check that the collection of rows is exactly the collection of actual mask rows up to translating each row separately and permuting the ports. To compare up to translation, subtract the lexicographic minimum of each row. A translation acts by a common monomial multiplier absorbed into its leaf. The linear part defines the monomials $a,b,c$ by products of the normalized gate multipliers, with their signs included. The check finds exactly the indicated counts.

## The finite-field obstruction

Use
$$
           \mathcal K=\mathbb F_3[x]/(1+x+\cdots+x^{52}).
$$
This is a field. Indeed $3$ has order $52$ modulo $53$, so all nontrivial 53rd roots form one orbit under the cubing map. In particular $x$ has order 53. Since $q\le48$, we may send
$$
             z\longmapsto x^{q^{-1}},\qquad
             w\longmapsto x^{17q^{-1}},
$$
where inverses of exponents are taken modulo 53. This sends $U$ to $x$ and $v$ to $x^{17}$. All signed monomials are sent to elements of
$$
                \mathcal G=\{\pm x^j:0\le j<53\}.
$$
The exponent 17 is just a choice for this one finite obstruction. A putative identity would have to survive every permitted choice.

Let $\mathcal R$ consist of zero and all products of a member of $\mathcal G$ with one of the five specialized labels. Including zero relaxes the test. Let $\mathcal P=\mathcal R+\mathcal R$. The two sets have sizes $531$ and $135045$, respectively. Denote the image of $T_*$ by $t$.

For each row of (5) substitute all relevant elements of $\mathcal G$ for $a,b,c$. When $L\ne0$, test whether
$$
                    t/L-(M/L)y-(N/L)z\in\mathcal P         \tag{6}
$$
for some $y,z\in\mathcal R$. When $L=0$ the direct test is $t=My+Nz$. One can drop a loop with zero coefficient. This exhausts the free choices in (5).

The program `five_field.cpp` performs this check exactly. The following are the numbers of coefficient assignments tested, with all success counts zero.
$$
\begin{array}{c|r}
\text{rows}&\text{assignments per row}\\\hline
1&204156\\
2,3,4,8&601126\\
5,6,7&1191016\\
9,12,13&11236\\
10,11&5671
\end{array}
$$
The reductions from full Cartesian products use only the visible permutations. In row 1 all three letters are interchangeable, in row 2 the last two are interchangeable, and in rows $3,4,8,10,11$ the first two are interchangeable.

For clarity, field elements in the program are represented by two disjoint 53-bit masks for coefficients $+1,-1$. The last digit is normalized to zero by subtracting a multiple of $1+x+\cdots+x^{52}$. A shift is a cyclic rotation followed by normalization. Inverses use polynomial Euclidean division and are checked by multiplication. The final set lookup has a bit filter for negative queries, checked on all of $\mathcal P$ at initialization. Positive queries require full equality against the sorted list of field elements. Thus the check is deterministic and does not rely on an assumption about hash collisions.

There is no five-gate computation on odd $r$. Along with the four-gate exclusion for both parities and the explicit upper bounds, this proves the theorem. $\square$

## Reproduction and scope

The following commands use the review directory as working directory. The Python calculations need only the standard library. The topology script imports the generic diagram enumerator from `six_topology.py`. The field calculation is single-threaded.

~~~powershell
python -B -X utf8 'peer/atlas4/five_check.py'
python -B -X utf8 'peer/atlas4/five_small.py'
python -B -X utf8 'peer/atlas4/five_patterns.py'
g++ -O3 -std=c++17 'peer/atlas4/five_field.cpp' -o 'peer/atlas4/five_field.exe'
& 'peer/atlas4/five_field.exe' 17 1 13
~~~

The recorded outputs are `five_results.txt` and `five_field_results.txt`. The checks verify the explicit upper circuits, the formal support sizes, masses, signs and degree bounds, the small support exclusions, the topology table and the finite field obstruction. The lifting and irreducibility arguments above are mathematical proofs. The [main theorem](submission.md) gives the matching lower bound of five targets among all lists of degree at most two.

For a short independent check of the field arithmetic, the following optional commands compare 100 arithmetic samples against direct polynomial operations over the ternary field, verify 39 coefficient evaluations against the diagram table, and exercise the search on positive instances. They do not repeat the negative search.

~~~powershell
g++ -O3 -std=c++17 'peer/atlas4/five_audit.cpp' -o 'peer/atlas4/five_audit.exe'
python -B -X utf8 'peer/atlas4/five_audit.py'
~~~

The separate record is [five_audit_results.txt](five_audit_results.txt).
