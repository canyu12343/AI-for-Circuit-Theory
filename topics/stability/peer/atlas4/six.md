> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# Six targets with a cost period at four auxiliaries

## Statement

A shift–add gate takes two earlier nonzero numbers, adds signed binary shifts of them, and keeps the positive odd part of a nonzero result. The parents may coincide. Signs and shifts in either direction are free. The only initial value is $1$. The cost of a finite target set is the least number of gates needed to supply it.

**Theorem.** There are six explicit integral polynomials of degree at most two, with positive odd constant terms, whose cost at $Z=2^r$ for all sufficiently large integers $r$ is
$$
                 C(r)=
 \begin{cases}
         10& r\ \mathrm{even},\\
         11& r\ \mathrm{odd}.
 \end{cases}
$$
A second list, with coefficient mass at most twenty per polynomial and all constant terms one, has the same costs for every integer $r>21168$. Its degrees are large. Neither example simultaneously imposes degree two and coefficient mass twenty.

The proof uses no continuation theorem. It includes a small finite calculation with support sets in four dimensions. This calculation concerns projections along lines and the topology of at most five gates. It requires no bound on the shifts of a hypothetical circuit. The scripts accompanying this section use only Python's standard library.

## Construction

Use letters $a,b,c,d$ and put
$$
 \begin{aligned}
       L&=1+a,\qquad M=1+c,\qquad D=1+a+c,\\
       E&=D+bd,\qquad G=M+(d/b)L,\qquad O=bG,\\
       P_+&=E+O=(1+b)(1+c+d)+a(1+d),\\
       P_-&=E-O=(1-b)(1+c-d)+a(1-d),\\
       N&=P_+P_-=E^2-b^2G^2.
 \end{aligned}
$$
The six targets are $L,M,D,E,G,N$. Take $B=10001,\ K=20000$.

* For the quadratic list use
  $$
        a=2^K,\qquad b=Z^{1/2},\qquad c=2^{KB},\qquad
        d=2^{KB^2}Z^{1/2}.
  $$
  It suffices to take $r>2(4536 W+10584)$, where $W=K(1+B+B^2)$.
* For the list of small coefficient mass use
  $$
        a=Z,\qquad b=Z^{B^2/2},\qquad c=Z^B,\qquad
        d=Z^{B^3/2}.
  $$
  It suffices to take $r>21168$.

All six targets are integral polynomials in $Z$. In the first list $G$ is constant, $E$ linear and $N=E^2-ZG^2$ quadratic. In the second list the squares $E^2,O^2$ each have mass sixteen. The terms $2bd,2abd,2bcd$ cancel in their difference, giving mass twenty.

Denote the four binary exponents at the given source by $\omega$, in the order $a,b,c,d$. We use the separation property
$$
  v\in\mathbb Z^4,\qquad \|v\|_\infty\le4536,\qquad
  |\omega\cdot v|\le10584\qquad\Longrightarrow\qquad v=0.    \tag{1}
$$
For the quadratic list, the lower bound on $r$ first forces $v_b+v_d=0$. The dot product is then a multiple of $K>10584$, so it vanishes. Reduction modulo $B$ in succession kills $v_a,v_c,v_d$, then $v_b=0$ as well. For the second list the dot product is $r/2$ times an integer, hence zero. The base-$B$ coefficients have magnitude at most $2\cdot4536<B$, giving the same conclusion.

All formal target exponents have entries between $-1$ and $2$. Distinct terms are well separated by (1). Consequently the six formal sums, which are distinct and different from the root, remain so at the stated sources. Indeed in any difference there are at most forty signed summands, counting multiplicities, and the largest remaining power dominates. All targets are odd since their constant terms are odd. The five preliminary targets are positive, and $N$ is positive because its leading term is $(bd)^2$.

## Upper bounds

Form $L,M,D=L+c,E,G$ with one gate each, using the formulas above. At even $r$, five more gates give
$$
       F=E-bG,\quad J=F+bF,\quad I=J+aF,\quad V=I+dI,\quad N=V+cJ .
$$
Here $F=P_-$, and the remaining four gates multiply it by $P_+$.

For both parities six additional gates suffice, as follows.
$$
 \begin{aligned}
       J_0&=E-b^2 G,& J_1&=E-G,\\
       I_0&=J_0+aE,& I_1&=J_1-aG,\\
       V_0&=I_0+bd I_1,& N&=V_0+cJ_0 .
 \end{aligned}
$$
Indeed $J=J_0+bJ_1,\ I=I_0+bI_1$. The six gates take the even component with respect to the involution negating $b,d$ together. All six gates have legal shifts. A sign and a power of two stripped at an intermediate step can be absorbed into its later uses. As usual in these upper bounds, if any intermediate value were zero, its uses could simply be omitted.

## Lifting one integer computation

Suppose the six targets were available in $5+g$ gates for some $g\le5$. Supply the first five targets for free and stop the ancestry of $N$ at each encounter with such a target or the root. This gives a computation of $N$ with at most $g$ gates, even if the original circuit first produced some of the five other targets later.

Normalize the first multiplier of each gate to one by changing its output representative and absorbing that change into its later uses. Keep a final free multiplier to obtain exactly $N$. Denote the exponents of the at most six remaining signed binary multipliers by $s$. Expand the circuit and subtract $N$. Every signed term has binary exponent
$$
                       p\cdot s+\omega\cdot v ,
$$
where $p$ is a binary path vector and $v$ a monomial vector of a supplied input. The terms subtracted from $N$ have $p=0$. Repeated copies encode coefficient magnitudes. There are at most $32\cdot4+20=148<2^8$ terms. Split the vanishing sum at each consecutive gap of at least eight. Each block vanishes separately. At any gap, after clearing denominators, the sum on the lower side is divisible by the smallest power above it and has strictly smaller magnitude.

For every pair of terms at distance at most seven impose
$$
                       (p-p')L_*=v'-v .                   \tag{2}
$$
A rational matrix $L_*$ exists. Take independent rows on the left and pivot columns. Every square minor of order at most six has absolute value at most $6^3=216$ by Hadamard's inequality. Expressing any further row using these pivots and clearing the determinant gives a dependence with at most seven integer coefficients of magnitude at most $216$, with a nonzero coefficient on that additional row. The same combination of the right sides gives a vector $v_*$ of sup norm at most $7\cdot216\cdot3=4536$ with
$$
                       |\omega\cdot v_*|\le7\cdot216\cdot7=10584 .
$$
It vanishes by (1). This proves consistency, including rank zero by taking the empty determinant to be one.

Choose a common denominator $q$ for $L_*$. Replace the original letters by $2^{\omega_i}z_i^q$ with independent Laurent variables $z_i$. Multiply each circuit multiplier by $z^{q(L_*)_i}$, using its corresponding row. Each previously vanishing block has a common exponent vector in $z$ by (2), so the circuit holds as a Laurent identity. The supplied inputs and target have rational coefficients even when $b,d$ have scales containing $\sqrt2$.

We may now allow arbitrary nonzero rational coefficients on the Laurent monomial multipliers. We will show that computing $N$ from $1,L,M,D,E,G$ requires at least five gates, and on odd $r$ at least six. We begin with the special case of just two supplied inputs. It is important in what follows that this restricted problem does not include the root.


## A lower bound on affine support dimension

The dimension of a nonzero Laurent polynomial will mean the affine dimension of its support. It is unchanged by multiplication by a monomial. We work in the rational Laurent ring
$\mathcal R=\mathbb Q[z_1^{\pm1},\ldots,z_4^{\pm1}]$ and write
$$
                    \mathfrak a=(E,G).
$$

**Lemma 1.** The ideal $\mathfrak a$ is proper, and each of its nonzero elements has dimension at least three.

*Proof.* We may extend coefficients to $\mathbb C$ and use $a,b,c,d$ as coordinates with exponents in $q^{-1}\mathbb Z^4$. This reindexes and rescales the monomials without changing dimension. Since $G=O/b$, the ideal there is generated by $E,O$. If a nonzero member had dimension at most two, retain a single nonempty coset of its exponent vectors modulo $\mathbb Z^4$, then divide out a monomial. The result still belongs to the ideal generated by $E,O$ in the integral-exponent Laurent ring, since both generators have integral exponents.

Set $b,d$ to be algebraically independent and substitute
$$
         a=\frac{d(b^2-1)}{d-b},\qquad
         c=\frac{b(1-d^2)}{d-b}.                             \tag{3}
$$
Then $E=O=0$. We show any two Laurent monomials with linearly independent exponent vectors remain algebraically independent under (3). This excludes any relation supported on an affine plane, since after a common translation such a support lies in a lattice of rank at most two. A lattice of smaller rank may be extended by an independent vector. In particular the ideal contains no unit.

For a direct verification take logarithmic derivatives in $b,d$. The four rows corresponding to $a,b,c,d$ are
$$
 \begin{pmatrix}
   2b^2/(b^2-1)+b/(d-b)&-b/(d-b)\\
   1&0\\
   d/(d-b)&2d^2/(d^2-1)-d/(d-b)\\
   0&1
 \end{pmatrix}.
$$
Write $M_{ij}$ for its two-row minors in the stated order. Their only constant linear relation, up to scaling, is
$$
                  M_{ab}+M_{bd}-M_{cd}=0 .                 \tag{4}
$$
Indeed only $M_{ac}$ has a nonzero double residue at $b=1,d=-1$, as seen by multiplying by $(b-1)(d+1)$ before substitution. After removing this minor, the poles at $b=1$ and $d=-1$ eliminate $M_{ad}$ and $M_{bc}$ respectively. The three remaining functions are $b/(d-b),1,d/(d-b)$.

For two exponent vectors $u,v$, the determinant of the logarithmic derivatives of their monomials is the sum of $M_{ij}$ with coefficients $p_{ij}=u_i v_j-u_j v_i$. These coefficients satisfy the elementary identity
$$
             p_{ab}p_{cd}-p_{ac}p_{bd}+p_{ad}p_{bc}=0.
$$
No nonzero multiple of the coefficient vector in (4) satisfies this identity. Thus independent exponent vectors give a nonzero determinant. Their monomials are algebraically independent, since differentiating a polynomial relation of least total degree in characteristic zero would give dependence of their differentials. This proves the lemma. $\square$

## Factorization and earlier gates

The two factors $P_+,P_-$ of $N$ are absolutely irreducible after the substitution $a,b,c,d=2^{\omega_i}z_i^q$. For $P_+$ view it as a polynomial in $z_1$. The leading coefficient is a scalar times $1+d$, and the constant coefficient is $(1+b)(1+c+d)$. These are coprime. A simple linear factor of $1+b$ divides the constant coefficient exactly once, so Eisenstein's criterion applies. The other sign has the same proof. These two irreducibles are not associates, and therefore $E,G$ are coprime. For odd $r$, conjugation in $\mathbb Q(\sqrt2)$ exchanges $P_+,P_-$, making $N$ irreducible over $\mathcal R$. For even $r$, both factors are rational. Each has dimension four because the support contains the constant and each of the four individual letters.

**Two-input bound.** On the odd parity, at least six gates are necessary to compute $N$ from $E,G$ alone with nonzero rational monomial multipliers in the $z_i$.

*Proof.* Choose a shortest such circuit, assuming at most five gates. Every gate is used and none is zero. There is no common earlier gate. Otherwise $N=K R$, where $K$ is the value of that gate and $R$ is computed from one by the subsequent gates. Here $K\in\mathfrak a$ is not a unit, and a unit $R$ would contradict minimality. This contradicts irreducibility over the rational Laurent ring.

Expand each circuit value as a pair of coefficients on the supplied symbols $E,G$, starting from the coordinate vectors $e,f$. Use the actual expansion by the gates and write the output pair as $Y=(U,V)$. Since
$$
             UE+VG=E^2-b^2G^2
$$
and $E,G$ are coprime, both $U,V$ belong to $\mathfrak a$. Neither is zero, since either generator dividing the square of the other would contradict coprimality. In particular each has dimension at least three, so at least four occurrences of each input are necessary.

The entries $U,V$ are coprime. Any common factor divides $N$. The whole of $N$ cannot divide both, since dividing the output identity would then put $1$ in $\mathfrak a$. Hence irreducibility leaves no possible common nonunit factor.

For the coefficient pair $X$ of either of the first two gates, the determinant $[X,Y]$ belongs to $\mathfrak a$ and is nonzero. Otherwise coprimality of $U,V$ would give $X=hY$ for some nonzero $h\in\mathcal R$. Then both entries of $X$ would be nonzero members of $\mathfrak a$, each requiring at least four leaves, impossible in the first two gates. Thus
$$
      \dim[X,Y]\ge3\quad\text{for }X=e,f
                     \text{ and the two first gate pairs}.    \tag{5}
$$
There must be at least three gates by the eight-leaf requirement.

## The five-gate obstruction

We finish the two-input argument by a purely combinatorial lemma. It is convenient to use capital letters $A,B$ for the first two coefficient pairs within this proof only. All parent expressions below suppress nonzero monomial multipliers.

**Lemma 2.** In a two-input circuit with at most five gates, with every gate used and no common earlier gate, (5) is impossible.

*Proof.* Cut the circuit immediately after $A,B$. The suffix uses sources $e,f,A,B$ and has at most three gates. It too has no common earlier gate. With at most two gates it has at most three leaves. With three gates it has at most five. The possible leaf counts above four without a common earlier gate arise only as $2,4,5$ or $2,3,5$, both giving the form
$$
                  (1+u)(vP+wQ)+yR                         \tag{6}
$$
up to an overall monomial, with sources $P,Q,R$ and nonzero monomials $u,v,w,y$. The parents may repeat.

We use two consequences.

1. Suppose $X$ is one of $e,f,A,B$ and each determinant $[X,Z]$ against these four sources is a monomial or zero. Then **every** suffix leaf $Z$ must have $[X,Z]\ne0$. With at most four leaves, a zero leaves at most three terms in $[X,Y]$. In (6), a zero among the repeated pair also leaves at most three. A zero at $R$ leaves a product of two binomials, of dimension at most two. Each violates (5).
2. If only two sources $P,Q$ can be used in the suffix, and $[P,Q]$ has dimension at most one, we again have a contradiction. Write $Y=xP+yQ$. Then $[P,Y]=y[P,Q]$ and $[Q,Y]=-x[P,Q]$, so $x,y$ each need dimension at least two, hence at least three occurrences of the corresponding source. This exceeds five leaves.

We now inspect the first two gates.

* Suppose $A$ uses both $e,f$. If $B$ also uses both directly, consequence 1 for $e$ and $f$ leaves only $A,B$ in the suffix. Their determinant is a binomial, so consequence 2 applies. If $B$ repeats a supplied symbol, say $e$, consequence 1 for $e$ forbids $B$, although it must be used. If $B$ repeats $A$, consequence 1 for $A$ forbids $B$ in the same way. Finally let $B$ use $A,e$, up to symmetry. Consequence 1 for $e$ and $A$ leaves only $f,B$, whose determinant is a binomial.
* Suppose $A$ repeats $e$, up to symmetry. If $B$ does not use $f$, consequence 1 for $e$ forbids $B$. If $B$ uses $f$ exactly once, the same consequence leaves only $f,B$ in the suffix. The determinant is a monomial or binomial, so consequence 2 applies. It remains that $B$ repeats $f$. Now $U$ comes from the suffix leaves $e,A$, and $V$ from $f,B$. Two or fewer occurrences in either group give dimension at most two. Indeed all those terms lie in at most two translates of a single line, the direction given by the corresponding repeated-input gate. Each group thus needs at least three leaves, again impossible.

This proves the lemma. $\square$

By Lemma 2 the proposed circuit is impossible, proving the two-input bound. $\square$

## Projections of the support

For support arguments we work over $\mathbb C$, with rational exponents in the four letters. Replace the input $G$ by $O=bG$. This changes only a free multiplier. All references to rational circuits, including the use of the two-input bound, are made before this change. Identify each monomial with its exponent vector. The common support of $P_+,P_-$ is
$$
              \mathcal S=\{1,a,b,c,d,ad,bc,bd\}.
$$
The six available supports $1,L,M,D,E,O$ are subsets of $\mathcal S$. We call a monomial multiple of one of these polynomials a leaf. Each leaf meets at most one of the eight doubled vertices $2s$ for $s\in\mathcal S$, since its support is a translate of a subset of the binary cube. All eight occur in $N$, with coefficient $+1$ at the four from $E$ and $-1$ at the four from $O$. At least eight leaves are therefore necessary.

Consider a rational line of exponents with primitive integral direction $t$. Pass to Laurent coordinates in which this direction is one coordinate axis, and fix that coordinate at a nonzero complex number. More precisely, clear a common exponent denominator, extend the primitive vector $t$ to a lattice basis, and give the first basis monomial a nonzero complex value. Terms on a line parallel to $t$ may coalesce. The resulting support lies in the quotient by the line. Call this operation projection with specialization. It can kill any prescribed binomial with a nonzero exponent difference in that direction. A **doubled pair** means two leaves and copies of those leaves translated by the same exponent vector. In testing necessity below, we even allow arbitrary coefficients on the four copies.

**Lemma 3 (finite projection test).** For every such projection of $N$ the following hold.

1. The result cannot be a sum of at most three projected leaves.
2. If it is a sum of four projected leaves, or a doubled pair and a fifth projected leaf, the direction is a coordinate axis.
3. If a doubled pair suffices, the direction is $b$ or $d$, and the two underlying symbols are $E,O$.

Here and below a nonzero scalar or translation of the whole expression has no effect on the assertion.

*Proof.* We give the finite calculation in detail. The companion file `six_projection.py` is a direct implementation using tuples of integers and exact elimination. The target polynomial for the calculation is
$$
             N=D^2+(bd)^2-b^2M^2-d^2L^2-2ac\,bd .            \tag{7}
$$
Outside the following list, all fourteen target terms remain distinct and each projected leaf meets at most one of the eight doubled vertices. List the primitive directions of

* all nonzero differences of target exponents,
* all nonzero differences within $\{2s-x:s\in\mathcal S,\ x\in X\}$, for $X$ equal to the support of $E$ or $O$ separately.

The second test suffices because each supplied support is contained in one of the two. Opposite directions count once. This gives 257 directions.

For a given direction let $P$ be the target points with a single preimage, and $Q$ all projected target points, ignoring cancellation. Thus $P$ is mandatory and $Q$ possible. Use the same convention for each supplied support. A convenient quotient coordinate map is
$$
                        x\longmapsto t_j x-x_j t
$$
for the first nonzero entry $t_j$. First find the least number of translates of possible supplied supports that cover $P$. This is a small set cover calculation. At each step choose a remaining point $p$ and try each translate $p-x$ where $x$ is in a projected supplied support. Remove the covered points and continue. The counts are
$$
\begin{array}{c|rrrrrr}
\text{minimum cover}&2&4&5&6&7&8\\\hline
\text{directions}&2&5&19&64&147&20 .
\end{array}
$$
The two directions at two are $b,d$. Those at four are $a,c,a/b,c/d,bd$, with a monomial denoting its exponent direction.

Here is a second finite test used for the small covers. A column is specified by its supplied label and its translation. To test a sum of at most $k$ columns, first cover a missing mandatory target point as above. When all mandatory target points are covered, a point outside $Q$ mandatory for one chosen column and possible for no other must be covered by a further column. If neither requirement forces a point, test the current set and, if necessary, continue with a column meeting the target or an earlier column. These choices are exhaustive for a shortest solution. Any disjoint remaining group would sum to zero and could be removed. The same argument shows that no arbitrary fractional translations need to be guessed, since a first contact with a known point fixes the translation by subtraction. This also holds for the test of a prescribed shape at length $k$ once all shorter unrestricted sums are excluded. Coincident labelled translates could be combined and would give such a shorter sum.

At the prescribed length the doubled-pair test simply requires two disjoint pairs of equal-labelled columns with the same displacement. For the tests retaining exact coefficients, check membership of the target in the span of the chosen columns by ordinary rational elimination. Their entries are rational in all cases where this check is used, and consistency is unchanged on extension to complex coefficients. The following are the outcomes.

* At minimum cover five, none of the nineteen directions admits a doubled pair and one further column, even with the mandatory and possible supports only.
* At minimum cover four, all five directions fail the doubled-pair test at four. The direction $bd$ fails also the unrestricted four-column test and the doubled-pair-plus-one test at five. These are again just support tests.
* For $a/b,c/d$, covering the whole of $Q$ would need six columns. Each of the two nonsingleton target fibers vanishes precisely when the indicated monomial is $1$ or $-1$, by (7). At either specialization, elimination excludes all sums of length at most four and every doubled pair with one more column.
* For $b,d$, covering $Q$ would need five columns. The four nonsingleton target fibers vanish precisely at $1,-1$. At either specialization no sum of length at most three survives elimination. There is exactly one set of four labelled translates passing the doubled-pair test and elimination. It uses two $E$'s and two $O$'s.

For example, at $b=1$ the last possibility is $N=a(1-d)(E+O)$. It is essential to retain this possibility rather than to assert a universal five-leaf bound after projection. The cases above prove all three assertions. $\square$

## Path masks and eight leaves

Take a shortest computation for the full supply. We have only two cases to disprove, at most four gates for either parity or five gates on the odd parity. There is no common earlier gate. Otherwise $N=K R$ with $K$ an earlier gate and $R$ computed from one by the subsequent gates. A monomial factor could be bypassed, since one is supplied. At odd $r$ the rational irreducibility of $N$ rules out this factorization. At even $r$ there would be at most three subsequent gates, yet the nonmonomial $R$ must be a monomial multiple of $P_+$ or $P_-$. Each needs at least four gates from one by dimension. Indeed after normalizing the first multipliers, the support up to translation lies in the span of the remaining exponent vectors, one per gate.

Unfold the circuit to its addition tree. A port is a direct occurrence of a supplied input as a gate parent, counted before unfolding. Different ports may carry the same symbol. Renormalize first multipliers after changing $G$ to $O$. A path gives a binary mask recording the gates at which it took the second multiplier, with zero elsewhere. Distinct paths have different masks, as seen at their first divergence. The exponent shift of a leaf is an affine function of the mask, with linear part given by the normalized second multipliers. Its scalar multiplier is a fixed scalar times a product of the normalized scalars raised to those same mask entries.

The linear part has rank at least four. If a nonzero linear functional on the four coordinates annihilated it, the width of the output in that direction would be at most that of $\mathcal S$. But $N=P_+P_-$ has twice that width since the two extreme parts of each factor multiply without vanishing. The width is positive because $\mathcal S$ contains the origin and all four basis vectors.

We record a restriction on any representation by exactly eight leaves. Each must meet a different doubled vertex, so its scalar is fixed by that vertex. Examine the pair of exponents in $b,d$ in (7). Each leaf meets only one even-even position in those two coordinates, and at each such position all participating leaves have the same sign.

* At $(0,0)$ three leaves must give the nine units of $D^2$. Each must supply three and therefore comes from $D$ or the corresponding part of $E$. The shifts at the assigned corners are $1,a,c$, respectively, since no term can lie outside the triangle of $D^2$.
* At $(2,2)$ one leaf comes either from the root, shifted by $(bd)^2$, or from $E$ shifted by $bd$.
* At $(2,0)$ two negative leaves must give the four units of $M^2$ and cannot introduce terms outside its line. Each must supply two and comes from $M$ or the corresponding part of $O$. The two shifts for $O$ are $b,bc$. At $(0,2)$ the analogous choices are $L,O$ with shifts $d,ad$ for $O$.

Consequently the positive and negative leaves use disjoint ports. Write $r_0,r_a,r_c,r_t$ for the indicators of choosing $E$ in the first two bullets in the order just given. Let $m_0,m_c$ and $l_0,l_a$ indicate choosing $O$ in the two pairs of the last bullet. The remaining position $(1,1)$ must give $-2ac$. Comparing the coefficients of $ac,1,a,c$ gives
$$
   m_c=l_a=1,\qquad
   r_0+r_t=m_0+l_0,\qquad
   r_a+r_t=m_0+1,\qquad r_c+r_t=l_0+1 .                     \tag{8}
$$
If $r_t=0$ then $m_0=l_0=r_0=0$ and $r_a=r_c=1$. This requires six distinct labels. If $r_t=1$ there are two types. Either every label is $E$ or $O$, or up to exchanging $a,c$ and $b,d$ together, the label multiplicities are
$$
                     D:2,\qquad E:2,\qquad O:3,\qquad L:1 . \tag{9}
$$
Here the differences between the shifts of the two $D$'s and of the two $E$'s are respectively $c$ and $bd/a$ in multiplicative notation. Their exponent vectors are independent. In particular a sum of eight leaves using at most three labels can only use $E,O$.

## The finite topology calculation

Group the unfolded masks by terminal port. If two masks to the same port have difference $\delta$, their corresponding leaf multipliers have a fixed ratio $u_\delta$, independent of the port. For each nonzero difference take the lexicographically positive orientation and count how many pairs share it, say $m_\delta$. The pairs for this difference are disjoint because three successive points with the same nonzero difference cannot be binary. Write $\ell$ for the number of leaves. Thus
$$
                    N=(1+u_\delta)Q+R
$$
where $R$ is a sum of $\ell-2m_\delta$ leaves. If that number is at most three, the exponent of $u_\delta$ must be zero. Otherwise specialization at a root of the binomial contradicts Lemma 3. With zero exponent, combine each pair to reduce the count to at most $\ell-m_\delta$.

Here is the full small enumeration. At gate $i$ take each unordered pair with repetition from $\{0,\ldots,i-1\}$, where 0 means a new port at every occurrence. Retain only diagrams using all gates and having no common earlier gate. For a port both the used and common sets of gates are empty. At a gate take respectively the union and intersection of the two parent sets and insert the gate itself. Unfold the final gate, branching on each parent and marking the second edge in that gate's mask coordinate. Drop diagrams with fewer than eight leaves.

There are no remaining diagrams through three gates. With four gates there are two with eight leaves and port multiplicities $(2,3,3)$, and two where pairing with remainder at most three reduces to at most seven leaves. With five gates the results are
$$
\begin{array}{l|r}
\text{class}&\text{count}\\\hline
\ell=8 &52\\
\ell>8,\ \ell-2m_\delta\le3,\ \ell-m_\delta\le7&66\\
\ell>8,\ \ell-2m_\delta\le3,\ \ell-m_\delta=8&6\\
\ell>8,\ \ell-2m_\delta\le3,\ \ell-m_\delta>8&2\\
\ell>8,\ \text{no such small remainder}&35
\end{array}
$$
In the middle three rows take a difference with largest pair count. The six diagrams reducing to eight have just three ports. The two in the next row each have at least two distinct lex-positive differences with remainder at most three. They are independent since their entries lie in $\{-1,0,1\}$. They would both belong to the kernel of the shift map, contradicting rank at least four.

The exact eight-leaf diagrams at five gates have multiplicities
$$
              (1,1,3,3),\qquad(2,2,2,2),\qquad(1,1,2,2,2).
$$
The counts are $32,9,11$ respectively. In the last group all three repeated ports have the same mask difference up to sign. The file `six_topology.py` verifies these assertions and the remaining shapes below directly by the given rules.

We can now remove every diagram except the final 35. Four gates cannot suffice, since $(2,3,3)$ cannot split into the positive and negative groups of four. At five gates we are on the odd parity. The all-$E,O$ possibility in (8) violates the two-input bound, after restoring $G$. This argument also applies if an eight-leaf representation arose by combining pairs, because none of the resulting eight leaves could be zero and every original port retains its label. Six different labels are impossible. The multiplicities in (9) cannot arise from the two four-port profiles. In the five-port profile, $O$ requires a double and a single port, and $L$ a single. The remaining double ports would be for $D,E$ and must have the same mask difference up to sign, whereas their required exponent differences are independent.

## The last four shapes

Write $R_j=u_1+\cdots+u_j$ for sums of nonzero monomials. Use $X,Y,Z_0,W_0$ for leaves, so each includes its own shift and scalar. The last 35 diagrams have the following forms.
$$
 \begin{array}{c|r|l}
  \text{port counts}&\text{number}&\text{expression for }N\\\hline
  (1,3,3,3)&5 &R_3(X+Y+Z_0)+W_0\\
  (1,4,4)&16 &R_4(X+Y)+W_0\\
  (3,4,4)&5 &R_3(X+Y+Z_0)+u_4(X+Y)\\
  (2,4,4)&9 &R_2(X+Y+Z_0)+(u_3+u_4)(X+Y)
 \end{array}
$$
To check the formulas in the enumeration, subtract the least mask of each port from all its masks. The long ports give identical sets. The short port gives, up to translation, a subset of that set. Translating masks multiplies all corresponding monomials by the same unit, giving exactly the displayed forms after renumbering.

In each of the first three rows take any two monomials in the indicated $R_j$ with different exponents. Specialize at a root of their sum. In the first row four leaves remain. In the next two rows a doubled pair and one more leaf remain. By Lemma 3 every nonzero exponent difference in $R_j$ is therefore parallel to a coordinate axis. All its exponents must lie on a single line. Indeed two independent such differences from the same point would give a third difference with two nonzero coordinates.

If $R_j$ reduces to one term or zero, there are fewer than eight leaves. Otherwise $R_j$, up to a monomial, is a nonconstant one-variable polynomial with nonzero constant coefficient in a Laurent coordinate along this line. Specialize at a nonzero root. At most two leaves remain, contradicting Lemma 3.

In the last row $R_2$ must have nonzero exponent difference, since combining two terms of equal exponent leaves at most seven leaves. At a root of $R_2$, only the doubled pair remains. Lemma 3 forces the labels of $X,Y$ to be $E,O$. The label of $Z_0$ must then also be $E$ or $O$. Indeed
$$
                        R_2 Z_0 \in (E,O).
$$
Under (3) none of $1,L,M,D$ vanishes. If $Z_0$ carried one of these labels, substituting into the identity after choosing roots for the fractional exponents would force a nonconstant monomial to be constant. Raising to the common denominator contradicts the monomial independence proved in Lemma 1. Thus only $E,O$ occur, and restoring the original rational circuit contradicts the two-input bound once more.

This proves the two lower bounds from the full supply, and therefore the theorem. $\square$

## Reproduction

The following commands run from the review directory. All exponents remain symbolic. The large integer target values are never constructed.

~~~powershell
python -B -X utf8 'peer/atlas4/six_check.py'
python -B -X utf8 'peer/atlas4/determinant_check.py'
python -B -X utf8 'peer/atlas4/six_projection.py'
python -B -X utf8 'peer/atlas4/six_topology.py'
~~~

The first script verifies both circuits, the target exponents and masses, the parametrization and the rank-five relation among the logarithmic minors. The second independently checks the two-input topology lemma by assigning a fresh formal multiplier at each gate. It leaves no five-gate diagram satisfying all four determinant conditions. The last two scripts implement the finite calculations of this proof. Their combined output is retained in `six_results.txt`.
