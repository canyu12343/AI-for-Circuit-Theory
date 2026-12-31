> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# A parity change for quadratic targets

## Statement and gates

A shift–add gate takes two earlier nonzero numbers, adds signed binary shifts of them, and keeps the positive odd part if the result is nonzero. Shifts in either direction are free. The two parents may coincide. The input is $1$, and the cost of a list of distinct positive odd targets is the least number of gates producing all of them.

**Theorem.** There are eighteen explicit integral polynomials of degree at most two, with positive odd constant terms, whose cost at $Z=2^r$ for all sufficiently large $r$ is
$$
           C(r)=22\quad(r\ \mathrm{even}),\qquad
           C(r)=23\quad(r\ \mathrm{odd}).
$$
There is also a version with coefficient mass at most $140$, constant terms one, and large degree, valid for every $r>30240$. In particular neither a quadratic degree bound alone nor a coefficient mass bound of $169$ alone suffices to prevent a parity change at four auxiliary gates.

The construction and the lower bound below are independent of any continuation theorem. The large coefficients in the first construction are deliberate. They let us prove an identity in several independent variables from a hypothetical short computation at just one integer argument.

## The eighteen targets

We first give the common formal construction. Use letters $a,b,c,d$ and $h_1,\ldots,h_6$, and put
$$
 \begin{aligned}
     L&=1+a,\qquad M=1+c,\qquad D=1+a+c,\\
     E&=D+bd,\qquad G=M+(d/b)L,\qquad O=bG,\\
     P_+&=E+O=(1+b)(1+c+d)+a(1+d),\\
     P_-&=E-O=(1-b)(1+c-d)+a(1-d),\\
     N&=P_+P_-=E^2-b^2 G^2,\qquad
     H_j=1+\sum_{i=1}^{j}h_i,\qquad H=H_6 .
 \end{aligned}
$$
The targets are the five entries $L,M,D,E,G$, the twelve entries $H_j E,H_j G$ for $1\le j\le6$, and finally $T=HN$.

Here are the two choices of powers. Set $B=10001,\ K=20000$.

* For the quadratic example take
  $$
        a=2^K,\quad b=Z^{1/2},\quad c=2^{KB},\quad
        d=2^{KB^2}Z^{1/2},\quad h_j=2^{K B^{j+2}}.
  $$
  Write $S=K\sum_{i=0}^8 B^i$. It suffices to take $r>2(4536 S+15120)$.
* For small coefficient mass take
  $$
      a=Z,\quad b=Z^{B^2/2},\quad c=Z^B,\quad
      d=Z^{B^3/2},\quad h_j=Z^{B^{j+3}}.
  $$
  Here it suffices to take $r>30240$.

Every target is an integral polynomial in $Z$. In the first version $G$ is constant, $E$ is linear, and $N=E^2-ZG^2$ is quadratic. In the second, $N$ has coefficient mass twenty. Indeed both squares $E^2,O^2$ have mass sixteen, and their terms $2bd,2abd,2bcd$ cancel. This gives mass $140$ for $T$ and at most $28$ for the earlier entries.

For either choice denote the ten binary exponents at the specified source by $\omega$, in the order $a,b,c,d,h_1,\ldots,h_6$. We use the following separation:
$$
 v\in\mathbb Z^{10},\quad \|v\|_\infty\le4536,\quad
             |\omega\cdot v|\le15120\quad\Longrightarrow\quad v=0.   \tag{1}
$$
For the quadratic choice, the bound on $r$ first forces $v_b+v_d=0$. The remaining dot product is a multiple of $K>15120$, so it vanishes. Successive reduction modulo $B$ gives zero in the other nine coordinates, then also in $v_b$. For the second choice the dot product is $r/2$ times an integer, which must be zero. The base-$B$ coefficients have magnitude at most $2\cdot4536<B$, so the same reduction applies.

Every exponent vector in the formal targets has entries between $-1$ and $2$. Thus distinct formal monomials in all targets are well separated in binary exponent. The formal sums are distinct and differ from the input. These statements persist on evaluation by (1) and the bound of $140$ on the sum of absolute formal coefficients, which also applies before the substitutions of the quadratic version. The polynomial $T$ is positive at the stated sources, since its leading monomial comes from $(bd)^2$ in $N$ in both choices. All targets are odd, since their constant terms are odd.

## Upper bounds

The first seventeen entries cost one gate each. Form $D=L+c$ and use the displayed formulas for $E,G$. Each partial sum after these adds a shifted $E$ or $G$. Denote the two last partial sums by $A=HE,\ Q=HG$.

At even $r$ form successively
$$
       F=A-bQ,\quad J=F+bF,\quad I=J+aF,\quad V=I+dI,\quad T=V+cJ.
$$
Here $F=HP_-$ and the four remaining gates multiply $F$ by $P_+$.

For both parities use six gates:
$$
 \begin{aligned}
     J_0&=A-b^2 Q,& J_1&=A-Q,\\
     I_0&=J_0+aA,& I_1&=J_1-aQ,\\
     V_0&=I_0+bd I_1,& T&=V_0+cJ_0 .
 \end{aligned}
$$
These are the even components of the preceding calculation, using $J=J_0+bJ_1,\ I=I_0+bI_1$. All multipliers in the six gates have integral binary exponents. As usual, signs and powers of two removed at intermediate gates can be absorbed into the later shifts.

## From one integer computation to a Laurent circuit

Suppose all eighteen targets could be computed in at most $17+g$ gates, where $g\le5$. Supply the other seventeen entries for free and stop the ancestry of $T$ at each encounter with one of them or with the root. This yields a circuit for $T$ with at most $g$ gates, even if it was originally computed before some other target.

Normalize each gate's first multiplier to one by changing its output representative and absorbing the change into later uses. Keep one final free multiplier to obtain exactly $T$. Denote the exponents of the at most six remaining signed binary multipliers by $s$. Expand the circuit and subtract $T$. Every signed binary term has exponent
$$
                       p\cdot s+\omega\cdot v ,
$$
where $p$ is a binary path vector and $v$ is a monomial vector of a supplied input. Terms of $T$ have $p=0$. Repeated copies encode coefficient magnitudes. There are at most $32\cdot28+140=1036<2^{11}$ terms. Split the vanishing sum at every consecutive gap of at least eleven. Each block vanishes separately. At a gap, after clearing denominators, the sum on the lower side is divisible by the smallest power above it and has strictly smaller magnitude.

For every pair of terms at distance at most ten impose the equation
$$
                    (p-p')L_*=v'-v .                        \tag{2}
$$
We claim a rational matrix $L_*$ exists. Take independent rows on the left and pivot columns. Every square minor of order at most six has absolute value at most $6^3=216$ by Hadamard's inequality. Expressing any further row using these pivots and clearing the determinant gives a dependence with at most seven integer coefficients bounded by $216$, with a nonzero coefficient on that additional row. The same combination of the right sides gives a vector $v_*$ of sup norm at most $7\cdot216\cdot3=4536$ with
$$
                       |\omega\cdot v_*|\le7\cdot216\cdot10=15120.
$$
By (1) it vanishes. This proves consistency, including the case of zero rank by taking the empty determinant to be one.

Choose a common denominator $q$ for $L_*$. Replace each of the ten original letters by $2^{\omega_i} z_i^q$, where $z_i$ are independent Laurent variables. Multiply each circuit multiplier by $z^{q(L_*)_i}$, using its corresponding row. Every previously vanishing block has a common exponent vector in $z$ by (2), so the circuit holds as a Laurent identity. All supplied inputs and the target have rational coefficients, even when the scales of $b,d$ contain $\sqrt2$.

Choose a nonzero linear functional on the six marker coordinates of the $z$ exponents annihilating the multiplier vectors of all gates. This is possible since there are at most five gates. With this grading each gate multiplier has grade zero. The output before the final free multiplier has the grades of $1,h_1,\ldots,h_6$ up to translation. They cannot all coincide. Project onto any nonzero grade present, then put the six marker variables $z_5,\ldots,z_{10}$ equal to one. The root and the five initial targets disappear. Each remaining input is a rational multiple of $E$ or $G$. The output is a nonzero rational monomial times $N$, since all selected terms of $H$ have positive coefficients.

Thus the proposed shortcut gives at most $g$ additions computing $N$ from $E,G$, with arbitrary nonzero rational monomial multipliers in $z_1,\ldots,z_4$. We have enlarged the available coefficient set to absorb all input constants and the final monomial. Zero intermediates can be bypassed.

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

Choose a shortest circuit in the enlarged model. We argue by contradiction under either assumption
$$
            g\le5\ \text{for odd }r,\qquad
            g\le4\ \text{for even }r ,
$$
where $g$ is its gate count. Every gate is used, and none is zero. There is no common earlier gate, meaning a gate other than the output through which all source paths pass. Otherwise $N=K R$, with $K$ the value of that gate and $R$ computed from one by the subsequent gates. Here $K\in\mathfrak a$ is not a unit, and a unit $R$ would contradict minimality. This already excludes odd $r$. For even $r$ the factor $R$ would have to be a monomial times one of $P_+,P_-$. Three gates from one cannot give dimension four. In general $k$ gates from one have support contained, up to translation, in the span of the $k$ exponent vectors of their normalized second multipliers.

Expand each circuit value as a pair of coefficients on the supplied symbols $E,G$, starting from the coordinate vectors $e,f$. Use the actual expansion by the gates and write the output pair as $Y=(U,V)$. Since
$$
             UE+VG=E^2-b^2G^2
$$
and $E,G$ are coprime, both $U,V$ belong to $\mathfrak a$. Neither is zero, since either generator dividing the square of the other would contradict coprimality. In particular each has dimension at least three, so at least four occurrences of each input are necessary.

The entries $U,V$ are coprime. Any common factor divides $N$. The whole of $N$ cannot divide both, since dividing the output identity would then put $1$ in $\mathfrak a$. In the even case a proper common factor would give dimension at least four in each coefficient, hence at least ten leaves in total. Here we used that the convex hull of the support of a product is the Minkowski sum of the two convex hulls. This follows by taking any linear functional with unique maxima on the two finite supports and multiplying the extreme terms. A circuit of at most four gates with no common earlier gate has at most nine leaves. Indeed the final parents are distinct. If the second gate has at most three leaves, the bound follows from $6+3$. With four leaves at the second gate and at most five at the third, use $5+4$. Otherwise every path through the second or third passes through the first. To avoid making it common the other final input must be a supplied symbol.

For the coefficient pair $X$ of either of the first two gates, the determinant $[X,Y]$ belongs to $\mathfrak a$ and is nonzero. Otherwise coprimality of $U,V$ would give $X=hY$ for some nonzero $h\in\mathcal R$. Then both entries of $X$ would be nonzero members of $\mathfrak a$, each requiring at least four leaves, impossible in the first two gates. Thus
$$
      \dim[X,Y]\ge3\quad\text{for }X=e,f
                     \text{ and the two first gate pairs}.    \tag{5}
$$
There must be at least three gates by the eight-leaf requirement.

## The five-gate obstruction

We finish the proof of the theorem by a purely combinatorial lemma. It is convenient to use capital letters $A,B$ for the first two coefficient pairs within this proof only. All parent expressions below suppress nonzero monomial multipliers.

**Lemma 2.** In a two-input circuit with at most five gates, with every gate used and no common earlier gate, (5) is impossible.

*Proof.* Cut the circuit immediately after $A,B$. The suffix uses sources $e,f,A,B$ and has at most three gates. It too has no common earlier gate. With at most two gates it has at most three leaves. With three gates it has at most five. In fact the possible third counts above four without a common earlier gate arise only as $2,4,5$ or $2,3,5$, both giving the form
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

By Lemma 2 the lifted shortcuts cannot exist. The upper bounds therefore give exactly the costs asserted in the theorem. $\square$

## Independent finite verification

The code `determinant_check.py` checks the topology lemma by a second argument. Normalize each gate's first multiplier and introduce a separate variable for its second multiplier. Compute the four formal determinants of (5) in these variables. Any specialization to actual monomial multipliers maps the exponent vectors linearly, then possibly cancels terms. Thus it can only reduce support dimension. All dimensions in the check use integer elimination.

There are $56700$ ranked five-gate diagrams with unordered parents and two named inputs. Of them $2904$ use every gate and have no common earlier gate. Exactly $276$ of these have output coefficient supports both of dimension at least three. Requiring the first-gate determinant to have dimension at least three leaves $45$. Requiring the second leaves none. The same check includes every smaller size. Exact ordered-port counts are also recorded in `determinant_results.txt`.

~~~powershell
python -B -X utf8 'peer/atlas4/determinant_check.py'
~~~

The separate script `quadratic_check.py` performs sparse integer arithmetic on the ten-variable expressions. It checks the eighteen targets and both upper circuits, the exponent signatures in both substitutions, the common-zero parametrization and the exact rank-five relation of the six Jacobian minors. Its short output is in `quadratic_results.txt`. The scripts are independent checks, and neither is used as a premise of the proof.
