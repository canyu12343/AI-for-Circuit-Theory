# The threshold for instability of minimum shift–add cost

*Research proof for rigorous review. The small polynomial computation uses exact rational certificates. The concrete lower bound establishing sharpness separately needs two finite field searches. No proof-assistant verification of this classification or claim of priority is made.*

## 1. A uniform dichotomy through four auxiliaries

Start from 1. Each gate stores the positive odd part of a nonzero signed dyadic sum of two earlier labels. The two multipliers may be any signed integral powers of two, independently. Repetition and sharing are unrestricted. Cost counts gates. There is no depth or storage constraint.

Let \(P_1,\ldots,P_n\in\mathbb Z[X]\), with all coefficients of absolute value at most \(M\ge1\), be arbitrary. Call \(N\ge1\) valid if \(P_i(2^N)\) are distinct positive odd integers greater than 1. Let \(\mu(N)\) be minimum cost minus \(n\). Put
\[
 D_k=2^k k!,\quad
 J_k=1+\lceil\log_2(2M(2^{k+1}+1))\rceil,\qquad
 W_k=2 J_k(k+1)D_k .
\]

**Theorem.** Let \(0\le k\le4\), and suppose a valid \(N>W_k\) satisfies \(\mu(N)\le k\). At every valid \(N'\) we have
\[
                    \mu(N')\le\mu(N)
\]
provided either \(k\le3\) or \(N'\equiv N\pmod2\). In particular on all sufficiently large valid indices:

* \(\min(\mu(N),4)\) is constant.
* \(\min(\mu(N),5)\) depends at most on parity.

The thresholds depend on coefficient height, **independently of the degree, number of monomials, and number of targets**. The hypotheses deliberately do not fix any part of the wiring. The example in [argument.md](seven-proof.md), whose ordinary coefficient height is two, shows why one cannot drop the parity qualification for \(k=4\).

## 2. A lift preserving the output equations

Prune the original program so there is a designated first gate for each target and \(l\le k\) other gates, called helpers. Regard earlier targets as fresh anchors with their known polynomials whenever they occur on the right. Express each gate between odd labels with one of its three terms shifted, using signs and one positive integral shift. This follows by dividing out common powers and using parity. For a helper we solve for its output: one parent is multiplied by \(2^{i_j}\) and the other left unscaled, or both multiplied by \(2^{-i_j}\), with signs. Each target gate has one private shift \(s\), which occurs only in its own output equation since we reset at targets.

Unfold the helpers recursively in each target equation. It has at most \(2^{l+1}+1\) shifted copies of anchor polynomials including the output. Each slot has coefficient bounded by \(M\), times a power
\[
               2^{dN+a\cdot i+e s}.
\]
Here \(e\in\{0,1\}\) and in each helper coordinate \(a_j\) all entries lie in \(\{0,1\}\) or all in \(\{0,-1\}\), since any path visits that gate at most once. Sort by actual exponent and split at gaps of at least \(J_k\). Each block sums to zero. Indeed, before a cut at exponent \(z\), in any one polynomial copy the exponents of the lower terms are distinct integers at most \(z-J_k\), so the lower absolute mass is at most \(2M\,2^{z-J_k}\). Thus the total lower sum has magnitude below \(2^z\) and is a multiple of \(2^z\) by the equation. This argument also holds for negative exponents. The estimate by a geometric sum is essential for the uniformity in degree.

Record each adjacent exponent difference in a block, with integer right side of magnitude less than \(J_k\). Eliminate each private shift separately: if a row contains it, its coefficient is a unit, so use this row as pivot. The remaining equations have form
\[
                A i+cN=b,\qquad |A_{ij}|\le2,\quad |b_j|\le2J_k.
\]
The equations of slopes \(A v=-c\) admit a rational solution. Indeed a chosen maximal independent set of \(r\) rows expresses any additional row in an integer dependence on them with sum of absolute coefficients at most \((r+1)D_k\), by signed minors on \(r\) independent columns. The coefficient on the additional row is nonzero. Such a dependence applied to \(b\) has magnitude at most \(W_k<N\), yet is an integer multiple of \(N\), hence zero. The empty determinant is one. Recover a rational slope for each private shift by its pivot, using zero when unconstrained.

In the Laurent ring \(\mathbb Q[Z^{1/q},Z^{-1/q}]\) for a common denominator \(q\), multiply each numerical multiplier \(2^a\) by the monomial \(Z^\lambda\) for its assigned slope. Replace the input parameter \(2^N\) by \(2^NZ\). Recompute helpers recursively. Every target gate now gives its prescribed polynomial \(P_i(2^N Z)\): all terms of an old zero block acquire the same slope. At \(Z=1\) every vertex returns its original number. The allowed elementary units in this formal calculation are \(\pm2^a Z^b\) for integer \(a\) and rational \(b\) in the chosen lattice.

## 3. Component accounting

Use grades modulo the integers. A component of a Laurent polynomial is its sum of terms at one grade, the exponent modulo 1. Work with nonzero components up to elementary units. Two such components in the same class give the same odd part at the destination after each is separately translated to grade zero and evaluated at \(Z=2^{N'-N}\), or both evaluate to zero. In particular all anchors are homogeneous, meaning they have one grade, and two different anchors have different classes since their original labels at \(Z=1\) are distinct odd positives.

One gate suffices to produce a nonzero component class when both parents contribute at its grade. Translate all components to grade zero separately; the adjusted multipliers have integral slopes. A single contribution is free, including when one contribution evaluates to zero at the destination. A zero evaluated value can be omitted, propagating that zero symbolically. Consequently a formal program for classes supplies a numerical program at every valid destination of no greater cost. A repeated class can be reused chronologically.

Call a vertex mixed if it has at least two grades. The first mixed vertex costs zero, since the two inputs translate to different grades. The second costs at most two, since the largest support then has size two. The last mixed vertex \(V\) needs at most one gate for all its projected classes. In its first later use the result is homogeneous. If the other parent is different, all components contributed by \(V\) away from the output grade must cancel with that partner. Their classes are therefore already available before this use; at most the one at the output grade needs to be computed, from the parents of \(V\). There is no timing conflict as we choose the first use. In case of a repeated input the homogeneous output equals \((1+F)V\) up to a unit. If the grade of \(F\) has order \(r\), multiplication by \(1-F+\cdots+(-F)^{r-1}\) gives \((1-(-F)^r)V\). This is nonzero since the left side has \(r\) nonzero grades. All components of \(V\) have the same class by comparing components and cancelling the common nonzero homogeneous factor in the Laurent domain. Computing any one suffices. If there is no use, omit \(V\).

For one, two or three mixed vertices the total charges are at most \(0,1,3\), respectively. All other vertices cost at most one. This proves the first assertion and also covers four helpers when fewer than four are mixed.

When the displacement is even the same argument works with grades modulo \(\tfrac12\mathbb Z\). Indeed the adjusted multipliers of classes then have slopes in \(\tfrac12\mathbb Z\), still giving signed dyadic powers at evaluation. We use this especially when the first mixed vertex loses its mixing after this change of grades.

## 4. If ordinary projection were too expensive

Assume that the displacement is even. The only case left has exactly four helpers, all mixed for grades modulo the integers. Call them \(M_1,N_1,O,V\) in chronological order, and use the **original** grades throughout this section. Write
\[
                      M_1=A+U B
\]
up to a unit, for two earlier anchors \(A,B\), possibly equal, and write \(u\ne0\) for the grade of \(U\). If \(2u=0\), grading modulo half-integers makes \(M_1\) homogeneous and proves the result. Hence assume \(2u\ne0\).

Suppose \(N_1\) has support of size \(s\), costing at most \(r\) gates, where \(r\) counts its nonzero components receiving two contributions. Then \(s\ge2\), \(s+r\le4\). The charge at \(O\) is at most \(s\), and at \(V\) at most one. Thus the only possible overrun is a single gate. Throughout we may assume there is no saving in this projected computation. Concretely:

1. Equality holds in \(s+r\le4\), so \(N_1\) uses \(M_1\) twice, with no component cancellation to zero. Up to a unit \(N_1=(1+f)M_1\). If \(s=2\) the two supports agree, and the grade of \(f\) is zero since \(2u\ne0\). If \(s=3\) choose the ratio of the two copies so that the grade of \(f\) is \(u\); the support is \(\{0,u,2u\}\). If \(s=4\) all its components are copies.
2. At \(O\) there are \(s\) new classes, each requiring two terms. The incoming supports therefore both have size \(s\), agree after translation, and this is exactly the output support. When \(s>2\) both parents must be \(N_1\). At \(s=2\) the support is a translate of \(\{0,u\}\).
3. Each charged helper class is distinct from all other charged classes and from every anchor, and each charged helper must have a use in the projected circuit. Otherwise reuse the earlier copy or remove the unneeded gate, saving one. This applies even if the coincident target occurs later. At \(V\) there must be exactly one new class \(S\). All others are copies in the first-use construction, and are represented by their original owners.
4. In every target gate both parents must contribute to the output grade, since a single contribution gives its class for free. Hence their translated supports must coincide: off the output grade every component must cancel. A mixed parent can only be paired with a mixed parent. A repeated input yielding a homogeneous output requires all its component classes to agree, by §3.

Call a target gate involving a helper an exit. An exit involving \(O\) must pair it with \(V\): no class of \(O\) matches any earlier helper or anchor, and its classes are mutually distinct. If some exit pairs \(V,O\), it must use \(S\) at its output grade since this class is new. All other components of \(V\) thus match specific, unique components of \(O\). In particular each such match fixes the relative unit of the two parents by cancellation. The exit target is unique up to a unit, hence unique among the actual targets. No exit of \(V\) with a different partner is possible: its off-\(S\) components have classes available only at \(O\), and its classes cannot all agree. A first repeated exit of \(V\) instead would require all its classes to be \(S\), so would preclude an \(O,V\) exit altogether.

The only possible expenditures of the \(s\) new classes of \(O\) are the at most two inputs needed for the one charged component \(S\) of \(V\), and the single \(O\) class at the output grade of the possible unique \(O,V\) exit. This counts actual uses of projected labels, not the vanishing terms of the original expressions. In particular \(s=4\) is impossible.

### The case \(s=2\)

If there is no \(O,V\) exit, \(S\) must use both different components of \(O\). Hence \(V\) combines two copies of \(O\) aligned at different grades, leaving two singleton components in distinct grades because \(2u\ne0\). It has support three, with distinct classes. It can neither repeat nor pair with any other available parent to give a target, a contradiction.

With an \(O,V\) exit, \(S\) must use the other component of \(O\) than the one serving the exit. Substitute the birth of \(V\); then two copies of \(O\) contribute at the output grade with different components. Away from that grade the two copies have one contribution each, at the distinct grades \(u,-u\). The remaining term from the other parent of \(V\) must cancel both and must also contribute to \(S\) at grade zero. No earlier support has size three. This excludes \(s=2\).

### The case \(s=3\)

Here an \(O,V\) exit is necessary, and \(S\) has to use two distinct classes of \(O\). Consequently \(V\) combines \(O\) twice and the exit has the form
\[
                          T=(\alpha+\beta+\gamma)O .                \tag{1}
\]
Each of the units in (1) contributes a different component at the output. Also \(O=(1+g)N_1\) up to a unit, with translation by the grade of \(g\) permuting the three-element support of \(N_1\).

No other exit can use \(N_1\). Its size excludes \(M_1\), its one new class (the middle component) excludes repetition, and \(O,V\) were already treated. If \(g\) has grade zero, in the projected calculation compute the one new component of \(N_1\), then the output-grade part of \((\alpha+\beta+\gamma)N_1\) in at most two gates, then multiply by \(1+g\) in at most one repeated-input gate. This uses at most four gates for the four helpers and the target, so it suffices.

Otherwise translation by the grade of \(g\) permutes the three grades without fixed points. The support is a coset of the order-three subgroup, so \(u\) has order three. By exchanging copies, take \(g\) of grade \(u\). Normalize the three-term expression in (1) to \(1+h+k\) with \(h\) of grade \(u\) and \(k\) of grade \(-u\). Its global unit factor has grade a multiple of \(u\), since the support of the product before this factor stays in that subgroup. We can choose which term to factor out so that the product below is at grade zero without an outside shift of nonzero grade:
\[
                    (1+f)(1+g)(1+h+k)(A+U B)
                 \quad\text{is homogeneous of grade zero}.         \tag{2}
\]
Indeed after fixing the representatives of \(M_1,N_1,O\) in that order, one of the three summands sends the grade-zero component of \(O\) to the output grade. Use that summand as the common factor.

Write \(R_0,R_1,R_2\) for the components of \(R=(1+f)(1+g)(1+h+k)\) in grades \(0,u,2u\). Equation (2) requires
\(R_1A=-R_0UB,\ R_2A=-R_1UB\).
Thus
\[
                          R_1^2=R_0R_2.                            \tag{3}
\]
By the finite algebra lemma below either \(f+g=0\) or \(hk=1\). The first case allows direct computation \(O=(1-f^2)M_1\), omitting \(N_1\). The remaining three mixed gates satisfy §3. In the other case multiply the homogeneous exit by
\[
                   (1-hk)+(k^2-h)+(h^2-k).
\]
The product of this multiplier with \(1+h+k\) is the homogeneous nonzero polynomial \(1+h^3+k^3-3hk\): when \(hk=1\) it equals \((h^3-1)^2/h^3\) and \(h\) has nonzero grade. The multiplier has at most two grades since its first term vanishes. This would give a multiple of \(O\) by a nonzero homogeneous factor with at most two grades, contradicting the three nonzero components of \(O\). This proves the transfer subject to (3)'s algebra lemma.

## 5. The finite algebra lemma

**Lemma.** Let \(f,g,h,k\) be signed monomials \(\pm 2^a Z^b\) with integral \(a\) and rational \(b\). Suppose \(f,g,h\) have the same grade of order three, and \(k\) its opposite. If
\[
 (f+g+h+fgk)^2=(1+fk+gk+fgh)(fg+fh+gh+k),
\]
then \(f+g=0\) or \(hk=1\).

**Certificate proof.** Treat the four letters first as indeterminates. The difference \(P\) has 18 distinct monomials with coefficients \(\pm1\). After substituting the assumed monomials, the slope of a term with exponent vector \(m\) is proportional to \(m\cdot v\), where \(v=(a,b,c,d)\) is a primitive vector of integers obtained from the four \(Z\)-exponents by multiplying by three, dividing by the common gcd, and orienting to \(d>0\). Thus \(a\equiv b\equiv c\equiv-d\not\equiv0\pmod3\). Every monomial must have another member of its slope group, since all substituted coefficients are nonzero.

There are 59 primitive directions up to sign among the pairwise differences of the 18 exponent vectors. Take the space spanned by the actual equal-slope differences. Its rank is at most three because it annihilates \(v\). No one direction supplies a companion for every term. Of the planes spanned by pairs of directions, six **pairs** suffice to supply companions. The plane from every such pair contains a coordinate axis, which would force a coordinate of \(v\) to vanish. These tests require only \(3\times3\) determinants. Thus rank three is necessary. Enumerate all \(\binom{59}{3}\) triples, form their signed cofactor vectors, normalize, and impose the stated congruences and the companion condition. This leaves 30 primitive \(v\)'s. All coverage tests are recomputed in [algebra.py](algebra.py).

For each of the 30 directions let \(P_j\) denote the terms of \(P\) with \(m\cdot v=j\), including their signs. Under substitution each \(P_j=0\) separately. For each \(v\), [algebra.json](algebra.json) gives a nonzero integer \(b_0\) and a list of triples \((t,j,m)\) with integer \(t,j\), \(m\in\mathbb Z^4\). Direct integer addition of Laurent coefficients verifies
\[
 b_0 Q+\sum_{(t,j,m)} t (f,g,h,k)^m P_j=0,
\qquad
 Q=\begin{cases}
 (hk)^{-2}(1-hk)^2(1-3hk)^2& c+d=0,\\
 1+g/f&c+d\ne0,\ a=b,\\
 1&\text{otherwise}.
 \end{cases}
\]
The 30 identities use 299 monomial multipliers in all, at most 42 per identity. A nonzero signed power of two cannot be \(1/3\). In the first branch \(hk\) has slope zero, so the displayed identity forces \(hk=1\); in the second branch \(f+g=0\); the third branch is impossible. This proves the lemma and completes §4.

To reconstruct the certificates, [build_algebra.py](build_algebra.py) uses a separate enumeration by branching on an unpaired term and adjoining one possible equal-slope equation at a time. It then performs sparse integer row reduction among monomial multiples of the slope groups. The checker does not trust the branching heuristic, the elimination algorithm or any symbolic algebra package. Run `python -B algebra.py` with Python 3.10 or later. Both the coverage enumeration and the short certificates are outside the Lean kernel.
