> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# Sharp thresholds for a parity change in quadratic shift–add cost

## Abstract

We study a fixed set of integer-valued polynomial targets at $Z=2^r$, with free signed binary shifts and one unit of cost for a two-input addition. With at most four auxiliary gates, feasibility is eventually constant on each parity of $r$, in arbitrary degree. A change between the two parities requires at least three targets and degree at least two. In degree two, at least five targets are necessary. This last bound rises to six if every quadratic target is primitive after powers of two have been cleared. Both quadratic bounds are sharp. The witnesses have minimum costs $9,10$ and $10,11$, respectively, at even and odd parameters. The lower bounds on the number of targets are elementary and use a reversal of the previously computed part of the circuit. The proofs of optimality of the two examples include finite calculations with no imposed bound on the original binary shifts.

## 1. Model and result

Start with the number $1$. One gate adds two earlier numbers, after multiplying each by a freely chosen signed power of two, and retains the positive odd part of a nonzero result. The parents may coincide. The odd part of a nonzero dyadic is the unique positive odd integer obtained by removing a signed power of two. Changing representatives of any stored label therefore costs nothing. We count gates and permit unrestricted reuse.

Write $\mathbb D=\mathbb Z[1/2]$. Take $n$ fixed polynomials $T_i(Z)$ over $\mathbb D$, each with an odd integral constant term, and suppose the evaluations $T_i(2^r)$ are distinct positive odd integers different from $1$ for every sufficiently large integer $r$. Call a parameter with these properties regular. Let $C(r)$ be the least gate count for supplying the targets at a regular parameter. Every target needs a gate, so $C(r)-n$ counts the auxiliary gates in a minimum circuit. A polynomial is primitive over $\mathbb D$ if its coefficients have no common odd prime factor after powers of two have been cleared.

**Theorem.** For a fixed list as above, the following statements hold.

1. Feasibility at cost at most $n+k$ is eventually constant for $k\le3$. At $k=4$ it is eventually constant on each parity.
2. If feasibility at $k=4$ changes with parity on the tail, the two actual minimum costs are $n+4,n+5$ in some order. Such a change requires $n\ge3$ and a target of degree at least two. If $n\le5$, some such target must be reducible in $\mathbb D[Z^{\pm1}]$.
3. If the degrees are at most two, a change requires $n\ge5$. If also every quadratic target is primitive over $\mathbb D$, it requires $n\ge6$. No primitivity condition is needed on the lower-degree targets.

The bounds in assertion 3 are attained. The two companion proofs [Five targets](five.md) and [Six targets](six.md) form the computational appendices to this paper. Here are the constructions, to make the size comparisons explicit.

* For five targets put $u=2^{2400}$, $Z=2^r$, and take
  $$
  \begin{aligned}
      R_2&=1+u,\qquad R_4=R_2(1+u^2),\qquad C_0=u^4R_2-1,\\
      A&=1+u^6ZR_4,\qquad T=(u-1)(A^2-ZC_0^2).
  \end{aligned}
  $$
  The costs are $9$ at even and $10$ at odd $r>10485552$. The quadratic has odd content $u-1$.
* For six targets put $K=20000,\ B_0=10001$, $a=2^K,\ c=2^{KB_0},\ h=2^{KB_0^2}$. Take
  $$
   \begin{aligned}
       L&=1+a,\qquad M=1+c,\qquad D_0=1+a+c,\\
       E&=D_0+hZ,\qquad G=M+hL,\qquad N=E^2-Z G^2 .
   \end{aligned}
  $$
  The costs are $10$ at even and $11$ at odd $r$ for every sufficiently large parameter. The only quadratic has leading coefficient $h^2$, a power of two. It is even irreducible over $\mathbb D[Z^{\pm1}]$. Indeed $a,c,h$ are $4,16,9$ modulo $19$, so the quadratic reduces to $(2+9Z)^2-25Z$, with nonsquare discriminant $3$ and nonzero extreme coefficients.

We prove the theorem without assuming a classification of velocities in optimal circuits. The degree restriction in assertion 3 is used only in the product analysis.

## 2. A motion through one numerical circuit

Write $T_i=2^{-h_i}P_i$ with integral numerators of coefficient mass at most $M\ge1$, where mass means the sum of absolute values of the coefficients. Let
$$
    L=\lfloor\log_2(33M)\rfloor,\qquad
    N_0=2n+4,\qquad
    R_0=(N_0+1)N_0^{N_0/2}L .
$$
These liberal bounds are sufficient for the eventual statements.

Suppose a regular source $r>R_0$ has a circuit of cost at most $n+4$. Choose a minimum one. Each gate is used or is itself a target, and no two stored values agree up to a signed power of two. Call the root and the target gates anchors. Use the given numerators as their representatives. In each of the at most four auxiliary gates, normalize its first multiplier to one, adjusting later uses. Keep two free multipliers at every target gate to recover its exact numerator. There are at most $N_0$ multiplier exponents, denoted by $s$.

In the equation for each target, expand the two parent branches back to their first anchors. The whole equation, including the target moved to the other side, has at most $33M$ signed terms counting repetitions, since each branch has at most sixteen occurrences of anchors. Each term has binary exponent $p\cdot s+ir$, with $p$ binary and $i$ integral. Split the zero sum at every consecutive exponent gap greater than $L$. Every block vanishes separately, since the lower side of a gap is divisible by the least power above and has smaller absolute value, after clearing denominators.

For every pair of terms in the same equation at distance at most $L$ impose
$$
                 (p-p')\cdot v=i'-i .
$$
This linear system has a rational solution. Indeed every square minor on the left has absolute value at most $N_0^{N_0/2}$ by Hadamard's inequality. Choose a row basis and pivot columns. Express any further row through the basis and clear the pivot determinant. The resulting dependence has at most $N_0+1$ integer coefficients, each bounded by the same minor bound. Its combination of the right sides, multiplied by $r$, has absolute value at most $R_0$ by the distance condition. The combination is an integer and therefore zero. This proves consistency, also for the empty row basis.

Now replace the anchor argument by $2^r t$ and each multiplier of exponent $s_j$ by its signed binary value times $t^{v_j}$. Each vanishing block has a common exponent of $t$. Thus all circuit equations are Laurent identities with rational exponents, specializing to the given computation at $t=1$. At an integer destination $R$ use $t=2^{R-r}$. Integer exponents of $t$ give legal free shifts. Identities with integer exponents therefore give cost upper bounds at every regular destination. Any zero evaluations or duplicate labels can be bypassed.

## 3. Reducing the possible failure to one product

### Grades and labels

Group monomials according to their exponent of $t$ modulo one, called their grade. An anchor has only grade zero. The span in a specified Laurent variable is the largest exponent minus the smallest. Spans add under multiplication of nonzero expressions, by the two extreme terms. A homogeneous piece of grade $g$ is stored after removing $t^g$ using a fixed representative of $g$. Thus summing two contributions of the same grade costs at most one gate with integer exponents on the stored representatives. Two nonzero homogeneous pieces have the same formal label if their ratio is a signed power of two times any rational power of $t$. The label determines the stored representative up to a legal integer-exponent multiplier.

Compute needed labels at their first appearance. If a label computed from an auxiliary component is also the label of a later target, that target requires no separate gate. Thus the number of additions is at most $n$ plus the number of distinct nonanchor labels introduced by the auxiliary components. If some positions can be skipped, request only the parent positions needed to supply the grade-zero components of all targets, recursively. Components with a common formal label may be supplied from any earlier computed representative.

The last auxiliary introduces at most one new nonanchor label. It must have a direct target use. In a use with a different parent, each position away from grade zero must cancel against a component of that parent. For a use with two copies of a common parent, the two translated supports agree away from zero. They have the same size, so they coincide and include zero. Their relative translation permutes the positions. Any cycle missing zero would force the ratio of the two numerical multiplier magnitudes at $t=1$ to be one, by multiplying the formal cancellation identities around the cycle. This would give zero or the parent's own odd label at the source, impossible by minimality. Thus there is only one cycle and cancellation along its edges away from zero makes all positions formally equivalent. This observation applies to every repeated-parent target.

The first auxiliary is either homogeneous or has two positions copied from earlier anchors. A homogeneous first auxiliary may be treated as an extra scalar anchor. Its grade is zero by its normalized first input, and the projection argument works for arbitrary Laurent anchors of grade zero. For one auxiliary the preceding last-position bound suffices. For two auxiliaries the first introduces at most one new label and the last at most one. For three, a split first auxiliary introduces none, the second at most two from overlaps of input positions, and the last at most one. The homogeneous case follows by treating the first as an additional anchor. Thus every computation through three auxiliaries at the stated source specializes at the same or smaller cost to every regular destination. This proves eventual constancy at these budgets.

### Four auxiliaries

Let the slots be $F,G,H,J$ in chronological order. A homogeneous $F$ is handled as before. Otherwise it has two anchor positions. Denote by $g,h,j$ the numbers of distinct new nonanchor labels in $G,H,J$, each measured relative to all components in earlier slots. A new label requires an overlap of the translated input supports. Consequently
$$
       g\le2,\qquad |\operatorname{supp}G|\le4-g,\qquad
       h\le4-g,\qquad j\le1 ,
$$
where support counts grades. In fact the two inputs of $G$ have size at most two, and every overlap saves at least one position from their combined sizes. The inputs of $H$ then have size at most $4-g$. The upper bound at every destination is $n+5$.

Only $g+h+j=5$ can exceed $n+4$. Put $m=4-g$. In this case $H$ has exactly $m$ positions with pairwise different fresh labels. Its two inputs have coincident supports of size $m$. The last auxiliary $J$ introduces a new label $W$.

Any direct target use of $H$ must pair it with $J$, since its positions cannot be matched by earlier labels or by a repeated use. In such a pairing both parents contribute at zero. Otherwise the target would have one of the new nonanchor labels, whereas every target is counted among the anchors. The two translated supports coincide. The position of $J$ at zero must have label $W$, and all its other labels occur at distinct positions of $H$. Thus every such pairing requests the same one position of $H$ at zero.

In any direct use of $J$, its only requested label is $W$. Indeed the preceding cancellation argument applies against every different parent, and a repeated use makes all the positions equivalent. Choose just one representative of $W$ in the latter case. Its computation needs at most two positions of $H$. Together with the direct use just described, this requests at most three positions of $H$. If even one of its fresh labels is unnecessary, the new-label count drops to four. This excludes $m=4$.

### Three required positions

For $m=3$ both a direct pairing of $J,H$ and a birth of $W$ from two different positions of $H$ are necessary. The latter operation combines two translated copies of $H$. Different positions of $H$ have different formal labels and cannot cancel at any overlap. Since $J$ must also have three positions, the translates coincide, and their nonidentity relative translation permutes the three positions. They form a coset of the subgroup of order three.

Here $g=1$ and $G$ has three positions. It must combine two copies of $F$ with a single overlap. Similarly $H$ uses two fully overlapping copies of $G$. The first multiplier of each slot is one, so these supports contain grade zero from the first position of $F$ and all belong to the order-three subgroup. In particular, with $X=t^{1/3}$ we may write
$$
          G=(1+bX^v)F,\qquad H=(1+cX^u)G,\qquad 3\nmid v,
$$
where $b,c$ are signed powers of two.

There is just one essential direct output involving $J$. The two off-zero labels in the pairing with $H$ force that partner, the position alignment and the ratio of the multipliers by cancellation. Any further such target would have the same numerical odd label at the source. Repeated use of $J$ is impossible since its three positions have different labels. Write this target as $T=QH$. The three terms of $Q$, two from the birth of $J$ and one from the direct pairing, have distinct grades since all three positions are required.

Put $z=cX^u,\ V=QG$. All components of $G$ together cost at most one gate. Thus $V_0$, the grade-zero part of $V$, takes at most two more. If $z$ has grade zero, $T=(1+z)V_0$ costs one final gate. Otherwise let $s$ be its grade. The two vanishing off-zero pieces of $T=(1+z)V$ give
$$
              V_s=-zV_0,\qquad V_{2s}=z^2 V_0 .
$$
Consequently $T=(1+z^3)V_0$, again costing one gate since $z^3$ has grade zero. All other affected targets may use the components of $F,G$ at their usual cost. This excludes three required positions in every degree.

### Two required positions

Now $m=2$, so $G$ has two different new positions and is obtained from two fully overlapping copies of $F$. If $W$ uses two different positions of $H$, two translates of that support occur. A single overlap would leave two fresh extremes with the two different labels of $H$. No earlier parent has enough positions to cancel those two and still contribute at zero. A repeated $J$ is impossible because its labels would not all agree. The translates therefore coincide and exchange the two positions.

Otherwise both positions are needed only if the position at the birth of $W$ differs from that requested by the direct pairing of $H,J$. The two positions of $H$ both survive at the birth of $J$. Against an earlier parent neither can cancel because both are fresh. If two identical translates of $H$ are used, cancellation of one position cancels both. The direct pairing forces equality of the translated supports and, since the two requested positions differ, the two alignments exchange them. In both cases the difference of the positions has order two.

All four supports now lie in the order-two subgroup. The fully overlapping parents of $H$ are among $F,G$. Their common difference comes from $F$, and normalized first multipliers put the positions in the subgroup itself. The same holds for $J$. Its other parent at birth cannot be an anchor. An anchor would change just the position where $W$ is born, leaving the other label of $H$ unchanged. The direct pairing would then have to cancel precisely this unchanged label and would request the position already used at birth. A repeated $J$ could not have $W$ and an older label. Thus every helper is a multiple of $F$. All relevant port velocities belong to the order-two subgroup modulo one, because each translated parent support must either meet grade zero or overlap a support already in that subgroup. This gives a legal specialization on the entire source parity.

Only $F$ can be used directly without $J$. All such uses are supplied from its earlier anchor components with at most the target's own gate. If $J$ is repeated at a target, its positions both have label $W$, and off-zero cancellation fixes the ratio up to exchanging the two ports. This gives just one target. With a distinct partner its other position must match that partner. The four labels in $G,H$ are all distinct and fresh, admitting at most one such alignment. The only way for two distinct targets to arise is a pairing with $F$ in both alignments, requiring the two positions of $F$ to be equivalent.

For a single essential target we thus have
$$
                              T=FP ,                         \tag{1}
$$
where $P$ is obtainable from one in four additions at most, by dividing the equations for $G,H,J,T$ by $F$. In the case of two outputs write $F=A(1+x)$ with $A$ even and $x$ an odd unit monomial, where even and odd refer to the two grades. For the first output $P$ has at most nine signed monomials because the last gate adds just one copy of $F$. The odd equation forces $P=(1-x)R$ for even $R$. The two parts of $P$ use the same minimum number of signed monomials, so $R$ uses at most four. Form $D=A(1-x^2)$ and then $DR$ in at most four gates in total. To see the other output, normalize $J$ to have $W$ at its even position and write its odd component as $m_1 A$ with $m_1$ an odd unit. After equalizing the coefficient of $J$ by an even unit, the two cancellations subtract $m_1xA$ and $m_1 A/x$ from its even component. Their difference is an even unit times $D$, so one additional gate supplies both outputs. This case never exceeds the budget.

It follows that any genuine failure to propagate within $n+4$ gates reduces to (1). Computing that target with even shifts in at most five gates from the two earlier anchors and one would remove the failure. The replacement may be inserted before the earliest affected target, since both anchors are present before $F$. The preceding argument also proves eventual constancy on each parity. If the two parities differ at budget $n+4$, the smaller cost is exactly $n+4$ by specialization through three helpers, and the larger exactly $n+5$ by the coarse bound.

## 4. Reversing a circuit and compressing a product

For the rest of the proof use $Z=2^\epsilon X^2$, where $\epsilon$ is the source parity. This $X$ differs from $t^{1/2}$ by a power of two. Units are signed powers of two times Laurent monomials in $X$. Even exponents are legal at every integer destination. We write $F=A+B$, with $A$ even and $B$ odd, and store the odd component divided by any odd unit. Thus a pair of odd multipliers acting on a stored even representative gives a legal multiplier. We may move an overall unit between $F,P$, reordering the components if necessary, so both lowest exponents are zero. This uses $T(0)\ne0$. Both factors are mixed since $T$ is even and $F$ is mixed. When normalizing a factor later we may again transfer its overall unit to $F$. If the unit has odd exponent, this just exchanges the two available anchor representatives, up to legal shifts.

### Reversing the earlier circuit

**Lemma 1.** Let $m$ be the number of earlier gates needed for the two anchor representatives before the first auxiliary. If $P$ is an even unit times $F(-X)$, then $T$ can be added in at most $m+1$ gates with even multipliers.

*Proof.* Use the earlier circuit for $A,B/X$, absorbing their free shifts into two output multipliers. It uses only even units, since the first auxiliary has not appeared. Attach the seeds $A$ and $-X^2(B/X)$ to the two outputs and propagate contributions back to the root. At a gate
$$
                         V=uR+vS
$$
send its accumulated contribution $W$ to the two parents with multipliers $u,v$. The sum at the root equals
$$
                        A^2-X^2(B/X)^2=F(X)F(-X),
$$
as follows by substituting the gate equations in reverse order in the seeded linear form.

After discarding unused gates, the two seeds and the two parent slots per gate supply $2+2m$ contributions to $m+1$ nodes including the root. Each node has at least one incoming contribution. Summing $s$ contributions there costs at most $s-1$ gates. The total is at most $m+1$, including the cases of repeated parents or coincident outputs. A zero contribution may be dropped. Multiplication by the remaining even unit is free. $\square$

There are at most $n-1$ gates before the first auxiliary on this ancestry, since they are target gates and the essential target has not yet been made. Thus Lemma 1 is sufficient when $n\le5$.

If $T$ is irreducible over $\mathbb D[Z^{\pm1}]$, the hypothesis of Lemma 1 is automatic. Write $\bar F=F(-X)$, and similarly for $P$. In the even Laurent ring we have
$$
                   T^2=(F\bar F)(P\bar P).
$$
The two factors on the right are nonunits by positive span. This ring is a unique factorization domain and is isomorphic to $\mathbb D[Z^{\pm1}]$. Both factors are therefore associates of $T$, which gives $P=u\bar F$ for an even unit $u$.

Another case of Lemma 1 occurs when $T$ is a primitive quadratic and both $F,P$ have span two. Write
$$
            F=f_0+f_1X+f_2X^2,\qquad P=p_0+p_1X+p_2X^2 .
$$
All six coefficients are nonzero. The odd equations give
$$
             p_1 f_0+p_0 f_1=0,\qquad p_1 f_2+p_2 f_1=0 .
$$
Thus $P$ is a rational multiple of $\bar F$. Primitivity of $T$ forces each factor to be primitive over $\mathbb D$, so this rational multiple has zero valuation at every odd prime and is a unit in $\mathbb D$.

### The odd spans

**Lemma 2.** Suppose $T=FP$ as in (1) has span at most four. If $P$ has span one or three, $T$ can be computed from the two anchors in at most five additions with even multipliers. There is no restriction on numerical coefficient sizes or contents.

*Proof.* For a Laurent polynomial $Q$, let $w(Q)$ be the fewest signed binary monomials summing to $Q$, including multiplicities, with $w(0)=0$. This is the sum of the corresponding minima for its coefficients. The even part of $FQ$ needs at most $w(Q)-1$ additions if nonzero, since every term selects just one of $A,B$. Thus assume $w(P)\ge7$.

#### Binomial factors exposed by the circuit

First suppose $P=(1+u)Q$ up to a unit, where $u$ is a unit and $Q$ obtainable in at most three additions. If $w(Q)\le5$, an even $u$ can be applied after computing the even part of $FQ$. For odd $u$, write $FQ=K+J$ in its even and odd pieces. The odd equation is $J=-uK$, so
$$
                         T=(1-u^2)K .
$$
This again costs at most five gates.

Otherwise $Q=(1+v)W$ up to a unit, with $W$ obtainable in at most two additions. Indeed six leaves of a three-gate computation from one require either a repeated final parent or a first gate common to all paths. With distinct final parents one needs the four leaves of the repeated first gate at the second stage and two more leaves at the other parent. The common binomial can then be factored out by replacing the first result by one.

If either $u,v$ has even grade difference, apply that factor last and treat the other as above using $w(W)\le4$. Otherwise both are odd. When $W$ has at most three leaves, first form both pieces of $F(1+v)$ in at most two gates. Compute the even piece of $F(1+v)W$ in at most two further gates. The final factor $1-u^2$ gives $T$ in one more gate.

If $W$ has four leaves it is a product of two binomials up to a unit. An even binomial can again be applied last. Removing it and $1+u$ leaves a multiplier of weight at most four, as required. Thus in arbitrary degree the only untreated exposed product is a product of four binomials of odd exponent differences. This has even span at least four, impossible under the hypothesis of this lemma.

#### Four-gate forms

It remains to consider four-gate expressions of at least seven leaves without the preceding exposed binomial. Up to units they have the forms
$$
 \begin{array}{ll}
  (i)&(1+a)(1+b+c)+d,\\
  (ii)&(1+a+b)(1+c+d),\\
  (iii)&(1+a+b)(1+c+d)\ \text{with one product term omitted},\\
  (iv)&(1+a)(1+b)(1+c)+d .
 \end{array}
$$
All letters here are units. One can check the list by counting leaves. Use a shortest circuit. A repeated last parent or a common first gate gives the binomial case. A second gate with only two leaves cannot reach seven. If the second gate has four, it repeats the first, and a direct occurrence of one must appear at the third or final gate. The possibilities above six leaves give (i) or (iv). With three leaves at the second gate, the third has at most six. Six followed by the second gives (ii), six followed by the first or five followed by the second gives (iii), and the seven-leaf cases give (i). If fewer than four gates were needed, the three-gate leaf count above would already give a binomial.

For (i) both homogeneous pieces of $F(1+a)$ cost at most two gates together. Project the product by $1+b+c$ to the even component in at most two more gates, and correct the single term $dF$ in one.

For (ii),(iii), a homogeneous trinomial can be applied last, after projecting the other trinomial. Two gates suffice for each operation, and one corrects any missing term. Otherwise normalize the product as $(K+b)(L+d)$ where $K,L$ are each sums of two even units and $b,d$ odd units.

In (ii) write $F(K+b)=U+V$ in even and odd pieces. The odd equation $dU+LV=0$ gives
$$
               T=(d^2-L^2)(V/d),\qquad
               V/d=(b/d)A+K(B/d).
$$
Two gates give $V/d$, two apply $L$ twice, and one takes the difference.

For (iii), omitting $bd$ gives $T=L(AK+bB)+K(dB)$, using five gates. If a term of $Kd$ is omitted, denote the remaining term by $kd$. Then $T=L(AK+bB)+d(Ab+Bk)$, again costing five. An omission in $Lb$ exchanges the roles of the two factors. It remains to omit a term of $KL$. Normalize $K=1+a,\ L=1+c$, with the omitted term $ac$. The eight terms are
$$
                   1,\ a,\ c,\ bd,\ b,\ d,\ bc,\ ad.       \tag{2}
$$
No entire exponent can disappear since that would leave at most six terms. In particular span one is impossible. It would force $a,c,bd$ to have exponent zero and $b,d$ to have the same odd exponent, contradicting $\deg(bd)=0$.

For (iv), if one binomial has even grade difference, project the other two in three gates, apply that binomial and correct $dF$ in two more. Otherwise orient all three odd binomials to have positive exponent differences. The product has span at least three. To reach span at most three with a larger initial span, an extreme would have to cancel against $d$. This uses two of the nine leaves, so no further exponent could disappear. A span greater than three starts with positive odd differences of which the largest two sum to at least four. That much span would survive. Therefore the three widths are all one. If an endpoint cancels the span becomes two, so in the present case none cancels and $d$ lies between the two extreme levels, inclusive. The resulting span is three.

#### The two remaining forms at span three

Now $F$ has span one. Normalize its minimum and that of $P$ to zero. Write
$$
                       P=p_0+p_1X+p_2X^2+p_3X^3 .
$$
The odd equations of $FP$ give
$$
                       p_0p_3=p_1p_2                       \tag{3}
$$
with all four entries nonzero. We claim that an endpoint coefficient of $P$ is a dyadic unit, and $w(p_1)+w(p_2)\le5$. Given this claim, reverse both polynomials by $X\mapsto X^{-1}$ and normalize again if necessary, so $p_0$ is the unit. Reversal preserves availability since every even monomial multiplier remains legal after undoing it. Put $\beta=p_1/p_0,\ \gamma=p_2/p_0$. Then
$$
                 P=p_0(1+\beta X)(1+\gamma X^2).
$$
The factor $F(1+\beta X)$ is even. Compute it as $A+\beta X B$ in at most $w(\beta)$ additions. Apply $1+\gamma X^2$ in at most $w(\gamma)$ more.

Here is the claim for (2). Denote the exponents of $a,c,b,d$ in the normalization of (2) by $i,j,k,l$, respectively. After simultaneous inversion we may take the lowest of the eight exponents to be even, hence $0$ or $-2$ since the range contains zero. The list
$$
                    0,i,j,k+l,k,l,k+j,l+i
$$
must fill the four consecutive levels. With $i,j$ even and $k,l$ odd, up to exchanging the two factors these are all the possibilities. The right column gives the numbers of terms on the four levels in increasing order.
$$
 \begin{array}{c|c}
     (i,j,k,l)&\text{counts}\\\hline
     (0,2,1,1)&(2,3,2,1)\\
     (2,2,1,1)&(1,2,3,2)\\
     (-2,0,-1,1)&(1,3,3,1)
 \end{array}
$$
The first two rows suffice immediately. In the last row both endpoints are units, so both middle coefficients are units by (3) over $\mathbb D$.

For (iv) the polynomial is $(1+xX)(1+yX)(1+zX)$ plus one unit monomial. If the latter is interior, the same argument with two unit endpoints applies. Otherwise reverse if necessary so the correction is $sX^3$. Equation (3) gives
$$
            s=(x+y+z)(xy+xz+yz)-xyz
             =(x+y)(x+z)(y+z).
$$
Since $s$ is a nonzero dyadic unit, all three sums are units. Each middle coefficient is therefore a sum of at most two units. This proves the claim and finishes Lemma 2. $\square$

## 5. Three gates before a mixed auxiliary

We now remove the primitivity hypothesis for lists of at most four targets. Only the case of equal spans two remains. Write $Y=X^2$ and normalize
$$
 \begin{aligned}
         F&=f_0+f_1X+f_2X^2=A+B,\\
         P&=p_0+p_1X+p_2X^2=\lambda F(-X),
 \end{aligned}                                              \tag{4}
$$
where $A=f_0+f_2Y,\ B=f_1X$ and $\lambda$ is a nonzero rational number, by the two odd equations. We cannot assume $\lambda$ is a dyadic unit. The earlier circuit supplies $A,f_1$ from one in at most three gates with even multipliers. By Lemma 1, if $\lambda$ is dyadic and a sum of at most two signed powers of two, reversing those gates and multiplying by $\lambda$ already suffices.

For nonzero dyadic numbers write $o(x)$ for the positive odd part and $x\sim y$ when $o(x)=o(y)$. A **binary binomial** in this section is a nonzero sum of two signed powers of two. Its odd part is either one or $2^j\pm1$ for some $j\ge1$.

**Lemma 3.** If $o(f_0),o(f_1),o(f_2)$ are pairwise distinct and greater than one, then there are odd binary binomials $b,k>1$ such that
$$
                  o(f_1)=b,\qquad
                 \{o(f_0),o(f_2)\}=\{k,k b\}.              \tag{5}
$$

*Proof.* Computing $A$ takes all three gates. Its two nonunit coefficients require at least four signed monomials. In two gates four leaves require repeating a binomial, so $A$ would be the product of two binomials up to a unit. Its span in $Y$ is one, forcing one binomial to be scalar and the other to have span one. Its two coefficient labels would then coincide.

One of the two earlier gates supplies $f_1$ up to a unit. If both earlier gates are monomials in $Y$, the last gate cannot supply two different labels both distinct from one and $o(f_1)$. Thus the other earlier gate $D$ is mixed in $Y$, meaning it has at least two exponents. If it came first, it could not contribute to $f_1$. Repeating it has positive span, and adding one monomial could only isolate a unit coefficient. We may therefore put $f_1$ first. Its label $b$ is a binary binomial. The two terms of $D$ each carry one of the labels $1,b$.

Adding a monomial to $D$ leaves at least one of those labels unchanged. Hence $A$ must repeat $D$. The span one of $A$ forces the two copies to have equal shifts in $Y$. The resulting scalar factor is a binary binomial with odd part $k$, and the two labels of $D$ must be different. This gives (5). $\square$

### Two elementary divisibility observations

For an odd integer $m>1$, let $s(m)$ be the least positive $j$ with $2^j\equiv\pm1\pmod m$. The signed powers of two congruent to one modulo $m$ form the cyclic group generated by $U=\pm2^{s(m)}$, with its unique sign chosen to give residue one. This follows by division with remainder on the exponent, since $-1$ is distinct from $1$ modulo $m$.

**Lemma 4.** Let $\gamma,k>1$ be odd binary binomials such that $k\mid\gamma$, and put $\beta=\gamma/k$. If $\beta$ is neither one nor a binary binomial, every sum of two signed powers of two divisible by $\beta$ in $\mathbb D$ is divisible by $\gamma$.

*Proof.* Write $\gamma=2^n\pm1$ and $m=s(k)$. Then $k=2^m\pm1$. Indeed for $k=2^j\pm1$ with $j\ge3$, a smaller exponent would force $2^j-1\le2^{j-1}+1$. For $k=3$ take $m=1$, and $k=5$ has $m=2$. We have $m\mid n$. The case $n=m$ is impossible for a proper odd divisor, and $n=2m$ forces $\gamma=2^{2m}-1$, making the quotient a binary binomial.

Thus $n\ge3m$. For $m=1,n=3,4$ the only quotients greater than one are $3,5$. In the other cases $2^{n/2}-1>2^m+1$, so
$$
                    \beta\ge\frac{2^n-1}{2^m+1}
                               >2^{n/2}+1.
$$
It follows that $s(\beta)>n/2$, and since $s(\beta)\mid n$, it equals $n$. The sign at exponent $n$ giving residue one is the same modulo $\gamma$ and $\beta$. Thus every signed power of two that is one modulo $\beta$ is one modulo $\gamma$. Dividing a binomial congruence by one of its units proves the assertion, including the zero sum. $\square$

**Lemma 5.** Suppose $a,c,v$ are signed powers of two, $p=1+a+c+v\ne0$, and $\beta=o(p)$ divides both $1+a$ and $1+c$ in $\mathbb D$. Then $\beta$ is one or a binary binomial.

*Proof.* Suppose $\beta>1$. Then $-a,-c,v$ all have residue one modulo $\beta$. Put $g=s(\beta)$ and choose $U=\pm2^g$ as above. For $g\le2$ one has $\beta\le5$, sufficient. Otherwise write
$$
                        p=1-U^i-U^j+U^l .
$$
Collect equal powers and translate by a power of $U$ to make the least exponent zero. The coefficients have absolute value at most two and total mass at most four. For exponent span $h\ge2$, the magnitude is at least $(|U|-3)|U|^{h-1}$, and the power of two in this nonzero integer is at most two by the constant coefficient. This gives
$$
                   \beta\ \ge \tfrac12(|U|-3)|U|^{h-1}
                              > |U|+1,
$$
contradicting $\beta\mid U-1$. At span at most one, at most two signed powers of two remain. $\square$

### Completing the equal-span case

We prove that (4) always costs at most five gates from the available anchors when there are at most three earlier gates. The expression to compute is the even part
$$
                    (p_0+p_2Y)A+p_1 X B .                  \tag{6}
$$
The odd term $B$ is stored as $B/X=f_1$, so $XB$ is a free legal shift.

Again assume $w(P)\ge7$. The exposed-binomial reductions in Lemma 2 apply since the span of $P$ is two.

The four-gate classification and the direct formulas in Lemma 2 leave only (2) and case (iv) with all three binomials odd. In (2) the eight degrees all lie in an interval of length two. Recall that removing a whole exponent would leave at most six signed terms. The even degrees $i,j$ of $a,c$ must both be zero. For an interval starting at zero the odd degrees $k,l$ are one and $k+j,l+i$ must also be one. An interval ending at zero is its reverse. For the interval from $-1$ to $1$, zero is the only even degree. In the last case $k,l$ have opposite signs. In (iv) the argument of Lemma 2 gives three factors of width one with exactly one extreme term cancelled.

Consequently the following table is exhaustive. Entries denote coefficients up to their own factors $\pm2^i$, and the endpoints may be exchanged. In the first two rows $a,c,x,y$ are signed powers of two and $L=1+a,\ M=1+c$. The third row only records weight bounds.
$$
\begin{array}{c|ccc}
 &p_0&p_1&p_2\\\hline
 \mathrm{I}&1&xM+yL&1+a+c\\
 \mathrm{II}&L&1+a+c+xy&M\\
 \mathrm{III}&1&w(p_1)\le3&w(p_2)\le3
\end{array}
$$

We first remove coincidences among the three coefficient labels in (4). The label equalities for $P$ and for $F$ are identical, since all three coefficients differ by multiplication by the same rational up to sign.

* If $p_1$ has the label of an endpoint in row II, it is a binary binomial up to units. The even multiplier in (6) uses at most four signed terms, so three gates give its product with $A$, one gives $p_1XB$, and one adds. In rows I and III, if it has the label of the unit endpoint, six signed terms suffice directly. If it has the other label, combine its shifted anchor with the corresponding shifted $A$ in one gate, apply the common coefficient in at most two, and correct the unit endpoint in one.
* If both endpoints have the same label in rows I or III, they are units and again six terms suffice. In row II write the even multiplier as $L(u+vY)$ for units $u,v$. The middle coefficient is a unit times $L+c+xy$. Thus (6) is of the form
  $$
                     L\big((u+vY)A+wXB\big)+w(c+xy)XB .
  $$
  Two gates form the parenthesis, one applies $L$, and two give and add the remaining term.

Next suppose a coefficient of $F$ has odd part one. Then $\lambda\in\mathbb D$ and $o(\lambda)$ divides all three coefficients of $P$. In rows I and III this makes $\lambda$ a unit. In row II, a unit endpoint in $F$ gives $\lambda$ the label of a binary binomial. If the middle coefficient of $F$ is a unit, Lemma 5 applied to $p_1$ gives the same conclusion. In all these cases Lemma 1 with at most one extra multiplication gate is sufficient.

We are left with the hypotheses of Lemma 3. Let $\gamma$ be the larger of the two endpoint labels of $P$, and $\beta=o(p_1)$. Equation (5) gives
$$
        \gamma=b\cdot\min\{o(p_0),o(p_2)\},\qquad
        \gamma=k\beta .                                     \tag{7}
$$
In row III, $\gamma=b$ is a binary binomial because one endpoint is a unit. The even multiplier therefore uses at most three signed terms, and so does the odd coefficient. This settles row III.

In both other rows $\gamma$ is also a binary binomial. In row I this follows from (7) and the unit endpoint, and in row II it holds directly. It suffices to prove that $\beta$ is one or a binary binomial, since (6) then uses at most six signed terms. Suppose otherwise. By Lemma 4 every sum of two signed powers of two divisible by $\beta$ is divisible by $\gamma$.

In row II suppose by symmetry that $\gamma=o(M)$. Then $M+a+xy$ has odd part $\beta$. Since $\beta\mid\gamma$, the binomial $a+xy$ is divisible by $\beta$, hence by $\gamma$. Thus $\gamma\mid\beta$, contradicting $k>1$.

In row I the relevant identity is
$$
             xM+yL=(x+y)(1+a+c)-xa-yc .
$$
Now $1+a+c$ has odd part $\gamma$, and the left side has odd part $\beta$. Hence $xa+yc$ is divisible by $\beta$, and therefore by $\gamma$. This gives the same contradiction. The equal-span case is proved.

## 6. Two targets in arbitrary degree

The product reduction and the four-gate analysis also give an unconditional obstruction with at most two targets. The arguments here require no bound on exponents or coefficient sizes.

**Lemma 6.** In (1), if at most one earlier gate supplies the two anchor representatives, then five additions with even multipliers suffice.

*Proof.* If the two representatives are equivalent we may write $F=A(1+x)$ with $x$ an odd unit. Otherwise one is the root and the other is a binomial $H$ of even units. We may write $F=H+x$ after transferring a unit to $P$. The odd equation then gives
$$
 \begin{array}{lll}
        F=A(1+x)&\Longrightarrow&P=(1-x)R,\\
        F=H+x&\Longrightarrow&P=(H-x)R,
 \end{array}                                                \tag{8}
$$
where $R$ is even. In both cases $R$ is the odd part in the parity grading of $P$ divided by $-x$. If $w(R)\le4$, form $A(1-x^2)$ or $H^2-x^2$ and apply $R$ in at most three further gates. The second starting value takes two gates, since $H$ is available and is itself a binomial.

We may suppose $w(P)\ge7$. By the reductions of Lemma 2, without using its span restrictions, it suffices to consider the following three forms up to a unit.

* The eight terms (2).
* A product of three binomials of odd widths, plus a unit.
* A product of four binomials of odd widths.

For (2) each parity has at most four terms, as required. In the second form a correction could leave five terms in the odd group. We need consider only $w(R)=5$, so no raw exponent of the odd group disappears. The first case in (8) is then impossible by $w(P)\le9$.

Write the three binomials as $1+u,1+v,1+w$ with odd unit letters. Before the correction the two groups of four have exponent multisets reflected into each other, by complementing each subset of the three letters. This property is unchanged by the overall unit. The corrected odd group has span at least that of its original four terms. The even group has span at most that of its original four terms. By the second case in (8) these spans are respectively $\operatorname{span}R$ and $\operatorname{span}H+\operatorname{span}R$. Hence $H$ is scalar up to a monomial. It is a nonunit by the inequivalence of the anchors.

In this scalar case the supports of the two actual groups have equal cardinality. Thus the even group has lost no exponent, since its original four terms have as many distinct exponents as the four before the correction on the other side. Each of its coefficients is divisible by a nonunit odd integer and therefore needs at least two raw terms. This is impossible. Indeed the four exponents, up to translation or reflection, are
$$
                         0,\ i+j,\ i+k,\ j+k,
$$
where $i,j,k$ are odd. A partition into two equal pairs would give, for example, $i+j=0,\ i+k=j+k$, forcing $i=j=0$. Four equal exponents are impossible for the same reason.

### Four odd binomials

Their total span is even. Thus the span of $F$ is even as well. In (8) this leaves only $H+x$ with the odd term strictly between the two even exponents. After removing the lowest unit and putting $Y=X^g$ for a positive odd $g$, write
$$
           F=1+\alpha Y^i+\beta Y^j,
           \qquad 0<i<j,\quad \gcd(i,j)=1,
$$
where $i$ is odd, $j$ even and both coefficients are signed powers of two. Since $F(X)-F(-X)$ is a unit, the invariance of $FP$ gives $F\mid P(-X)$. Each nonzero root $\xi$ in $Y$ therefore satisfies
$$
                         \xi^h=\pm 2^l
$$
for some positive odd $h$ and integer $l$, by taking any $g$-th root and using one of the binomial factors.

We show $j=2$. There are at most two distinct roots on any circle centered at zero. Indeed $\alpha \xi^i$ lies on two circles centered at $0,-1$, respectively, and it determines $\beta \xi^j$. Coprimality then determines $\xi$. All rational conjugates of $\xi$ have its radius $\rho=2^{l/h}$, hence its degree is at most two. The magnitude of its norm is a rational power $\rho^d\in\mathbb Q$, with $d\le2$ the degree. Since $h$ is odd, $\rho$ is a power of two.

A nonreal root divided by its radius is a third or sixth root of unity. Indeed it is a root of unity of order dividing $2h$, of degree two, whose trace is an integer strictly between $-2$ and $2$. Trace zero would give order four. For such a nonreal root the three terms in $F$ have equal magnitudes. Their directions are sixth roots of unity, they cannot be collinear by coprimality, and three such vectors sum to zero only with equal lengths. For a real root two of the three magnitudes coincide and the remaining one is twice as large, since all are powers of two.

Thus any possible radius is a point at which the minimum of
$$
              0,\quad \log_2|\alpha|+i\,t,\quad
              \log_2|\beta|+j\,t,\qquad t=\log_2\rho
$$
is attained twice or more. The lower envelope has at most two breakpoints. If all three lines coincide at one point, there is only that radius. Otherwise all roots are real, and a circle can contain only one of them since $F(X)$ in the $Y$ coordinate has one odd and two even exponents. This gives at most two distinct roots in either case. A repeated root would satisfy $\beta\xi^j=i/(j-i)$, $\alpha\xi^i=-j/(j-i)$. The two magnitudes differ by one and are powers of two, hence are one and two. This forces $j=2i$, again giving $j=2$. Without repeated roots the same conclusion holds by degree.

If both roots are real, $F$ is therefore a product of two binomials of odd widths with unit coefficients. In the nonreal case the equal magnitudes give $\beta=\alpha^2$, so
$$
               F=1+y+y^2=\frac{1-y^3}{1-y},
               \qquad y=\alpha Y .
$$
In both cases we can pair conjugate binomials in the even product $T$. For precision, normalize all binomials as $1+cX^m$ with $m>0$ odd. In any even quotient of such products, the net multiplicity at $(m,c)$ equals that at $(m,-c)$. To prove this, proceed by decreasing width, removing matched pairs which are even. At largest remaining width $m$, take $z=|c|^{-1/m}\exp(\pi\mathrm i/m)$ and compare multiplicities at $z,-z$. No smaller positive width gives a real power of $z$ or $-z$. The two points distinguish exactly the two signs at this width and magnitude. A monomial prefactor does not affect the argument.

In the quotient case the lone denominator $1-y$ must consequently cancel a numerator factor. In either case at most three pairs remain, each a binomial $1-c^2 X^{2m}$. The remaining overall unit is even. This computes the target from one in at most three additions and finishes the proof. $\square$

## 7. Conclusion

Lemma 6 excludes a failure with fewer than three targets. When $n\le5$, Lemma 1 excludes an irreducible essential target. A linear target in (1) gives span two and hence span one for $P$. Lemma 2 rules it out. For a quadratic, either both spans are two or the span of $P$ is one or three. Lemma 2 excludes the odd spans independently of the number of targets. In the equal-span case primitivity and $n\le5$ suffice by Lemma 1. Without primitivity the argument above works for $n\le4$. This proves all assertions. $\square$

The two sharp examples show the separate effects of degree and odd content. The first parity change in degree occurs at two. Among lists of that degree the first change in target count occurs at five, or at six under the primitivity condition. With higher degrees allowed, the remaining possibilities for the least count are three, four or five.

## Verification guide

The main theorem's necessary conditions are proved above without a search over circuits. The optional [small arithmetic checks](minimum_check.py) verify the short degree tables, the four-gate list without common earlier gates, and the reduction modulo 19. They also compare the two divisibility observations with bounded samples. The proofs of those observations use no such bounds.

The appendices [Five targets](five.md) and [Six targets](six.md) specify the separate exact checks needed for the sharp examples. Both start from a single hypothetical short integer circuit with unbounded shifts. The output of the finite checks is recorded in [five target checks](five_results.txt), [finite-field check](five_field_results.txt), [six target checks](six_results.txt) and [main-text checks](minimum_results.txt).
