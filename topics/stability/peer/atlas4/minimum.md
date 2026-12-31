> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# Minimum degree and the number of targets

This section uses the continuation and specialization arguments of “Four helpers. Specialization and the possible loss of one gate”. The two matching examples are proved separately in “Five targets suffice for a parity change at four auxiliaries” and “Six targets with a cost period at four auxiliaries”. Throughout, targets are fixed polynomials over $\mathbb D=\mathbb Z[1/2]$ evaluated at $Z=2^r$, with odd integer constant terms and regularity as in the continuation theorem. A polynomial is **primitive over $\mathbb D$** if its coefficients have no common odd prime factor after powers of two have been cleared.

## Consequences

**Theorem.** Suppose feasibility at cost $n+4$ changes with $r$ arbitrarily far out on the tail of a list of $n$ targets.

1. At least one target has degree at least two.
2. If all degrees are at most two, then $n\ge5$. If moreover each quadratic target is primitive over $\mathbb D$, then $n\ge6$. No primitivity hypothesis is needed on constants or linear targets.
3. More generally, if $n\le5$, a target of degree at least two must be reducible in $\mathbb D[Z^{\pm1}]$.

The five-target quadratic example attains the first bound in assertion 2. Its quadratic has odd content $2^{2400}-1$, since the remaining factor has constant term one. The six-target example attains the second bound. Its only quadratic is $N$. Its leading coefficient is a power of two, so it is primitive over $\mathbb D$. It is even irreducible in that Laurent ring. Modulo $19$, the parameters $a,c,d/b$ are $4,16,9$ and the quadratic reduces to
$$
                        (2+9Z)^2-25Z .
$$
Its discriminant is $3$ modulo $19$, a nonsquare. Its extreme coefficients are both nonzero modulo $19$. This proves the claimed irreducibility over the rationals, and primitivity gives the assertion over $\mathbb D$.

The theorem leaves open whether fewer than five targets can suffice with reducible polynomials of larger degree.

## The reduction to one product

We recall what is used from the specialization proofs, so the scope of the deductions is explicit. The general exclusion of velocity denominators above two in “A denominator bound independent of degree and coefficient size” allows the nonintegral grading to be taken modulo two. For assertions 1 and 2 alone the degree-two exclusion of the three-position case in the specialization proof already suffices.

At a sufficiently large source where a shortcut would fail to propagate, the cost must be exactly $n+4$, by specialization through three helpers. The component-count argument and the two-position argument in the four-helper specialization proof reduce the potential failure to a single target
$$
                         T=FP .                             \tag{1}
$$
The mixed first auxiliary $F=A+B$ is the sum of a nonzero even component $A$ and a nonzero odd component $B$. Each is an earlier anchor up to a unit. The remaining factor $P$ can be computed from $1$ by at most four additions. Other affected targets can be made at one gate each once the two anchor components are available. The case of two essential outputs was handled without any coefficient bound in that proof. A construction of $T$ from the anchors in at most five gates with even multipliers thus removes the possible failure.

For precision we may write $Z=2^\epsilon X^2$, where $\epsilon$ is the source parity. The motion variable differs from $X$ only by a power of two. Units are signed powers of two times Laurent monomials in $X$. Units with even exponent are legal at every integer destination. An odd homogeneous expression is available after division by an odd unit, so the product of two odd multipliers acting on a stored even representative is legal. A monomial factor can be moved between $F$ and $P$, relabelling the two components if necessary. In particular we may normalize both lowest exponents to zero because $T$ has nonzero constant term. We use span for the difference between extreme exponents in $X$. Spans add under multiplication. Both $F,P$ must be mixed since $T$ is even and $F$ is mixed.

The next two arguments handle distinct ways to compute (1).

## Reversing the earlier circuit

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

## The odd spans

**Lemma 2.** Suppose $T=FP$ as in (1) has span at most four. If $P$ has span one or three, $T$ can be computed from the two anchors in at most five additions with even multipliers. There is no restriction on numerical coefficient sizes or contents.

*Proof.* For a Laurent polynomial $Q$, let $w(Q)$ be the fewest signed binary monomials summing to $Q$, including multiplicities, with $w(0)=0$. This is the sum of the corresponding minima for its coefficients. The even part of $FQ$ needs at most $w(Q)-1$ additions if nonzero, since every term selects just one of $A,B$. Thus assume $w(P)\ge7$.

### Binomial factors exposed by the circuit

First suppose $P=(1+u)Q$ up to a unit, where $u$ is a unit and $Q$ obtainable in at most three additions. If $w(Q)\le5$, an even $u$ can be applied after computing the even part of $FQ$. For odd $u$, write $FQ=K+J$ in its even and odd pieces. The odd equation is $J=-uK$, so
$$
                         T=(1-u^2)K .
$$
This again costs at most five gates.

Otherwise $Q=(1+v)W$ up to a unit, with $W$ obtainable in at most two additions. Indeed six leaves of a three-gate computation from one require either a repeated final parent or a first gate common to all paths. With distinct final parents one needs the four leaves of the repeated first gate at the second stage and two more leaves at the other parent. The common binomial can then be factored out by replacing the first result by one.

If either $u,v$ has even grade difference, apply that factor last and treat the other as above using $w(W)\le4$. If both are odd, orient them to positive exponents. Both exponents must be one since the span of $P$ is odd and at most three. The spans of $W,F$ are both one. Write $u=xX,\ v=yX$. For $x=-y$ the two binomials already give an even binomial. Otherwise invariance under $X\mapsto-X$ forces $F,W$ to provide the two conjugate binomials with multiplicities. After normalizing lowest exponents, one has
$$
             T=F(0)W(0)(1-x^2X^2)(1-y^2X^2).
$$
The constant $F(0)$ is an available anchor representative. Since $w(W)\le4$ and both coefficients are nonzero, $w(W(0))\le3$. Apply this coefficient in at most two gates and the two final binomials in two more.

### Four-gate forms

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

### The two remaining forms at span three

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

## Three gates before a mixed auxiliary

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

## Two elementary divisibility observations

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

## Completing the equal-span case

We prove that (4) always costs at most five gates from the available anchors when there are at most three earlier gates. The expression to compute is the even part
$$
                    (p_0+p_2Y)A+p_1 X B .                  \tag{6}
$$
The odd term $B$ is stored as $B/X=f_1$, so $XB$ is a free legal shift.

Again assume $w(P)\ge7$. The exposed-binomial reductions in Lemma 2 apply without change through the case of two odd binomials. In that case the span two of $P$ makes both widths one and $W$ scalar. Projecting the two binomials times $F$ costs at most three gates, since their product has four terms. Apply $W$ in at most two gates by evaluating its two-gate expression at $X=1$ and using the resulting scalar multiplication on the projected value.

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

## Conclusion

A linear target in (1) gives span two and hence span one for $P$. Lemma 2 rules it out. Irreducibility of any higher-degree essential target when $n\le5$ was excluded by Lemma 1. For a quadratic, either both spans are two or the span of $P$ is one or three. Lemma 2 excludes the odd spans independently of the number of targets. In the equal-span case primitivity and $n\le5$ suffice by Lemma 1. Without primitivity the argument above works for $n\le4$. This proves all assertions. $\square$
