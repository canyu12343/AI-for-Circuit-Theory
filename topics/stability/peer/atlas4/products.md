> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# Two-component products

Let $R$ be the destination parameter, $Z=2^R$, and $X^2=2^{-\epsilon}Z$ for one fixed $\epsilon\in\{0,1\}$. We work formally over $\mathbb D=\mathbb Z[1/2]$. A unit monomial is $\pm2^i X^j$. Multipliers with even $j$ give shifts legal on every integer parameter. At a source of parity $\epsilon$ the formal variable $t^{1/2}$ differs from $X$ by a signed power of two, so the formulation is equivalent to the one in the four-helper proof.

**Lemma.** Suppose a scalar target $T(Z)$ has odd constant term, degree at most two, and integer numerator of absolute coefficient sum at most 169 after clearing a power-of-two denominator. Suppose $F$ has two nonzero grades, each a unit monomial times one of two available anchor polynomials with nonzero constant terms. Let
$$
      T=F P ,
$$
where $P$ is obtainable from $1$ by at most four additions with unit monomial multipliers. Then $T$ is obtainable with at most five additions from the available anchors and $1$, using only multipliers with even exponent. The construction is a Laurent identity and specializes at every integer destination.

## Signed weights and large products

Let $w(n)$ be the fewest signed powers of two summing to a dyadic number $n$, and let $w(P)$ sum these minima over the coefficients of a Laurent polynomial. The weight ignores any common signed power of two. A minimum representation never has a repeated exponent, since equal exponents can be cancelled or combined. Thus $w(0)=0,w(1)=1$, signs and factors of two can be discarded, and for positive odd $n>1$
$$
  w(n)=1+\min\{ w((n-1)/2), w((n+1)/2) \}.
$$

We first dispose of $w(P)\ge10$. Every four-addition polynomial of this weight factors as a binomial times a polynomial obtainable by at most three additions. To see this, count input leaves after unfolding the gates, starting from $1$. The first intermediate has two leaves. If the last parent is repeated, the desired factor is immediate. Otherwise reaching ten leaves requires the second intermediate to have four leaves, since three would allow at most six in the third and nine in the last. The third must then have at least six, so it uses two copies of the second or one copy each of the first and second. The other final input also uses the first intermediate. Thus every path passes through the first gate and its binomial factors out. Similarly every three-addition polynomial of weight at least six has a binomial factor with a quotient obtainable in at most two additions. These factors have the form $1+c X^j$ up to a unit, allowing $j=0$.

If the four-gate factor is even, write $T=(1+c X^{2j})FQ$, so $FQ$ is even. Computing $FQ$ uses at most four gates with the original shifts, including the split $F$. Projecting to even exponents costs at most four gates. For a direct verification, the two components of $F$ are free. The next two intermediates cost at most two gates each, and the last output requires one gate. To exceed four, both intermediates would need two distinct new component labels each. The final gate cannot use the latter intermediate since its off-zero label cannot match the earlier ones. A repeated input would force its two component labels to be equivalent by cancellation. An unused intermediate may be omitted. This proves the bound, and one more gate restores the even binomial.

For an odd factor $1+cX^j$, choose $j>0$ by reversing it if necessary. Its conjugate $1-cX^j$ also divides the even $T$, and the two factors are coprime over $\mathbb Q$. The span of $T$ is at most four, so $j=1$. Write $T=(1+cX)FQ$. If $w(Q)\le5$, the even part $K$ of $FQ$ uses at most five shifted copies of the two earlier anchors. Indeed each monomial of $Q$ selects one of the components of $F$. The odd part of $FQ$ equals $-cX K$. Thus $T=(1-c^2 X^2)K$, costing at most five gates.

Otherwise $Q$ has a second binomial factor as above. An even factor can again be removed first, since the remaining three-gate expression includes the other binomial. A second odd factor has width one. Opposite odd factors already give an even binomial. In every other case $T$ contains both norm factors, with multiplicity, and its degree forces
$$
     T=\lambda(1-c^2 X^2)(1-d^2 X^2).
$$
Here $\lambda$ is the odd constant term up to sign. As a polynomial in $Z$ the two ratios $c^2 2^{-\epsilon},d^2 2^{-\epsilon}$ are positive powers of two allowing negative exponents. Clearing denominators yields absolute mass at least $4|\lambda|$, by taking the product of the two primitive integer binomials. Thus $|\lambda|\le42$ and $w(\lambda)\le4$, which also follows immediately from the signed-weight recurrence. Three gates produce $\lambda$ from $1$, and two gates supply the binomials.

## Reduction to a small norm

We may now take $w(P)\le9$. Multiply $F$ and divide $P$ by a unit monomial so the smallest exponent of $F$ is zero. Since $T$ has nonzero constant term, $P$ also begins at zero. Write
$$
     F=H(X^2)\,U(X)
$$
by removing the greatest common divisor of the even part and the odd part divided by $X$, viewed as polynomials in $X^2$ over $\mathbb D$. Remove any remaining odd content of $U$ into $H$, so $U$ is primitive. The two polynomials $U(X),U(-X)$ are coprime over $\mathbb Q$, because their even and odd parts have no common factor and the constant term is nonzero. The identity $UP=U(-X)P(-X)$ implies
$$
       P=U(-X) V(X^2),\qquad
       T=H(X^2)\, U(X)U(-X)\,V(X^2).
$$
Primitivity gives $V\in\mathbb D[X^2]$, since division by the primitive $U(-X)$ introduces no odd denominator. The degree bound in $X^2$ gives
$$
        \deg H+\deg_X U+\deg V\le2 ,
$$
where the degrees of $H,V$ use their own argument. Both grades of $U$ are present. Normalize its constant and odd coefficients by choosing an overall dyadic unit and a monomial $X'$ equal to a signed power of two times $X$. Write $Y=(X')^2=2^i Z$ for an integer $i$. Every power of $Y$ gives an allowed shift at every integer destination. The two component anchors below may be used up to units because their original scalar polynomials have nonzero constant terms.

## Linear $U$

Write $U=a+b X'$, with $a,b$ coprime positive odd integers, absorbing a sign into $X'$. The two available anchor representatives are $aH,bH$ up to units.

If $V=q$ is constant, take $q$ odd up to a free shift. The odd parts of the extreme coefficients of $T$ give $|q|a^2,|q|b^2\le169$. Form $a(aH)-bY(bH)$, then multiply by $q$. This costs at most $w(a)+w(b)+w(q)-2\le5$. Indeed if $\max(a,b)\ge11$, then $|q|=1$ and $a,b\le13$. If $3\le\max(a,b)\le9$, both weights are at most two and $|q|\le18$. If both are one, $w(q)\le5$ for $|q|\le169$.

For nonconstant $V$, $H=h$ is constant. Up to a common sign write
$$
    T=h(a^2-b^2Y)(r+\sigma s2^kY)
$$
with $h,r,s$ positive odd integers and $\sigma=\pm1$. We may assume $a\le b$ by inverting $Y$ and exchanging both pairs of coefficients. The same multiplication strategy works if
$$
      w(a)+w(b)+w(r)+w(s)\le7 .
$$
Also $w(ar)+w(as)+w(br)+w(bs)=w(P)\le9$.

For clarity the remaining finite bounds are explicit. With a common denominator $2^m$ and leading numerator exponent $n$, the coefficient mass divided by $h$ is
$$
    2^m a^2 r+2^n b^2 s+
       \big|\sigma 2^p a^2 s -2^{m+n-p}b^2 r\big| .
$$
Here $0\le m,n\le7$, and $0\le p\le m+n$ since a negative exponent in the middle term could not cancel against the other, nonnegative, exponent. Thus $a,b\le13,\ r\le169/a^2,\ s\le169/b^2$. Checking the smaller middle magnitude and $h=1$ only enlarges the possibilities. The function `verify_linear` in `norm_certificate.py` leaves just
$$
    (a,b,r,s)=(1,3,3,11),(1,3,5,11),(1,3,11,3),(1,3,11,5),(3,5,3,3).
$$
In the first four cases $h,3h$ are available, and each of $5h,11h$ costs one gate. Form $h(r+\sigma s2^kY)$ in at most three gates and apply $1-9Y$ in two. In the last case form $3(3h)-5Y(5h)$ in three gates, then apply $3(1+\sigma2^kY)$ in two.

## Quadratic $U$

Now $H,V$ are constant. Absorb binary units and signs so the two available anchor representatives and the target have the form
$$
   A=h(a+\sigma c\,2^k Y),\quad B=hb,\quad
   T=h q\big((a+\sigma c\,2^kY)^2-b^2Y\big),
$$
where $h,q,a,b,c$ are positive odd integers, $\gcd(a,b,c)=1$, and $\sigma=\pm1$. This normalization uses $T(0)$ odd and absorbs a possible overall sign of $T$. We may assume $a\le c$. Replacing $Y$ by $2^{-2k}/Y$ exchanges $a,c$ up to allowed monomials and preserves $k$.

The direct expansion
$$
       T=q\big(a A+\sigma c\,2^kY A-bY B\big)
$$
costs at most five gates whenever either
$$
        w(q)+w(a)+w(b)+w(c)\le7,\qquad
        w(qa)+w(qb)+w(qc)\le6
$$
holds. In the first case multiply by $q$ last. In the second distribute $q$ into the three coefficients.

For the remaining cases, let $2^m$ be a clearing denominator and let $n$ and $p$ be the binary exponents on the leading numerator coefficient and on the negative middle contribution. The coefficient mass condition is
$$
 hq\left(2^m a^2+2^n c^2+
   \left|\sigma 2^{(m+n)/2+1}ac-2^p b^2\right|\right)\le169 .
$$
We have $m,n\ge0$ of the same parity and $p\ge0$ by integrality. The sum of the endpoint terms dominates $2^{(m+n)/2+1}ac$, so $hq\,2^p b^2\le169$ as well. It follows that $m,n,p\le7$ and $a,b,c\le13$. Also $k=(m+n)/2-p$.

The function `quadratic_cases` checks these explicit bounds. After dropping repeated tuples $(h,q,a,b,c,k,\sigma)$ there are 45 exceptions to the two weight tests, all with $h=1$. For $a=c$ the remaining cases satisfy $w(qa)+w(qb)\le5$. Compute $A+\sigma2^kY A$ in one gate and use the two multipliers $qa,qb$. Every remaining case has positive sign. Two exceptional identities suffice in addition to the short table in `norm_certificate.py`.

* For $(q,a,b,c,k)=(1,3,11,7,1)$, use $T=(14Y-8)A+33(1+Y)$, computing $33=32+1$ just once.
* For $(q,a,b,c,k)=(13,1,3,3,0)$, form $9$ in one gate from $3$, then $1-3Y+9Y^2$ in two gates, and multiply by $13$ in two more.

For each of the 23 table rows the pair $(x,y)$ gives a six-leaf identity. More explicitly, with $R=2^kY$,
$$
  T=(x+yR)A+u+v Y/2^{\max(0,-k)}+zR^2,
$$
where
$$
  u=a(qa-x),\qquad
  v=2^{\max(0,k)}(2qac-cx-ay)-2^{\max(0,-k)}qb^2,
  \qquad z=c(qc-y).
$$
In each row $w(x)+w(y)+w_b(u)+w_b(v)+w_b(z)\le6$, where $w_b$ counts signed shifted copies of the available $1,b$. The script needs only upper bounds on $w_b$, obtained by explicitly adding copies of these two labels. Thus five gates suffice in every row. All shifts in the resulting identities have integral exponents at every integer destination, including the inverted cases. This completes the proof. $\square$

## Reproduction

```powershell
python -B -X utf8 'peer/atlas4/norm_certificate.py'
```

The check enumerates bounded coefficient tuples only. It does not search over circuits or over the unbounded evaluation parameter.
