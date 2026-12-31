> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# Degree one cannot have a four-helper cost period

We use the continuation and projection arguments of the four-helper theorem. The only new input is a short compression lemma that has no coefficient restriction.

**Theorem.** For any fixed list of dyadic polynomials of degree at most one in $Z=2^r$ satisfying the regularity conditions of the continuation theorem, the cost category through four auxiliary gates is eventually constant. Feasibility at excess at most four at one regular source above the continuation threshold gives feasibility at every regular integer destination. In view of the quadratic construction, degree two is the least possible degree for such a parity change when coefficient sizes are unrestricted.

## A narrow two-component product

Use $X=t^{1/2}$ in a Laurent motion. An even unit is a signed power of two times an even power of $X$. These multipliers are legal at every integer destination. For a homogeneous odd expression we store a representative after dividing by any odd unit. Thus, for instance, the product of two odd units in a final scalar expression is a legal even multiplier.

**Lemma.** Suppose $F=A+B$ has two nonzero pieces of opposite grades modulo two, supplied by earlier anchors up to units. Suppose $P$ is obtainable from one by at most four additions with signed binary monomial multipliers. If $T=FP$ is nonzero and even with exponent span at most two, $T$ is obtainable from the two anchors by at most five additions with even multipliers.

*Proof.* Here span means largest minus smallest exponent. Since $F$ is mixed and $T$ is even, $P$ must also be mixed. Spans add under multiplication, so both $F,P$ have span one. In any expression below an overall unit multiplying $P$ can be absorbed into $F$, and its two pieces reordered so $A$ is even and $B$ odd. Each term of $P$ contributes just one shifted old input to the even piece of $FP$. Thus six signed binary monomials in $P$ suffice. Assume its minimum such count is at least seven.

If $P=(1+u)Q$ up to a unit with $Q$ obtainable by at most three additions, a nonconstant binomial has span one and $Q$ span zero. The even piece of $F(1+u)$ up to an overall monomial costs one gate. Multiplying by the single coefficient of $Q$ costs at most three more. Indeed evaluation of the circuit for a one-term polynomial at $X=1$ computes that coefficient, and the same circuit applied to the preceding result acts by multiplication. A zero-span binomial can instead be applied last. The remaining three-gate $Q$ either has at most five summands, or itself has a binomial factor with quotient obtainable by at most two gates. This follows by counting leaves. With distinct last parents six leaves require four in the preceding gate and two in the other parent, so both paths go through the first gate. A repeated last parent gives the factor immediately. Removing this second binomial in the same manner leaves at most four summands if it is scalar, or just one coefficient if it has positive span. Both possibilities give a total of at most five gates.

Suppose no such first factor has been extracted. The remaining four-gate expressions with at least seven leaves have the following forms up to a unit, where the letters are units:
$$
 \begin{array}{ll}
  (i)& (1+a)(1+b+c)+d,\\
  (ii)& (1+a+b)(1+c+d),\\
  (iii)&(1+a+b)(1+c+d)\ \text{with one product term omitted},\\
  (iv)&(1+a)(1+b)(1+c)+d.
 \end{array}
$$
Here one may assume every gate is used. A repeated last parent or a first gate common to all paths gives the preceding binomial case. The first intermediate has two leaves. A second with only two leaves cannot reach seven. With four leaves at the second gate, a direct occurrence of one at the third or last gate is necessary to avoid the common first gate. The seven-leaf cases give (i) and the nine-leaf cases (iv). With three leaves at the second, the third has at most six. Six followed by a copy of the second gives (ii), six followed by the first or five followed by the second gives (iii), and all seven-leaf possibilities give (i).

In (i) compute both homogeneous pieces of $F(1+a)$ in at most two gates. Project their product by $1+b+c$ to the even piece using at most two more, and correct the single term $dF$ in one gate.

In (ii) or (iii), a homogeneous trinomial can be applied after projecting the other one in two gates. Two gates apply it, and one more suffices for the possible omitted term. Otherwise, after translating each trinomial's grades, write the product as
$$
                     (K+b)(L+d),
$$
where $K,L$ are sums of two even units, and $b,d$ are odd units.

For (ii), put $F(K+b)=U+V$ in even and odd pieces. The odd equation $dU+LV=0$ gives
$$
             T=(d^2-L^2)(V/d),\qquad V/d=(b/d)A+K(B/d).
$$
Two gates give $V/d$, two apply $L$ twice, and one takes the indicated difference.

For (iii) there are three possibilities.

* If $bd$ is omitted, use $T=L(AK+bB)+K(dB)$, costing five gates.
* If one term of $Kd$ is omitted, write $kd$ for the other one. Use
  $T=L(AK+bB)+d(Ab+Bk)$, again in five gates. The case of an omission in $Lb$ is symmetric.
* If a term of $KL$ is omitted, normalize $K=1+a,\ L=1+c$ so that the omitted term is $ac$. The eight remaining terms are $1,a,c,bd,b,d,bc,ad$. No entire exponent can cancel, since this would leave at most six terms. Span one therefore forces all four even exponents to agree, and all four odd exponents to agree. In particular $\deg b=\deg d$ and $\deg b+\deg d=0$, impossible for odd exponents.

For (iv), if a binomial has even grade difference, apply that scalar binomial after projecting the other two, then correct the last term. Four summands, one binomial and one correction cost at most five gates. If all three differences are odd, orient the binomials to have positive widths. The product has span at least three. The only way to remove an extreme is to cancel it with $d$. This consumes two of the nine leaves. No further exponent can disappear, since at least seven summands are necessary. The surviving exponents still span at least the sum of the two largest widths, which is at least two. This contradicts span one, and proves the lemma. $\square$

## Application to the cost

Use formal homogeneous components at a tight source. The general projection argument in “Four helpers. Specialization and the possible loss of one gate” leaves only two possible overruns. With three required positions the grades have order three, and the proof there already excludes the overrun under the degree-two hypothesis alone, without any size restriction. With two required positions the grades have order two. The first helper $F$ has two old components, the next two helpers $G,H$ have two distinct fresh labels each, and one fresh label at $J$ is required. This reduction does not need the stronger theorem on all velocity denominators.

The two-position argument of the four-helper specialization theorem is independent of coefficient size until it invokes its product lemma. It shows that either two outputs are handled jointly using the equivalent positions of $F$, or a single essential output has the form $T=FP$ in the present lemma. The two-output replacement uses at most five gates for both outputs and is already sufficient. In the single-output case the span of $T$ in $X$ is at most two, and the lemma supplies it in at most five gates instead of using four auxiliaries and one output gate. Other direct helper uses cost only their own output gates. The replacements are Laurent identities with even shifts and therefore work at all regular destinations. This proves the theorem. $\square$
