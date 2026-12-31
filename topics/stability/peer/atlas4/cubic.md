> 原始工作稿，保留当时的结论与待核事项。请对照[本批复核范围](README.md)阅读。

# Four targets of degree at most three have no parity change at eight gates

Use the model and notation of [Four targets are necessary](three.md). The single remaining degree question for a smallest list is whether four targets of degree at most three can change feasibility with parity at the four-auxiliary budget.

**Theorem.** For four fixed targets of degree at most three, the truth value of $C(r)\le8$ is eventually constant. No restriction on odd coefficient contents is needed. Together with [the quartic example](quartic.md), the least possible maximum degree for four targets is four.

The proof gives a finite calculation on exponents of monomials. The degree bound restricts the Laurent degrees. The binary heights of the coefficients remain arbitrary integers.

## 1. Reductions

We use the product reduction of §3 of the [main paper](submission.md). Write
$$
    F=A+B,\qquad P=E+O,\qquad
    AO+BE=0,\qquad T=AE+BO=FP.                             \tag{1}
$$
The letters $A,E$ denote even pieces in $X$, and $B,O$ odd pieces. All four are nonzero. The odd anchor $B$ is stored after removing an odd unit. As before, a unit means a signed power of two times a Laurent monomial in $X$. The replacement must use only even units. It suffices to supply $T$ from the earlier gates and one in at most five further gates.

The span of each target in $X$ is at most six because the original parameter is a binary unit times $X^2$. The earlier gates on this ancestry are all target gates, so their spans obey the same bound. They supply distinct nonzero labels, each different from one. If a formal unit relation made two of these labels equivalent, evaluation at the source would contradict minimality.

Only $T$ of span six requires analysis. Indeed Lemma 2 and the equal-span argument of §§4–5 of the main paper cover smaller spans using at most three earlier gates. Those arguments constrain the span of $T$ alone and do not bound the degrees of the earlier gates. By Proposition 2 of [the three-target proof](three.md), at most two earlier gates suffice for the replacement whenever they supply both anchor representatives. We shall therefore consider computations using all three earlier gates.

Assume $w(P)\ge7$, since otherwise its projection costs at most five gates. Here $w$ is signed binary monomial weight as in [the three-target proof](three.md). By (3) there, three multiplier forms remain.

The product of four odd binomials is easily disposed of. After orientation, their four positive odd widths sum to an even number at most five, since $F$ is mixed. Hence all widths are one and $F$ has span two. If two letters are opposite, apply their even binomial product last, after projecting the other two factors in at most three gates. Otherwise $P(X)$ and $P(-X)$ are relatively prime over the rational Laurent ring, since both split into linear factors. But $F(X)P(X)=F(-X)P(-X)$ would force $P(-X)$ to divide $F(X)$, contradicting the spans.

The other forms are
$$
\begin{array}{c|l|c}
 t&P&\text{odd letters}\\\hline
 0&(1+a+b)(1+c+d)-ac& b,d\\
 1&(1+a)(1+b)(1+c)+d& a,b,c.
\end{array}                                                  \tag{2}
$$
In row 1 an odd correction can first be made even by inverting one factor and transferring the extracted odd unit to $F$. This exchanges the two anchor components up to legal shifts.

## 2. Earlier gates and degree bounds

Set $V_0=1,\ V_1=H=1+u$. After absorbing free even units into later uses, the second earlier gate $V_2=J$ has one of the forms
$$
 \begin{array}{c|ccc}
 f&0&1&2\\\hline
 J&1+v&H+v&H(1+v).
 \end{array}
$$
For the third gate and the two representatives use
$$
 \begin{aligned}
    K&=V_i+w V_j,\qquad 0\le i\le j\le2,\\
    (A,B_0)&=(K,V_l)\ \text{or}\ (V_l,K),\qquad
                      0\le l\le2,\qquad B=xB_0 .
 \end{aligned}                                               \tag{3}
$$
The letters $u,v,w$ are even units and $x$ is odd. If $K$ is absent from the two representatives the three-target proof already applies. In the enumeration the diagram code consists of the five digits $f,i,j,l,s$, where $s=0,1$ records the order in (3).

Discard diagrams in which an earlier gate is unused. For $f=0$, exchanging $H,J$ is harmless because they are independent. From each symmetric pair keep $(i,j,l)=(0,1,2),(1,1,2),(1,2,1)$, respectively, in place of $(0,2,1),(2,2,1),(1,2,2)$. If $i=j=l$, the two representatives have binomial ratio and Lemma 6 of the main paper applies with the common factor retained as the root. For $f=2$ and $i,l\ge1$, all labels used after $H$ are multiples of $H$ formed without the root. Regard $H$ as the root and use Proposition 2 of the three-target proof on the two subsequent gates. This is valid by linearity in the root.

### 2.1. Degrees of the multiplier

Write $d_z$ for the Laurent degree of a unit $z$. For type 0, erasing a whole exponent among eight raw terms would leave at most six. Thus all raw degrees survive and lie in an interval of length at most five containing zero. In particular
$$
          d_a,d_c\in\{-4,-2,0,2,4\},\qquad
          d_b,d_d\in\{-5,-3,-1,1,3,5\}.
$$
Exchanging the two factors and reversing $X$ allow the lexicographically least degree tuple among these four transformations.

For type 1 we can take
$$
                1\le d_a\le d_b\le d_c\le5,\qquad
                |d_d|\le4.
$$
Indeed, reversing $X$ if needed makes the number of negative binomial widths even. Invert the negative factors and sort. The correction is still even. If the lowest product degree zero survives, the stated bounds follow because the highest product degree is odd and cannot be erased by the correction. Otherwise $d_d=0$. This has already used the two raw terms that may disappear, so the remaining span is at least $d_b+d_c$. The same bounds follow.

### 2.2. Degrees of the earlier gates

Orient $H$ so that $0\le d_u\le6$. For $f=0,2$ orient the other binomial the same way. The allowed ranges are
$$
 \begin{array}{c|l}
 f&\text{range for }d_v\\\hline
 0&0\le d_v\le6\\
 1&d_u-6\le d_v\le6\\
 2&0\le d_v\le6-d_u .
 \end{array}
$$
All endpoints are inclusive and we use only even degrees. In row 1, loss of any whole degree from $H+v$ would leave at most one term, making $J$ zero or equivalent to one. Its raw extrema therefore give its actual span. In the other rows the extreme degrees always survive for a nonzero result, including the case of a scalar factor.

For any nonzero polynomial $U$ write $\ell(U)$ for its least degree and $s(U)$ for its span. Set
$$
                 p=d_w+\ell(V_j)-\ell(V_i).
$$
If $|p|>6$, the two translated intervals are disjoint and $K$ has span greater than six. Thus $-6\le p\le6$. If $i=j$ we may invert the multiplying binomial to arrange $p\ge0$.

### 2.3. Combining the degree choices

List all possible extreme degree pairs of $K,E,O$. The only levels outside a proposed pair that can disappear have at least two raw terms each. For $K$ permit any such loss. For $E,O$ of type 0 forbid it, and for type 1 permit at most two raw terms lost on each part. Some extra possibilities are harmless.

The equality $AO=-BE$ fixes the remaining degree and requires
$$
 \begin{aligned}
     d_x &=\ell(A)-\ell(B_0)+\ell(O)-\ell(E),\\
     s(A)-s(B_0)&=s(E)-s(O).
 \end{aligned}                                               \tag{4}
$$
In particular the two lower endpoints of $F$'s parts are the corresponding endpoints of $P$'s parts plus a common translation. The two upper endpoints are also obtained by a common translation, differing from the lower translation by $s(A)-s(E)$. This gives
$$
                      2s(P)+s(A)-s(E)=s(T)=6 .              \tag{5}
$$
Equations (4) and (5) complete the degree enumeration. It is sufficient to try a degree tuple once even when several proposed endpoint pairs produce it.

## 3. Unrestricted coefficient heights

The enumeration now uses the technique of §3 of [the three-target proof](three.md), with the changes specified here. We describe them since the degree tuple is now fixed while exploring the coefficient heights.

Use the letters $a,b,c,d,u,v,w,x$ in this order. Each denotes
$$
                  (-1)^{\tau_j}(-2)^{h_j}X^{d_j},
$$
with arbitrary integer heights $h_j$. A raw term in $AO+BE$ has a binary mask $m$ of letters. There are at most 56 such terms, since $K$ has at most eight raw terms and its partner at most four. Group by $m\cdot d$. A singleton makes (1) impossible. For a fixed diagram it suffices to use each partition of the masks once. The coefficient equations depend only on the partition and all prescribed parities are the same. The certificates below work for every degree vector with this partition.

Set $\tau_x=0$ by $X\mapsto -X$ and try all other sign bits. Put $\sigma_m=(-1)^{m\cdot\tau}$. Since $(-2)^h\equiv1-3h\pmod9$ for every integral $h$, the following tests for a group $G$ are necessary:
$$
 \sum_{m\in G}\sigma_m\equiv0\pmod3,\qquad
 \left(\sum_{m\in G}\sigma_m m\right)\cdot h
                  \equiv\frac{\sum_{m\in G}\sigma_m}{3}\pmod3.      \tag{6}
$$
Keep the linear conditions over $\mathbb F_3$, including the reductions of each new integral constraint on $h$. Inconsistency closes a branch.

Start with an empty affine system $Lh=b$. Regroup each degree group modulo the rational row space of $L$. In such a class $I$ with representative $m_I$, the contribution is $c_I(-2)^{m_I\cdot h}$, where
$$
 c_I=\sum_{m\in I}\sigma_m(-2)^{(m-m_I)\cdot h}.
$$
All relative heights here are fixed. Reject nonintegral relative heights. Omit zero classes. One surviving class in any degree group is impossible. If two or more survive, the minimum valuation must be shared, so branch on all pairs $I,J$ in such a group by adding
$$
             (m_I-m_J)\cdot h=v_2(c_J)-v_2(c_I).             \tag{7}
$$
Each difference is independent of the preceding rows and annihilates $d$. Thus the depth is at most seven. Identical reduced affine systems are cached at fixed partition and signs. Even if the path to a cached system retained different consequences modulo three, every integer solution of the reduced system satisfies every original row on either path.

Keep terminals of **every rank** when all classes vanish. As in §3.3 of the three-target proof, choose one integral height vector $h^0$ by testing free coordinates modulo the least denominator of the homogeneous solution matrix. Let $p_j$ be the rows of this matrix multiplied by that denominator. Encode the family by
$$
                       (-1)^{\tau_j}(-2)^{h^0_j}Z^{p_j}.
$$
The lattice substitution $Z^{p_j}\mapsto(-2)^{h_j-h^0_j}X^{d_j}$ is well defined for every solution because $d$ and $h-h^0$ annihilate the rows of $L$. In particular, no maximal-rank assertion about the chosen degree partition is needed. Repeated terminals with identical signs and reduced rows within a diagram are emitted only once.

The early tests compute signed binary expansions after combining masks equal modulo the current homogeneous row space. This gives valid weight upper bounds under further specialization. Discard impossible branches with a forced zero component, or with one of $H,J,K$ forced zero or equivalent to one. A bound $w(E)+w(O)\le6$ suffices by projection. A bound $w(A)+w(B)\le3$ suffices by the ratio reduction in §2.1 of the three-target proof. The emitted line consists of $t$, the diagram code, the number of free coordinates, the sign mask, one representative degree vector, and the eight blocks $(h^0_j,p_j)$.

## 4. Symbolic certificates

The checker first verifies the identity in (1) with exact rational coefficients for each emitted family. It accepts any of the following sufficient tests.

* Two distinct earlier labels coincide up to a unit, which is excluded by minimality.
* The target itself has a signed expansion of at most six terms.
* The quotient $A/B$ or $B/A$ is a sum of at most two units. Use Lemma 6 of the main paper after retaining the common factor as the root.
* The quotient $Q=E/A=-O/B$ is a sum of at most two units. The transposition of Lemma 1 of the main paper computes $A^2-B^2$ in at most four gates. Apply $Q$ in at most one more.
* The quotient $Q$ is computable in at most two gates and $w(A)+w(B)\le4$. Expand $A^2-B^2$ on the two representatives in at most three gates and apply $Q$.
* Both $E$ and $O$, after removal of a unit on the odd part, are computable in at most two gates each. Apply them to the stored representatives of $A,B$ and add the two outputs.
* In the expansion of $AE+BO$ on the two stored representatives, select any collection of disjoint pairs with the same ordered input labels and the same ratio of second to first multiplier. One gate computes the common sum, after which each pair becomes a single shifted use of the new label. Repeat if needed. With $g$ gates spent and $s$ terms left the test succeeds if $g+s-1\le5$. All multipliers can first be made even by absorbing a common shift into each representative. Every accepted contraction is thus a legal gate.

In these tests a two-gate certificate is a sum of at most three signed units or a four-term expansion $s_1+s_2+s_3+s_4$ with $s_1s_4=s_2s_3$. Every quotient accepted by the checker is verified by multiplication.

All remaining families have one free coordinate. The projected integers then have gcd one, so $Y=Z_1^2$ gives legal even shifts, as in §3.3 of the three-target proof. Up to a common change of coordinate $Y\mapsto\pm2^hY^{\pm1}$ and independent binary monomial shifts, the checker selects two earlier labels $D,L$ and verifies $T=UD+VL$ with one of the following rows:
$$
\begin{array}{c|l}
 U&V\\\hline
 1+8Y&Y+2Y^2+8Y^2+Y^3\\
 1+4Y+Y&-4Y^2-Y^2-Y^3\\
 -4Y-8Y^2&8+Y+4Y+8Y^3\\
 16+2Y&8Y-Y^2+8Y^3\\
 8+8Y&2Y+Y^2+8Y^2+16Y^3 .
\end{array}
$$
Every row uses at most six terms in total. The checker tries $h$ in a small range only to select a convenient coordinate system for a successful identity. This imposes no bound on the heights in the enumeration.

## 5. Counts and reproduction

The numerical counts from the height search are as follows. In each row there are 44 diagrams after the reductions in §2. The columns count degree assignments reaching the grouping test, distinct partitions without singletons, sign choices surviving (6) on these partitions, affine systems explored, terminals passing integrality and nonvanishing, and distinct output lines after the early tests.
$$
\begin{array}{c|r|r|r|r|r|r}
 t&\text{degrees}&\text{partitions}&\text{signs}&\text{affine}&\text{terminals}&\text{lines}\\ \hline
 0&24217&21656&107373&10\,973\,718&147458&14352\\
 1&5935&5627&12409&3\,100\,312&24803&982
\end{array}
$$

The verifier records
$$
\begin{array}{l|r|r}
   &t=0&t=1\\\hline
 \text{coincident earlier labels}&8264&24\\
 \text{six terms on the root}&1468&8\\
 \text{ratio}&640&32\\
 \text{transposition and a binomial}&2344&918\\
 \text{direct norm and two gates}&444&0\\
 \text{separate pieces}&904&0\\
 \text{repeated pairs}&96&0\\
 \text{last table}&192&0\\ \hline
 \text{total}&14352&982
\end{array}
$$
These are counts of families in the calculation. No disjointness assumption is made. Every emitted family is either impossible or covered by a five-gate replacement. The reductions prove the theorem. $\square$

The implementation [cubic_families.cpp](cubic_families.cpp) uses primitive integer rows with checked wide elimination products. There are eight variables, and the rank is at most seven. The minor bound of §5 of [the three-target proof](three.md) becomes $7^{7/2}<908$. The projection code checks a bound of 10000 on right sides before scaling by the common denominator. Hence a relative height numerator has magnitude at most $2\cdot8\cdot908\cdot10000$, and signed 32-bit operations suffice for the resulting valuations and their differences. As before, the weight shortcut is skipped on a coefficient with a relative shift exceeding 56, with at most eight terms in any component tested there. A size assertion stops the enumeration if a local cache reaches 400000 systems.

[cubic_check.py](cubic_check.py) reconstructs the formal polynomials over the rationals and verifies the certificates. It imports the elementary polynomial operations of [three_verify.py](three_verify.py). With assertions enabled, Python 3.9 or later and g++ in C++17 mode, use

~~~powershell
python -B -X utf8 cubic_check.py
python -B -X utf8 cubic_run.py
~~~

The [second command](cubic_run.py) recompiles the enumerator in a temporary directory, compares the output multisets and counts with the distributed files, and reruns the certificate checks. The distributed records comprise [type 0](cubic_grid.txt), [type 1](cubic_triple.txt), [type 0 counts](cubic_grid_log.txt), [type 1 counts](cubic_triple_log.txt), [certificate counts](cubic_results.txt) and the [rebuild log](cubic_rebuild.txt).
