# A fixed list of seven sparse polynomials with an alternating minimum cost

*Candidate theorem. This is an ordinary mathematical proof with an exhaustive finite computation, external to the Lean kernel. The exponent threshold below is deliberately conservative. There is no research-priority claim.*

## 1. Statement

We start with the positive odd label 1. A gate forms the positive odd part of the nonzero signed sum of two earlier labels scaled by powers of two. Repeated operands are allowed. Signs, shifts and exact normalization are free. There is no bound on shifts, intermediate labels or depth. The cost counts gates, each of which stores one label. In particular we can use signed dyadic representatives of every nonzero label.

Set \(X=2^N\) and take these seven targets:
\[
\begin{aligned}
 C_1&=1+X^{15},& C_2&=1+X^{14}C_1,& C&=C_2+X^2,\\
 D_1&=1+X^4,&D_2&=D_1+X^2,&D&=D_2+X^{12},\\
 T&=C^2-X^{27}D^2 .
\end{aligned}
\]
**Theorem.** For every integer \(N>2695\) the exact minimum is 11 if \(N\) is even and 12 if \(N\) is odd. In particular even the minimum number of additional labels is not eventually constant for fixed sparse polynomial data. There is no change of objective, no prescribed graph and no storage constraint. The parity here is that of the exponent parameter \(N\), not necessarily that of the maximum target bit length.

The six bank targets take one gate each. They and 1 are distinct by their base-\(X\) digits. The odd target \(T\) dominates them: \(C\ge X^{29}\), \(D<2X^{12}\), so \(T>X^{58}-4X^{51}\) for \(X\ge 2\). For the lower bound we grant all six bank targets and 1 for free and count the gates needed for \(T\) alone. Even a bank output obtained after \(T\) costs a distinct gate over and above this cut.

## 2. Upper bounds

For even \(N\) write \(Y=2^{N/2}\), so \(Y^2=X\). In five gates after the bank compute
\[
 H=C-Y^{27}D,\qquad A=H+Y^{23}H,\qquad
 B=H+Y^4 A,\qquad F=A+Y^3B,\qquad T=B+Y^{28}F .
\]
Indeed the multiplier of \(H\) in the final expression is
\(1+Y^4+Y^{27}+Y^{28}+Y^{31}+Y^{35}+Y^{51}+Y^{58}=C+Y^{27}D\).
All displayed labels are positive and odd.

At every \(N\) form \(P=C-X^{27}D\), then \((1+X^2)P\). Append the four summands
\[
                     X^{14} C,\quad X^{29} C,\quad -X^{31}D,\quad -X^{39}D .
\]
This gives \(T\) in six gates after the bank. Negative signs can be tracked at no cost. Every intermediate expression has constant term 1 and is thus nonzero and odd.

## 3. Reducing unbounded shifts to a finite field

Use a prime \(p=43\) and the field
\[
        K=\mathbb F_3[Z]/(1+Z+\cdots+Z^{p-1}).
\]
The order of 3 modulo 43 is 42, checked by modular powering. A nontrivial 43rd root of unity in characteristic 3 has a Frobenius orbit of length 42, so its minimal polynomial has degree 42. Allow all multipliers in \(\Gamma=\{\pm Z^i:0\le i<p\}\). A field gate is a sum of two independently \(\Gamma\)-scaled earlier values, and the final result too is taken up to \(\Gamma\). The bank and target are evaluated at \(X=(-1)^N Z\).

**Projection lemma.** If there is an integer cut of at most five gates at \(N>2695\), there is a field cut of no greater cost at this evaluation. This is a necessary condition only.

Strip each gate to a raw expression with coefficient 1 on its first parent and a signed power of two on its second. This is recursive: the signed dyadic changes of representatives of both parents are absorbed in the new relative scale and the change of representative of the result. One signed power of two scales the final raw expression to \(T\). Use an exponent vector \(x\) of length six consisting of the final exponent and at most five relative exponents, padded with zeros. The exponents may be negative.

Expand the identity as an integer linear combination of terms
\[
                    2^{a_i x+\lambda_i N},\qquad
      a_i\in\{0\}\cup(\{1\}\times\{0,1\}^5).
\]
Every path visits a gate at most once. There are at most 32 bank leaves of mass at most 4 and target mass at most 32, so total absolute coefficient sum is at most 160. Sort at the assumed solution and cut at every gap of eight or more. At any cut before exponent \(e\), the lower subsum has magnitude below \(2^e\), yet is a multiple of \(2^e\) by the upper subsum. Thus each block sums to zero. This is exact with dyadic rationals as well.

Adjacent differences inside blocks give equations \(R x+\lambda N=t\), with all \(|t_i|\le7\). Each row of \(R\) is a difference of slot vectors. Every square minor of \(R\) has absolute value at most 55 and is either zero or prime to 43. Indeed, if the first column is used and nonzero, pivot on a row with first entry 1 after changing its sign if needed. Orient all other rows with nonzero first entry the same way. Their tails and the pivot tail are binary. Subtraction leaves ternary entries in the other columns. Expansion on the first column thus reduces to a ternary matrix of order at most five. Without the first column this is already true. Hadamard's inequality gives at most \(\lfloor5^{5/2}\rfloor=55\). The only possible obstruction is a determinant of absolute value 43 at order five. But for an odd determinant at most one row can have all five entries nonzero, as two such rows would agree modulo two. The bound then drops to \(\sqrt5\,2^4<43\).

Choose \(r=\operatorname{rank}R\) independent rows and \(r\) columns with a nonzero minor. The dependence of these rows and any additional row given by signed \(r\)-minors on these columns holds on **all** columns, since the selected columns span the column space. Its coefficient on the added row is nonzero. The dependence has sum of absolute coefficients at most \(7\cdot55\). For its coefficient vector \(z\), \(z\lambda N=zt\) with \(|zt|\le7^2\cdot55=2695<N\), so \(z\lambda=0\). This includes rank zero, using the empty determinant 1. Reduction modulo 43 preserves the nonzero pivot minor. It follows that \(R y=-\lambda\) is solvable over \(\mathbb F_{43}\).

Replace the multiplier \(\pm2^{x_j}\) by \(\pm(-1)^{x_j}Z^{y_j}\), with the original sign. Now within a block all \(Z\)-exponents \(a_i y+\lambda_i\) agree modulo 43. The remaining signed coefficient sum is precisely the old zero sum reduced modulo 3, since \(2=-1\) there, even for negative exponents. Consequently the recursively evaluated projected expression agrees with the projected target. This is not a ring homomorphism sending 2 to an indeterminate. The additional exponent comes from the solved linear system, and affects only monomial multipliers and the common parameter.

## 4. Exhaustion of field programs

We make both the structural search and the arithmetic tests explicit. Write \(E\) for the seven available field values (bank and 1) up to \(\Gamma\), and understand every summand below to be independently multiplied by an arbitrary element of \(\Gamma\). The projected target is nonzero. If a shortest field program for it uses fewer gates than the tested size \(g\), pad by replacing its output \(x\) by \(-x-x=x\), as often as needed.

A shortest program has no gate with zero total coefficient in the final output expansion, treating that gate's result as an independent input. Otherwise replace that result by zero and remove its gate. Each affected subsequent gate can be evaluated as before, with an all-zero or one-input operation removed and free rescaling absorbed on outgoing edges. The net output is unchanged, contradicting minimality. The padding preserves nonzero coefficients. In particular all gates reach the final output.

There is a convenient reverse enumeration. Start with two slots of weight 1, the two inputs of the last gate. At each of the next \(g-1\) steps select any nonempty submultiset of slots, sum their weights with independent multipliers from \(\Gamma\), and replace the selected slots by two slots of this new weight. This expands one earlier gate at all of its uses. Zero weights can be skipped by the previous paragraph. Slots remaining at the end may each use any member of \(E\). To verify coverage, run the process in reverse topological order on the actual gates; each edge coefficient first appears as a free unit on a slot. The total coefficient of a gate is the sum of its weighted outgoing edges, and its two new input edges can again use independent units. Changing a weight by a common unit preserves all possibilities. Selecting one slot carries its weight through unchanged up to units.

One can equivalently enumerate ordered wirings forward, using an unassigned bank port 0 for each input that is not an earlier gate. Take unordered pairs of parents with repetition and require each internal result to be used. There are 38 such wirings at four gates and 295 at five gates. Coalescing single-slot expansions and recording a new name for each nontrivial sum gives 15 and 54 different patterns, respectively. Forward and reverse generation agree as sets.

For a weight sum, fix the first input phase at 1, using freedom to scale the new weight. Phases on copies of the same input may be sorted. When the leading group has exactly two copies of a weight, the second phase may be represented by \(\pm Z^i\), \(0\le i\le21\), since exchanging these two copies inverts their quotient. All other phases remain free. These rules suffice for the small finite coefficient lists.

For the endpoint test let \(A=E+E\) and \(B=A+E\) up to \(\Gamma\), dropping zero results in these tables. They include the nonzero shorter sums since \(-x-x=x\). If one of two blocks in a tested split vanishes, it suffices to test the other alone. The target is never zero. The following describes the tests, with \(t\) the field target.

* **Six ports.** All weights are 1. Test membership of \(t\) in \(B+B\) by subtracting every phased element of \(B\) and testing for zero or membership of \(B\).
* **Five ports.** At four gates test \(A+B\). At five gates a single nontrivial sum \(f=1+u\) occurs, with \(u\in\Gamma\), \(f\ne0\), and \(j=2,3,4,5\) of the five slots have weight \(f\). For \(j=2\) test \(t\in fA+B\); for \(j=3\) test \(t/f\in A/f+B\); for \(j=5\) test \(t/f\in A+B\). For \(j=4\) collect every \((t-e)/f\) up to units for \(e\) a phased bank element and test against \(E+B\) (equivalently \(A+A\) for nonzero outputs with shorter sums included). A zero value in this collection would already witness a shorter representation.
* **Four or fewer ports.** The newest weight \(f\) occurs at least twice: after it is introduced each single-slot expansion can only increase a multiplicity. When there is no nontrivial sum, take \(f=1\). For three or four ports, divide by \(f\), subtract every phased choice of the one or two other weighted bank inputs, and test the remainder in \(A\) or for zero. For two ports test \(f\in t/A\), including unit multiples. If a pair vanishes inside an \(A+A\) expression the other pair suffices, already present by doubling under signs.

The zero convention causes no loss: when a vanishing block is omitted the remaining expression has a shorter realization and could also be padded. In the explicit \(B+B\), \(A+B\), or \(fA+B\) tests where the first block could vanish and the second cannot be removed by a zero-remainder check, \(t\) being in \(B\) alone is caught in the tree tests because \(E\subseteq A\subseteq B\) and \(B\subseteq A+B\subseteq B+B\).

## 5. Finite computation and scope

The first checker obtains the following counts. Cardinalities are for nonzero orbits. The last column is existence of any tested representation, with all shorter programs included.

| parity | tested gates | \(|E|\) | \(|A|\) | \(|B|\) | patterns | existence |
|---|---:|---:|---:|---:|---:|---|
| even | 4 | 7 | 2008 | 361123 | 15 | no |
| odd | 5 | 7 | 2009 | 361792 | 54 | no |

One may implement field arithmetic using length-43 coefficient vectors modulo 3, with cyclic convolution. Two vectors are identified if their difference is constant. Choose the lift whose entries sum to zero modulo 3, unique since \(43\equiv1\bmod3\). It is closed under addition, multiplication and rotation, with the lift of 1 given by the constant \(-1\) vector except for a zero in position zero. Reduce by sign and rotation for set operations, or store all 86 representatives for lookup. All inverses used in lookups are checked by multiplication. Hashing accelerates exact comparisons; no randomized test is involved.

The projection and these two finite exclusions give the respective lower bounds of five and six gates after the bank. Combining with §2 proves the claimed minima subject to verification of the finite tests. The proof does not bound the onset sharply, handle every smaller \(N\), or claim that these seven targets are minimal in number or degree. It says nothing about the practical efficiency of such high-degree examples. Its point is failure of eventual cost stabilization even at fixed list size and bounded excess.
