import SdUniform

/-!
# Bounded relative shifts, a depth lower certificate

All circuits have input 1 and may also use zero. The equations for
Net allow repeated parents, both signs, zero shifts, unbounded exact
right shifts and arbitrary sharing. Net.absolute covers absolute values
by flipping signs. The lower theorem does not require oddness except
when defining the population of uniformly distributed targets.

For h high bits and H discarded bits, a sufficient cut is j = 0 or
S*(j-1)+d ≤ H. Net.high gives the signed digit representation with
at most tail d j terms. The absolute value of its integer error plus
its active length is at most tail d j + 1. Circuit.cover gives the
ordinary multiset cover with length stated in residues_length.
The sharper nonadjacent cover uses ways_bound. The path proof and both
finite covers allow arbitrary cancellation.

Benchmark w S D means the least order with all upper-tail constraints
from uniform.md, using exact natural subtraction and the Pascal
recursion. Benchmark.uniform_net proves the bounded-error assertion
on actual DAGs outside one list of length at most
2^(w - min(w,S)/64), where the division inside the exponent is floored.
Benchmark.uniform_mean and Benchmark.uniform_worst apply to the full
odd w-bit population defined by words_mem. All bounds are finite.
There is no construction theorem or claim about leading size here.
-/

namespace Shift.Depth

#print axioms tail_eq_bin_sum
#print axioms Net.absolute
#print axioms Net.output
#print axioms Circuit.expansion
#print axioms Net.high
#print axioms Circuit.cover
#print axioms residues_length
#print axioms Weight.step
#print axioms ways_bound
#print axioms ways_small
#print axioms exceptional_window
#print axioms benchmark_exists
#print axioms Benchmark.unique
#print axioms Benchmark.bound
#print axioms Benchmark.net_exceptions
#print axioms words_mem
#print axioms words_nodup
#print axioms words_length
#print axioms Benchmark.first_moment
#print axioms Circuit.growth
#print axioms Benchmark.outer
#print axioms Benchmark.uniform_net
#print axioms Benchmark.uniform_mean
#print axioms Benchmark.uniform_worst
#print axioms power_span

end Shift.Depth
