import AgExactPairs
import AgExactUnsigned
import AgExactSigned
import AgExactSignedUpper
import AgExactAsymp
import AgExactSignedMain

/-!
# A01 Complete Entry (`AgExactReview`)

Full formal verification of task A01 (`shannon` / `AgExact`, following
`refs/complexity/shannon/exact-transpose.md`), Lean 4.36.0 `Std` only (no Mathlib):

1. **Pairing & power-of-two grouping (`AgExactPairs.lean`)**:
   - `Shift.Exact.pairWindow_spec`, `pairAll_spec`, `pairAll_ceil`
   - `Shift.Exact.splitPow2_exists`, `Pow2Split.chunks_le`, `Pow2Split.merge_cost`
   - `Shift.Exact.groupByKey_spec`

2. **Unsigned exact minimum depth (`AgExactUnsigned.lean`, `AgExactAsymp.lean`)**:
   - `Shift.Exact.exact_unsigned_odd`: addition-only, positive-odd normalized,
     strictly left-shifted physical circuit attaining exact depth `rank (wt x)`
     (zero `+1` slack) for every odd `x < 2^w`.
   - `Shift.Exact.exact_unsigned_tight`: paired upper + lower bound.
   - `Shift.Exact.pos_circuit_depth_lower`: lower bound against arbitrary
     positive binary rational shifts (`PosCircuit`).
   - `Shift.Exact.exact_unsigned_asymp`: explicit cleared-denominator law
     `2 * L^2 * a.length ≤ L * w + 24 * w * rank L` for `256 ≤ w.log2`.

3. **Signed NAF exact minimum depth (`AgExactSigned.lean`, `AgExactSignedUpper.lean`,
   `AgExactSignedMain.lean`, `AgExactAsymp.lean`)**:
   - `Shift.Exact.toNAF_eval`, `toNAF_nonAdj`, `toNAF_pos_bound`, `nafWt_min_weight`
   - `Shift.Exact.signed_circuit_depth_lower`: lower bound against arbitrary
     signed dyadic shifts (`Shift.Depth.Circuit`: repeated parents, zero shifts,
     both signs, unbounded exact right shifts, arbitrary sharing).
   - `Shift.Exact.exact_signed_odd`: edge-signed odd-magnitude physical circuit
     (magnitudes `< 2^(w+1)`, strictly positive left shifts) attaining exact
     depth `rank (nafWt x)` (zero `+1` slack) for every odd `x < 2^w`.
   - `Shift.Exact.exact_signed_tight`: paired upper + general rational-shift
     lower bound.
   - `Shift.Exact.exact_signed_asymp`: explicit cleared-denominator law
     `2 * L^2 * a.length ≤ L * W + 34 * W * rank L` for `W = w + 1`, `256 ≤ W.log2`.
-/
namespace Shift.Exact

#print axioms Shift.Exact.pairWindow_spec
#print axioms Shift.Exact.pairAll_ceil
#print axioms Shift.Exact.splitPow2_exists
#print axioms Shift.Exact.Pow2Split.chunks_le
#print axioms Shift.Exact.Pow2Split.merge_cost
#print axioms Shift.Exact.groupByKey_spec
#print axioms Shift.Exact.finish_bits
#print axioms Shift.Exact.extractBlocks_spec
#print axioms Shift.Exact.build_uniform_pow2_groups
#print axioms Shift.Exact.exact_unsigned_odd
#print axioms Shift.Exact.exact_unsigned_tight
#print axioms Shift.Exact.pos_circuit_depth_lower
#print axioms Shift.Exact.eight_mul_rank_le
#print axioms Shift.Exact.exact_transpose_cost_bound
#print axioms Shift.Exact.exact_unsigned_asymp
#print axioms Shift.Exact.toNAF_eval
#print axioms Shift.Exact.toNAF_nonAdj
#print axioms Shift.Exact.toNAF_pos_bound
#print axioms Shift.Exact.nafWt_min_weight
#print axioms Shift.Exact.signed_circuit_depth_lower
#print axioms Shift.Exact.SignedAtMost.minimum
#print axioms Shift.Exact.signed_combine
#print axioms Shift.Exact.finish_sbits
#print axioms Shift.Exact.naf_colors_le
#print axioms Shift.Exact.extractSBlocks_spec
#print axioms Shift.Exact.exact_signed_odd
#print axioms Shift.Exact.exact_signed_tight
#print axioms Shift.Exact.exact_signed_asymp

end Shift.Exact
