import SlReview
import AgSecondCover
import AgSecondNested

/-!
A04 unified entry: Single-constant multiplication second term
(`review/horizon/shannon-referee/second-nested.md` & `second-bilinear.md`).

Reuses the baseline counting/first-term module `SlReview` (`Shift.Count.*`) and
adds pure-`Std` finite covering lemmas (`AgSecondCover`) plus training-tag
uniqueness, mask non-interference, decoding uniqueness, exact reverse-edge
adjoint & gate count, and cleared-denominator arithmetic (`AgSecondNested`).
-/

#print axioms Shift.Second.linSolutions_le_gcd
#print axioms Shift.Second.translate_overlap_sum_nodup
#print axioms Shift.Second.exists_quadratic_translate
#print axioms Shift.Second.cauchy_schwarz_density
#print axioms Shift.Second.bin_pair_inj
#print axioms Shift.Second.tag_pair_determines_block
#print axioms Shift.Second.mask_noninterference
#print axioms Shift.Second.field_no_overlap
#print axioms Shift.Second.mixed_intervals_visible
#print axioms Shift.Second.decode_triple_unique
#print axioms Shift.Second.vdot_set_add
#print axioms Shift.Second.revStep_adjoint
#print axioms Shift.Second.reverse_circuit_gate_count
#print axioms Shift.Second.second_term_exact_sum
#print axioms Shift.Second.denominator_shift_exact
