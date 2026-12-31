import SuReview
import AgMatrixPositive

/-!
B03 review entry: Rectangular constant matrix multiplication leading term `P / log₂(mrw²)`.
Reuses baseline positive matrix-circuit upper bound `SuReview` (`Shift.Positive.upper`,
`Shift.Positive.Legal.physical`) and adds pure-`Std` virtual-word carry invariant,
prefix telescoping, positive high-correction bound, pair-retention accounting,
zero-row evaluation, and orientation symmetry (`AgMatrixPositive`).
-/

#print axioms Shift.Matrix.carry_invariant
#print axioms Shift.Matrix.long_slot_step
#print axioms Shift.Matrix.prefix_telescope
#print axioms Shift.Matrix.positive_high_correction
#print axioms Shift.Matrix.pair_retention_at_most_one
#print axioms Shift.Matrix.zero_row_eval
#print axioms Shift.Matrix.matrix_orientation_symm
