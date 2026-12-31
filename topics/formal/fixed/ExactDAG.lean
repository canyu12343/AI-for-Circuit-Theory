import ThresholdReview
import GtLedger

namespace Fixed.Tri.Sweep.Ledger

theorem feasible64 {w l r : Nat} :
    Works 64 w l r ↔
    311637228345912909530924661248 ≤ l ∧
    311637228345912909530924661249 ≤ w ∧
    (w < 311637228345912909530926328832 → 155818614172956454765461496832 ≤ r) ∧
    (w < 311637228345912909530926325248 → 155818614172956454765461498624 ≤ r) :=
  same.trans boundary64

#print axioms exact_dag
#print axioms feasible64
#print axioms ports_len
#print axioms ports_unique
#print axioms valid
#print axioms lower_layer
#print axioms req_len
#print axioms req_nd
#print axioms req_range
#print axioms exact_positive
#print axioms exact_small
#print axioms exact_large
#print axioms three
#print axioms minimum_depth

end Fixed.Tri.Sweep.Ledger
