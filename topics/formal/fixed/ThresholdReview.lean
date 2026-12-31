import ThreeReview
import GtAll

namespace Fixed.Tri.Sweep

/-- Full cost projection for the example used in the paper. -/
theorem boundary64 {w l r : Nat} :
    Feasible 64 w l r ↔
    311637228345912909530924661248 ≤ l ∧
    311637228345912909530924661249 ≤ w ∧
    (w < 311637228345912909530926328832 → 155818614172956454765461496832 ≤ r) ∧
    (w < 311637228345912909530926325248 → 155818614172956454765461498624 ≤ r) := by
  rw [exact_large (by decide),Frontier,sample64.1,sample64.2.1]
  rfl

theorem instance64 :
    peak 64 + 1 = 16422913658881 ∧ span 64 = 10948608276480 := by
  decide +kernel

#print axioms boundary64
#print axioms instance64
#print axioms exact_all
#print axioms exact_large
#print axioms exact_small
#print axioms exact_positive
#print axioms three
#print axioms minimum_depth
end Fixed.Tri.Sweep
