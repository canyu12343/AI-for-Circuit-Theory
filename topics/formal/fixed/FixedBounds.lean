import FixedReview
import FuUpper

namespace Fixed.Probes
open Four.Power

/-- The same positive odd witness has bounded stored values and
    shifts. Lower bounds are for all placements and all realizations
    even in the larger signed grammar of `Net.Realizes`. -/
theorem exponential :
    ∃ C R : Nat, ∀ m, 2 ≤ m →
      guardOdd.natAbs < 2^(C+3*m) ∧
      (∀ i : Assignment.Slot m, (request i.val).natAbs < 2^(C+3*m)) ∧
      (∃ N : Net m, Build.Physical N ∧ N.Realizes ∧ Build.Bounded N (R+Build.level m)) ∧
      (∀ i : Assignment.Slot m, AtDepth 6 (request i.val) ∧
        ∀ d, AtDepth d (request i.val) → 6 ≤ d) ∧
      (∀ N : Net m, N.Realizes →
        (∀ w, (N.X m).natAbs < 2^w → 2^m ≤ 3*(max w 12800000002+12800000002)+4) ∧
        (∀ k, N.LocalLimit k → 2^m ≤ 3*(max (3*(k+1)+1) 12800000002+12800000002)+4)) := by
  obtain ⟨C,h⟩ := main
  obtain ⟨R,f⟩ := Build.upper
  refine ⟨C,R,fun m hm => ?_⟩
  obtain ⟨p,q,_,d,u⟩ := h m hm
  exact ⟨p,q,f m,d,u⟩

#print axioms exponential
end Fixed.Probes
