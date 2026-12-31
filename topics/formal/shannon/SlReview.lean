import SlSharp

namespace Shift.Count

/-- The fraction of exceptions and relative error can both be required
    to fall below any prescribed positive inverse-integer tolerance. -/
theorem simultaneous {m : Nat} (_hm : 0 < m) :
    ∃ w₀, ∀ t, w₀ ≤ t+2 →
      ∃ E : List Nat, E.Nodup ∧ E ⊆ oddWords t ∧ E.length*m < (oddWords t).length ∧
        ∀ cost, Between cost → Sharp cost m t ∧
          ∀ x ∈ oddWords t, x ∉ E →
            (m-1)*(t+2) ≤ 2*(t+2).log2*m*cost x := by
  refine ⟨2^(precisionCut m),fun t hw => ?_⟩
  have big : precisionCut m ≤ (t+2).log2 := by
    apply Nat.le_of_not_gt
    intro h
    exact Nat.not_lt_of_ge hw ((Nat.log2_lt (by omega : t+2 ≠ 0)).mp h)
  have h := sharp_law opt_between big
  let E := cheap t (cheapCut (t+2))
  have hE : E.Sublist (oddWords t) := List.filter_sublist
  refine ⟨E,(odd_clean t).sublist hE,hE.subset,?_,
    fun _ bc => ⟨sharp_law bc big,(sharp_law bc big).lower⟩⟩
  by_cases e : E.length = 0
  · rw [e,Nat.zero_mul,word_mass]
    exact Nat.pow_pos (by decide)
  have hm' := (log_ratio big).2.2
  have h' : m < 2^(t+2).log2 :=
    Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h' (by omega)) h.rare

end Shift.Count

#print axioms Shift.Count.unrestricted
#print axioms Shift.Count.cap_info
#print axioms Shift.Count.growth
#print axioms Shift.Count.positive_rate
#print axioms Shift.Count.opt_exact
#print axioms Shift.Count.simultaneous
#print axioms Shift.Count.limit_law
#print axioms Shift.Count.single_constant_law
