import SlPrecision

namespace Shift.Count

/-- An integer-only form of simultaneous convergence. The scale is
    w/(2 floor(log2 w)), w=t+2. The same exception list works for all
    admissible hardware models. -/
structure Sharp (cost : Nat → Nat) (m t : Nat) : Prop where
  upper : ∀ x ∈ oddWords t,
    2*(t+2).log2*m*cost x ≤ (m+1)*(t+2)
  rare : (cheap t (cheapCut (t+2))).length * 2^(t+2).log2 ≤ (oddWords t).length
  lower : ∀ x ∈ oddWords t, x ∉ cheap t (cheapCut (t+2)) →
    (m-1)*(t+2) ≤ 2*(t+2).log2*m*cost x
  worst : ∃ x ∈ oddWords t, (m-1)*(t+2) ≤ 2*(t+2).log2*m*cost x
  mean :
    (m-1)*((t+2)*(oddWords t).length) ≤
      2*(t+2).log2*m*((oddWords t).map cost).sum ∧
    2*(t+2).log2*m*((oddWords t).map cost).sum ≤
      (m+1)*((t+2)*(oddWords t).length)

theorem lift_lower {u p k w c : Nat} (h : u*p ≤ k) (h' : w ≤ p*c) :
    u*w ≤ k*c := by
  refine Nat.le_trans (Nat.mul_le_mul_left u h') ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem lift_upper {u p k w c : Nat} (h : k ≤ u*p) (h' : p*c ≤ w) :
    k*c ≤ u*w := by
  refine Nat.le_trans (Nat.mul_le_mul_right c h) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h'

theorem sharp_law {cost : Nat → Nat} (model : Between cost)
    {m t : Nat} (big : precisionCut m ≤ (t+2).log2) :
    Sharp cost m t := by
  obtain ⟨hk,hr,hlo,hhi⟩ := den_scale big
  have low : ∀ x ∈ oddWords t, x ∉ cheap t (cheapCut (t+2)) →
      (m-1)*(t+2) ≤ 2*(t+2).log2*m*cost x := by
    intro x hx out
    have l := point_lower model hx out
    apply lift_lower hlo
    rw [Nat.add_mul,Nat.one_mul]
    omega
  refine ⟨fun _ hx => lift_upper hhi (point_upper model hx hr),
          tail_uniform t hk,low,?_,lift_lower hlo (mean_lower model hk),
          lift_upper hhi (mean_upper model hr)⟩
  obtain ⟨x,h1,h2,odd,no⟩ := worst_uniform t hk
  have h := odd_word.mpr ⟨h1,h2,odd⟩
  exact ⟨x,h,low x h (fun mem => no (cheap_spec.mp mem).2)⟩

/-- Quantified asymptotic with arbitrarily small inverse integer error,
    no hypotheses about how intermediate labels grow. -/
theorem limit_law {cost : Nat → Nat} (model : Between cost) :
    ∀ m : Nat, 0 < m → ∃ w₀ : Nat, ∀ t : Nat, w₀ ≤ t+2 → Sharp cost m t := by
  intro m _
  refine ⟨2^(precisionCut m),fun t hw => sharp_law model ?_⟩
  apply Nat.le_of_not_gt
  intro h
  exact Nat.not_lt_of_ge hw ((Nat.log2_lt (by omega : t+2 ≠ 0)).mp h)

theorem single_constant_law :
    ∀ m : Nat, 0 < m → ∃ w₀ : Nat, ∀ t : Nat, w₀ ≤ t+2 →
      Sharp optimum m t :=
  limit_law opt_between

end Shift.Count
