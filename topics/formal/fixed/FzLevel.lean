import FuCoeffs

namespace Fixed.Build

/-- The exact coefficient in the exponential, with the rounding
    recorded by parity. -/
theorem level_eq (m : Nat) :
    (m%2=0 → 3*level m+1=2^m) ∧
    (m%2≠0 → 3*level m=2^m+1) := by
  induction m with
  | zero => simp [level]
  | succ m ih =>
    rw [add_level,Nat.pow_succ]
    by_cases e : m%2=0
    · have := ih.1 e
      rw [adjusted_even e]
      omega
    · have := ih.2 e
      rw [adjusted_odd e] at this
      have := adjusted_odd e
      omega

theorem level_mono {i m : Nat} (h : i ≤ m) : level i ≤ level m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [add_level];omega

theorem for_eta {i m : Nat} (h : i ≤ m) : next i ≤ level m+1 := by
  have := level_mono h
  unfold next adjust
  split <;> omega

theorem linear (m : Nat) : 3*m ≤ level m+12 := by
  have aux (i : Nat) : 9*i ≤ 2^i+30 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.pow_succ]
      by_cases a : 4 ≤ i
      · have := Nat.pow_le_pow_right (n:=2) (by decide) a
        omega
      have y : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases y with rfl|rfl|rfl|rfl <;> decide
  have := aux m
  have := level_eq m
  omega
end Fixed.Build
