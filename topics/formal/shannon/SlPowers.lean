import SlGrowth

namespace Shift.Count

theorem pow_factor {a k : Nat} (h : a ≤ 2^k) : 2*a ≤ 2^(k+1) := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ h

theorem budget_pow {w g k j : Nat} (hw : w+1 ≤ 2^k) (hg : g+1 ≤ 2^j) :
    budget (2*(w+1)) g ≤ 2^((k+j+3)*g+2*j+1) := by
  unfold budget
  have h := Nat.mul_le_mul hg
    (Nat.mul_le_mul (Nat.pow_le_pow_left (pow_factor (pow_factor hw)) g)
      (Nat.pow_le_pow_left (pow_factor hg) (g+1)))
  refine Nat.le_trans h ?_
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  apply Nat.le_of_eq
  congr 1
  omega

theorem wordBound_pow {w g k j : Nat} (hw : w+1 ≤ 2^k) (hg : g+1 ≤ 2^j) :
    wordBound w g ≤ 2^((k+j+3)*g+k+2*j+2) := by
  refine Nat.le_trans (Nat.mul_le_mul (budget_pow hw hg) (pow_factor hw)) ?_
  rw [← Nat.pow_add]
  apply Nat.le_of_eq
  congr 1
  omega

/-- The number of exceptional distinct words is at most 2^h.
    k describes the width alphabet, j the program reference alphabet. -/
theorem tally {w g k j h : Nat} (hw : w+1 ≤ 2^k) (hg : g+1 ≤ 2^j)
    (cut : (k+j+3)*g+k+2*j+2 ≤ h) {l : List Nat} (hl : l.Nodup)
    (easy : ∀ x ∈ l, x < 2^w ∧ Makes g x) :
    l.length ≤ 2^h := by
  exact Nat.le_trans (unrestricted hl easy)
    (Nat.le_trans (wordBound_pow hw hg)
      (Nat.pow_le_pow_right (by decide) cut))

theorem tally_capped {S g k j h : Nat} (hs : S+1 ≤ 2^k) (hg : g+1 ≤ 2^j)
    (cut : (k+j+3)*g+2*j+1 ≤ h) {l : List Nat} (hl : l.Nodup)
    (easy : ∀ x ∈ l, Under S g x) :
    l.length ≤ 2^h := by
  exact Nat.le_trans (cap_info hl easy)
    (Nat.le_trans (budget_pow hs hg)
      (Nat.pow_le_pow_right (by decide) cut))

end Shift.Count
