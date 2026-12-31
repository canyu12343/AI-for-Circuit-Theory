import SlOdd

namespace Shift.Count

def cheapCut (w : Nat) := w/(2*w.log2+6)

/-- The elementary growth estimate used to absorb the terminal and
    initial-reference terms in the counting bound. -/
theorem room (k : Nat) (hk : 12 ≤ k) :
    (2*k+6)*(4*k+7) ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 11
    · subst k; decide
    specialize ih (by omega)
    rw [Nat.pow_succ]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    have h₁ : 3*(2*(k+1)+6) ≤ 4*(2*k+6) := by omega
    have h₂ : 3*(4*(k+1)+7) ≤ 4*(4*k+7) := by omega
    have h := Nat.mul_le_mul h₁ h₂
    rw [Nat.mul_mul_mul_comm 3, Nat.mul_mul_mul_comm 4] at h
    omega

theorem tail_numbers {w k : Nat} (hk : k = w.log2) (hw : 12 ≤ k) (hw0 : w ≠ 0) :
    w+1 ≤ 2^(k+1) ∧ cheapCut w + 1 ≤ 2^(k+1) ∧
    ((k+1)+(k+1)+3)*cheapCut w+(k+1)+2*(k+1)+2+k+2 ≤ w := by
  have p := (Nat.log2_eq_iff hw0).mp hk.symm
  have h1 : 4*k+7 ≤ w/(2*k+6) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact Nat.le_trans (room k hw) p.1
  have h2 := Nat.div_mul_le_self w (2*k+6)
  have h3 := Nat.div_le_self w (2*k+6)
  unfold cheapCut
  rw [← hk,show k+1+(k+1)+3 = 2*k+5 by omega]
  rw [Nat.mul_comm, Nat.add_mul] at h2
  simp only [Nat.add_mul]
  omega

theorem tail_uniform (t : Nat) (h : 12 ≤ (t+2).log2) :
    (cheap t (cheapCut (t+2))).length * 2^(t+2).log2 ≤ (oddWords t).length := by
  obtain ⟨hw,hg,hcut⟩ := tail_numbers rfl h (by omega)
  exact lower_tail hw hg (by omega)

theorem worst_uniform (t : Nat) (h : 12 ≤ (t+2).log2) :
    ∃ x : Nat, 2^(t+1) ≤ x ∧ x < 2^(t+2) ∧ x%2 = 1 ∧ ¬Makes (cheapCut (t+2)) x := by
  obtain ⟨hw,hg,hcut⟩ := tail_numbers rfl h (by omega)
  exact some_hard hw hg (by omega)

end Shift.Count
