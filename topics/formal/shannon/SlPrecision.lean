import SlMean

namespace Shift.Count

theorem square_room (j : Nat) (hj : 6 ≤ j) : (j+1)*(j+1) ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 5
    · subst j; decide
    specialize ih (by omega)
    rw [Nat.pow_succ]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    have h : 3*(j+1+1) ≤ 4*(j+1) := by omega
    have he := Nat.mul_le_mul h h
    rw [Nat.mul_mul_mul_comm 3, Nat.mul_mul_mul_comm 4] at he
    omega

def precisionCut (m : Nat) := (9*(m+1))*(9*(m+1))

theorem log_ratio {m k : Nat} (h : precisionCut m ≤ k) :
    12 ≤ k ∧ (m+1)*(reserve k+6) ≤ k ∧ 7*m ≤ k := by
  let p := 9*(m+1)
  change p*p ≤ k at h
  have hp : 9 ≤ p := by unfold p; omega
  have hp' := Nat.mul_le_mul hp hp
  have he : p ≤ k := by
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) h
  have hm : 7*m ≤ k := by unfold p at he; omega
  have h₆ : 6 ≤ k.log2 := by
    apply Nat.le_of_not_gt
    intro heq
    have he' := (Nat.log2_lt (by omega : k ≠ 0)).mp heq
    have he'' : 2^6 = 64 := rfl
    omega
  have hs := Nat.le_trans (square_room k.log2 h₆) (Nat.log2_self_le (by omega : k ≠ 0))
  have g : p*(k.log2+1) ≤ k := by
    rcases Nat.le_total p (k.log2+1) with h0|h0
    · exact Nat.le_trans (Nat.mul_le_mul_right _ h0) hs
    · exact Nat.le_trans (Nat.mul_le_mul_left _ h0) h
  refine ⟨by omega,?_,hm⟩
  have h0 : reserve k+6 ≤ 9*(k.log2+1) := by unfold reserve; omega
  refine Nat.le_trans (Nat.mul_le_mul_left _ h0) ?_
  rw [← Nat.mul_assoc,Nat.mul_comm (m+1)]
  exact g

theorem den_scale {m w : Nat} (h : precisionCut m ≤ w.log2) :
    12 ≤ w.log2 ∧ reserve w.log2 < w.log2 ∧
    (m-1)*(lowDen w+1) ≤ 2*w.log2*m ∧
    2*w.log2*m ≤ (m+1)*highDen w := by
  obtain ⟨hk,hr,hc⟩ := log_ratio h
  have hr' := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) hr
  refine ⟨hk,by omega,?_,?_⟩
  · unfold lowDen
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm m (2*w.log2)]
    omega
  · unfold highDen
    rw [show 2*w.log2*m = 2*(m*w.log2) by ac_rfl,
        show (m+1)*(2*(w.log2-reserve w.log2-6)) =
             2*((m+1)*(w.log2-reserve w.log2-6)) by ac_rfl]
    rw [Nat.sub_sub,Nat.mul_sub,Nat.add_mul m 1 w.log2,Nat.one_mul]
    omega

end Shift.Count
