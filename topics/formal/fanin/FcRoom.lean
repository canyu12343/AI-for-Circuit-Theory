import FcSlope
namespace FanIn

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


def cutoff (p : Nat) := (p+8)*(p+8)

theorem log_room {p w : Nat} (h : cutoff p ≤ w) :
    (p+8)*(w.log2+1) ≤ w := by
  unfold cutoff at h
  have hi := Nat.mul_le_mul (Nat.le_add_left 8 p) (Nat.le_add_left 8 p)
  have hl : 6 ≤ w.log2 := by
    apply Nat.le_of_not_gt
    intro e
    have := (Nat.log2_lt (by omega : w ≠ 0)).mp e
    have h64 : 2^6 = 64 := rfl
    omega
  have he := Nat.le_trans (square_room w.log2 hl) (Nat.log2_self_le (by omega : w ≠ 0))
  rcases Nat.le_total (p+8) (w.log2+1) with h'|h'
  · exact Nat.le_trans (Nat.mul_le_mul_right _ h') he
  · exact Nat.le_trans (Nat.mul_le_mul_left _ h') h

theorem table_room {w m k g : Nat} (hg : 3 ≤ g) (hw : 0 < w) (hm : g^w ≤ m)
    (hk : k+1+2*(w.log2+1) = w) :
    w*w*radix g k ≤ m ∧ w*w ≤ m := by
  have h := Nat.le_of_lt ((Nat.log2_eq_iff (by omega : w ≠ 0)).mp rfl).2
  have hh := Nat.le_trans h (Nat.pow_le_pow_left (by omega : 2 ≤ g) _)
  have h' := Nat.mul_le_mul (Nat.mul_le_mul hh hh) (radix_cap hg k)
  rw [← Nat.pow_add,← Nat.pow_add] at h'
  rw [show w.log2+1+(w.log2+1)+(k+1)=w by omega] at h'
  have hr := Nat.le_trans h' hm
  exact ⟨hr,Nat.le_trans (Nat.le_mul_of_pos_right _ (by
    have := radix_lower hg k; omega)) hr⟩

end FanIn
