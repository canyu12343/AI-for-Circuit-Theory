import SlBalance
import SuReview

namespace Shift.Count

open Shift.Positive

theorem small_loss {k b w g : Nat} (hb : b ≤ k)
    (s : b*k*(2*g) ≤ (k+6)*w) : (b-6)*(2*g) ≤ w := by
  have h : (k+6)*(b-6) ≤ b*k := by
    by_cases h0 : b ≤ 6
    · rw [Nat.sub_eq_zero_of_le h0, Nat.mul_zero]
      omega
    rw [Nat.add_mul, Nat.mul_comm k, Nat.sub_mul, Nat.mul_sub]
    have h₁ := Nat.mul_le_mul_right k (by omega : 6 ≤ b)
    omega
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < k+6)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) s

/-- k is the binary logarithm of the width, rounded down. -/
def reserve (k : Nat) := 3*(k.log2+1)

theorem table_room {w k : Nat} (kw : k = w.log2) (hw : 0 < w)
    (h : reserve k < k) : 2^(k-reserve k)*k*k*k ≤ w := by
  have hk : k < 2^(k.log2+1) :=
    ((Nat.log2_eq_iff (by omega : k ≠ 0)).mp rfl).2
  have h₁ := Nat.le_of_lt hk
  have hd := Nat.pow_le_pow_left h₁ 3
  rw [← Nat.pow_mul, Nat.mul_comm (k.log2+1) 3] at hd
  have hu := Nat.mul_le_mul_left (2^(k-reserve k)) hd
  rw [← Nat.pow_add, show k-reserve k + 3*(k.log2+1) = k by unfold reserve at *; omega] at hu
  have hi : 2^k ≤ w := kw.symm ▸ Nat.log2_self_le (by omega : w ≠ 0)
  rw [show 2^(k-reserve k)*k*k*k = 2^(k-reserve k)*k^3 by
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]; ac_rfl]
  exact Nat.le_trans hu hi

theorem positive_rate {x w : Nat} (hw : x < 2^w) (odd : x%2 = 1)
    (start : reserve w.log2 < w.log2) :
    ∃ a : List Gate, Legal x a ∧ Has a x ∧
      (w.log2-reserve w.log2-6)*(2*a.length) ≤ w := by
  let k := w.log2
  let b := k-reserve k
  let q := 2^b
  let L := q*k
  let N := w/b+1
  let C := N/L+1
  have h : reserve k < k := start
  have hk : 2 ≤ k := by unfold reserve at h; omega
  have hb : 0 < b := by unfold b; omega
  have hq : 0 < q := Nat.pow_pos (by decide)
  have hl : 0 < L := Nat.mul_pos hq (by omega)
  have slots : x < 2^(b*N) :=
    Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt (Nat.lt_mul_div_succ w hb)))
  have windows : N ≤ C*L := by
    rw [Nat.mul_comm]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ N hl)
  obtain ⟨a,ok,has,pr⟩ := upper_slots odd hb hl slots windows
  have hw' : 0 < w := by
    cases w with
    | zero => simp at hw; omega
    | succ w => omega
  refine ⟨a,ok,has,small_loss (Nat.sub_le k _) ?_⟩
  apply bound_total (N := N) (C := C) hk (Nat.sub_le k _) hq (table_room rfl hw' h)
  · unfold N
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm b (_ / _)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  · change C*L ≤ N+L
    unfold C
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  · have hle := Nat.mul_le_mul_right C (Nat.sub_le q 1)
    change 2*(a.length+3) ≤ q+N+(q-1)*C+2*(q*k) at pr
    omega

end Shift.Count
