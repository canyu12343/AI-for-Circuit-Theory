import Std

namespace Shift.Count

theorem pay_tables {q k b w : Nat}
    (hk : 2 ≤ k) (hb : b ≤ k)
    (hq : 1 ≤ q) (cube : q*k*k*k ≤ w) :
    b * (k+1) ≤ w ∧ b*k*q ≤ w ∧ b*k*(q*k) ≤ w ∧ b*(q*k) ≤ w := by
  have one : k*k*k ≤ w := by
    have h := Nat.mul_le_mul_right k
      (Nat.mul_le_mul_right k (Nat.mul_le_mul_right k hq))
    rw [Nat.one_mul] at h
    exact Nat.le_trans h cube
  have sq : k+1 ≤ k*k := by
    have h := Nat.mul_le_mul_right k hk
    omega
  have a : b*(k+1) ≤ w := by
    have h := Nat.mul_le_mul hb sq
    rw [Nat.mul_comm k (k*k)] at h
    exact Nat.le_trans h one
  have c : b*k*(q*k) ≤ w := by
    have h : b*k*(q*k) = q*k*b*k := by ac_rfl
    rw [h]
    exact Nat.le_trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_left (q*k) hb)) cube
  have d : b*k*q ≤ w := by
    have h : b*k*(q*k) = b*k*q*k := by ac_rfl
    rw [h] at c
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < k)) c
  exact ⟨a,d,c,by rw [show b*(q*k) = b*k*q by ac_rfl]; exact d⟩

theorem bound_total {q k b w N C g : Nat}
    (hk : 2 ≤ k) (hb : b ≤ k) (hq : 1 ≤ q) (cube : q*k*k*k ≤ w)
    (hN : b*N ≤ w+b) (hC : C*(q*k) ≤ N+q*k)
    (price : 2*g ≤ q + N + q*C + 2*(q*k)) :
    b*k*(2*g) ≤ (k+6)*w := by
  obtain ⟨a,d,c,r⟩ := pay_tables hk hb hq cube
  have h₁ := Nat.mul_le_mul_left k hN
  have h₂ := Nat.mul_le_mul_left b hC
  have h₃ := Nat.mul_le_mul_left (b*k) price
  rw [Nat.mul_add,show k*(b*N) = b*k*N by ac_rfl,
      Nat.mul_comm k b] at h₁
  rw [Nat.mul_add,show b*(C*(q*k)) = b*k*(q*C) by ac_rfl] at h₂
  simp only [Nat.mul_add] at h₃
  rw [show b*k*(2*(q*k)) = 2*(b*k*(q*k)) by ac_rfl] at h₃
  rw [Nat.mul_add,Nat.mul_one] at a
  rw [Nat.add_mul]
  omega

end Shift.Count
