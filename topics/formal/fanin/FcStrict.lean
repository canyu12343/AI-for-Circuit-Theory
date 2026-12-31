import FcRate
namespace FanIn

theorem bernoulli (n h : Nat) :
    (n+1)^h*(n+1-h) ≤ (n+1)*n^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have edge : (n+1)*(n+1-(h+1)) ≤ (n+1-h)*n := by
      by_cases e : n+1 ≤ h+1
      · rw [Nat.sub_eq_zero_of_le e,Nat.mul_zero]; omega
      rw [show n+1-(h+1) = n-h by omega,show n+1-h=n-h+1 by omega]
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,Nat.mul_comm n]
      omega
    rw [Nat.pow_succ,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ edge) ?_
    rw [← Nat.mul_assoc,Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

theorem half (n h : Nat) (b : 2*h ≤ n+1) : (n+1)^h ≤ 2*n^h := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  have hh := Nat.mul_le_mul_right ((n+1)^h) (show n+1 ≤ 2*(n+1-h) by omega)
  rw [show 2*(n+1-h)*(n+1)^h=2*((n+1)^h*(n+1-h)) by ac_rfl] at hh
  rw [show (n+1)*(2*n^h)=2*((n+1)*n^h) by ac_rfl]
  exact Nat.le_trans hh (Nat.mul_le_mul_left _ (bernoulli n h))

theorem four (n : Nat) : (n+1)^n ≤ 4*n^n := by
  have le := Nat.mul_le_mul (half n (n/2) (by omega)) (half n (n-n/2) (by omega))
  rw [← Nat.pow_add,Nat.mul_mul_mul_comm,← Nat.pow_add,Nat.add_sub_of_le (Nat.div_le_self _ _)]
    at le
  exact le

end FanIn
