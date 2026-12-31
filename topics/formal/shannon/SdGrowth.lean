import SdMean

/-! An independent growth inequality. This also handles the range
where d can be so large that the path cutoff 2*d ≤ S would fail. -/

namespace Shift.Depth

variable {w S d D : Nat} {x : Int}

theorem signed_abs (s : Bool) (x : Int) : (signed s x).natAbs = x.natAbs := by
  cases s <;> simp [signed]

theorem Circuit.growth (c : Circuit S d x) : x.natAbs ≤ (2^S+1)^d := by
  induction c with
  | unit => exact Nat.pow_pos (Nat.succ_pos _)
  | zero => exact Nat.zero_le _
  | @gate d p r x y z sx sy _ _ cap eq left right =>
    have base := Int.natAbs_add_le (signed sx (2^p*x)) (signed sy y)
    rw [← eq,signed_abs,signed_abs,Int.natAbs_mul,Int.natAbs_mul,
      Int.natAbs_pow,Int.natAbs_pow] at base
    change 2^r*z.natAbs ≤ 2^p*x.natAbs + y.natAbs at base
    have h : z.natAbs ≤ 2^r*z.natAbs := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right z.natAbs (Nat.one_le_two_pow (n:=r))
    rw [Nat.pow_succ,Nat.mul_comm,Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans h (Nat.le_trans base (Nat.add_le_add
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) cap) left) right))

private theorem product_step (a d : Nat) :
    (a+1)*(a-(d+1)) ≤ (a-d)*a := by
  by_cases ge : a ≤ d
  · rw [Nat.sub_eq_zero_of_le (show a ≤ d+1 by omega),Nat.mul_zero]
    omega
  have e : a-d=a-(d+1)+1 := by omega
  rw [e,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,Nat.mul_comm a]
  omega

theorem weighted_growth (a d : Nat) :
    (a+1)^d*(a-d) ≤ a^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ (a+1) d,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (product_step a d))
    rw [← Nat.mul_assoc,Nat.pow_succ a (d+1)]
    exact Nat.mul_le_mul_right _ ih

theorem growth_extra_bit {a d : Nat} (pos : 0 < a) (hd : 2*d ≤ a) :
    (a+1)^d ≤ a^d*2 := by
  apply Nat.le_of_mul_le_mul_right _ pos
  have two := Nat.mul_le_mul_left ((a+1)^d) (show a ≤ (a-d)*2 by omega)
  apply Nat.le_trans two
  rw [← Nat.mul_assoc,Nat.mul_right_comm (a^d) 2 a,← Nat.pow_succ]
  exact Nat.mul_le_mul_right 2 (weighted_growth a d)

theorem Circuit.reach (c : Circuit S d x) (top : 2^(w-1) ≤ x) (hd : 2*d ≤ 2^S) :
    w ≤ d*S+2 := by
  have h := Nat.le_trans c.growth (growth_extra_bit (Nat.pow_pos (by decide)) hd)
  rw [← Nat.pow_mul,← Nat.pow_succ,Nat.mul_comm S d] at h
  have ca : ((2^(w-1):Nat):Int) = 2^(w-1) := Int.natCast_pow _ _
  have g : 2^(w-1) ≤ (2:Nat)^(d*S+1) := by omega
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp g
  omega

end Shift.Depth
