import SdGrowth

/-! A deterministic alternative for the corner where the benchmark
D is above S/2. It extends the finite lower result down to a cap
satisfying w ≤ S·2^(S-2), without any asymptotics. -/

namespace Shift.Depth

variable {w S D d : Nat} {x : Int}

theorem near_one (m : Nat) : m+1 ≤ tail (m+1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 1 ≤ tail (m+1) (m+1) := by simpa using tail_forced 0 (m+1)
    rw [tail,Nat.succ_sub_one]
    omega

theorem near_two (m : Nat) : (m+1)*(m+2) ≤ 2 * tail (m+2) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := near_one (m+1)
    change m+2 ≤ tail (m+2) (m+1) at e
    change (m+2)*(m+3) ≤ 2*tail (m+3) (m+1)
    rw [tail,Nat.succ_sub_one,
      show (m+2)*(m+3)=(m+1)*(m+2)+2*(m+2) by
        rw [← Nat.add_mul,Nat.mul_comm (m+1+2)]]
    omega

theorem near_three (m : Nat) : (m+1)*((m+2)*(m+3)) ≤ 6 * tail (m+3) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := near_two (m+1)
    change (m+2)*(m+3) ≤ 2*tail (m+3) (m+1) at e
    change (m+2)*((m+3)*(m+4)) ≤ 6*tail (m+4) (m+1)
    rw [tail,Nat.succ_sub_one,
      show (m+2)*((m+3)*(m+4))=(m+1)*((m+2)*(m+3))+3*((m+2)*(m+3)) by
        rw [← Nat.add_mul,← Nat.mul_assoc,Nat.mul_comm _ (m+4)]]
    omega

private theorem linexp {n : Nat} (h : 8 ≤ n) : 16*(n+1) ≤ 2^n := by
  induction h with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ];omega

theorem sqexp (high : 200 ≤ S) : S*S+2 ≤ 2^(S/4) := by
  have a := linexp (n:=S/8) (by omega)
  have b : S+1 ≤ 2^(S/8) := by omega
  have q := Nat.mul_le_mul b b
  rw [← Nat.pow_add,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at q
  have up := Nat.pow_le_pow_right (n:=2) (by decide) (show S/8+S/8 ≤ S/4 by omega)
  omega

theorem Benchmark.turn_bound (p : Benchmark w S D) (high : 200 ≤ S)
    (span : w ≤ 2^(S-2)*S) : 2*D ≤ 2^S := by
  have e := linexp (n:=S/8) (by omega)
  have g := Nat.pow_le_pow_right (n:=2) (by decide) (show S/8 ≤ S-2 by omega)
  have hw : w ≤ 2^(S+S) := by
    rw [Nat.pow_add]
    exact Nat.le_trans span (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_of_lt Nat.lt_two_pow_self))
  have hd := p.bound hw span
  have q : 2^(S-2)*4=2^S := by
    have e := Nat.pow_add 2 (S-2) 2
    rw [show S-2+2=S by omega] at e
    exact e.symm
  omega

private theorem wide_tail (high : 200 ≤ S) (large : S ≤ 4*(d+1)) :
    d*S+2 ≤ tail (d+2) (d-1) := by
  have g := near_three (d-1)
  rw [show d-1+1=d by omega,show d-1+2=d+1 by omega,
    show d-1+3=d+2 by omega] at g
  have p := Nat.mul_le_mul_left d large
  have q := Nat.mul_le_mul_left (d*(d+1)) (show 25 ≤ d+2 by omega)
  rw [Nat.mul_left_comm d 4] at p
  rw [Nat.mul_assoc d (d+1) (d+2)] at q
  have e := Nat.mul_le_mul_left d (show 1 ≤ d+1 by omega)
  rw [Nat.mul_one] at e
  omega

/-- Every w-bit magnitude has depth at least D-2 in this corner. -/
theorem Benchmark.outer (p : Benchmark w S D) (high : 200 ≤ S)
    (span : w ≤ 2^(S-2)*S) (large : S < 2*D)
    (top : 2^(w-1) ≤ x) (c : Circuit S d x) : D ≤ d+2 := by
  apply Nat.le_of_not_gt
  intro bad
  have ub := p.turn_bound high span
  have reach := c.reach top (by omega)
  have small : S ≤ 4*(d+1) := by
    apply Nat.le_of_not_gt
    intro ne
    have le := Nat.mul_le_mul_right S (show d ≤ S by omega)
    have l := sqexp high
    have bnd := p.bound (W:=S/4) (J:=d+1) (by omega) (by
      rw [Nat.add_mul,Nat.one_mul]
      omega)
    omega
  apply p.2 _ bad
  intro j
  by_cases hj : j < d
  · have q := tail_mono (d+2) (i:=j) (j:=d-1) (by omega)
    have r := wide_tail high small
    omega
  have q := Nat.mul_le_mul_right S (show d ≤ j by omega)
  by_cases e : j = d
  · subst j
    have u := near_two d
    have v := Nat.mul_le_mul_left (d+1) (show 4 ≤ d+2 by omega)
    omega
  have t := Nat.mul_le_mul_right S (show d+1 ≤ j by omega)
  rw [Nat.add_mul,Nat.one_mul] at t
  omega

end Shift.Depth
