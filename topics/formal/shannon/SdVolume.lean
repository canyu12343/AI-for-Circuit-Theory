import SdNonadjacent

/-! A finite estimate on the number of signed low-weight words.
All entropy comparisons below use only integer arithmetic. -/

namespace Shift.Depth

private theorem at_zero (h : Nat) :
    ways h 0 * (2^h * 3^0) ≤ 3^h * 8^0 := by
  simp [ways,zero_cover]
  exact Nat.pow_le_pow_left (by decide) h

private theorem at_small (h n : Nat) (small : h ≤ 1) :
    ways h n * (2^h * 3^n) ≤ 3^h * 8^n := by
  cases h with
  | zero =>
    simp [ways,cover]
    exact Nat.pow_le_pow_left (by decide) n
  | succ h =>
    have z : h = 0 := by omega
    subst h
    cases n with
    | zero => exact at_zero _
    | succ n =>
      have le := Nat.pow_le_pow_left (show 3 ≤ 8 by decide) n
      have e : ways 1 (n+1) = 2 := by simp [ways,cover]
      rw [e,Nat.pow_succ 3 n,Nat.pow_succ 8 n,Nat.pow_one,Nat.pow_one]
      omega

theorem ways_bound (h n : Nat) :
    ways h n * (2^h * 3^n) ≤ 3^h * 8^n := by
  cases h with
  | zero => exact at_small _ _ (by omega)
  | succ h =>
    cases h with
    | zero => exact at_small _ _ (by omega)
    | succ h =>
      cases n with
      | zero => exact at_zero _
      | succ n =>
        have p := ways_bound (h+1) (n+1)
        have q := ways_bound h n
        rw [ways_step,Nat.add_mul]
        have x : ways (h+1) (n+1) * (2^(h+2) * 3^(n+1)) =
            2 * (ways (h+1) (n+1) * (2^(h+1) * 3^(n+1))) := by
          rw [Nat.pow_succ 2 (h+1)]
          ac_rfl
        have y : 2 * ways h n * (2^(h+2) * 3^(n+1)) =
            24 * (ways h n * (2^h * 3^n)) := by
          rw [Nat.pow_succ 2 (h+1),Nat.pow_succ 2 h,Nat.pow_succ 3 n,
            show (24:Nat)=2*2*2*3 by decide]
          ac_rfl
        rw [x,y]
        apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 p) (Nat.mul_le_mul_left 24 q))
        have a : 3^(h+1) * 8^(n+1) = 24 * (3^h * 8^n) := by
          rw [Nat.pow_succ 3 h,Nat.pow_succ 8 n,show (24:Nat) = 3*8 by decide]
          ac_rfl
        have b : 3^(h+2) * 8^(n+1) = 3*(3^(h+1)*8^(n+1)) := by
          rw [Nat.pow_succ 3 (h+1)]
          ac_rfl
        rw [b,a]
        omega
termination_by h

theorem ways_reduced {h n : Nat} (hn : n ≤ h) :
    ways h n * 2^h ≤ 3^(h-n) * 2^(3*n) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 3 by decide) (n:=n))
  rw [Nat.mul_assoc (ways h n),Nat.mul_right_comm (3^(h-n)),← Nat.pow_add,
    show h-n+n=h by omega,Nat.pow_mul 2 3 n]
  exact ways_bound _ _

theorem ways_small {h n : Nat} (big : 100 ≤ h) (few : 4*n ≤ h+4) :
    ways h n ≤ 2^(h-h/32) := by
  have wh := ways_reduced (show n ≤ h by omega)
  have g := Nat.pow_le_pow_left wh 5
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul 2 h 5,← Nat.pow_mul 3 (h-n) 5,
      ← Nat.pow_mul 2 (3*n) 5,Nat.mul_comm (h-n) 5,Nat.pow_mul 3 5 (h-n)] at g
  have b := Nat.pow_le_pow_left (show 3^5 ≤ 2^8 by decide) (h-n)
  have r := Nat.le_trans g (Nat.mul_le_mul_right _ b)
  rw [← Nat.pow_mul,← Nat.pow_add] at r
  have cut : 8*(h-n)+3*n*5 ≤ (h-h/32)*5 + h*5 := by omega
  have s := Nat.le_trans r (Nat.pow_le_pow_right (n:=2) (by decide) cut)
  rw [Nat.pow_add,Nat.pow_mul 2 (h-h/32) 5] at s
  have p := Nat.le_of_mul_le_mul_right s (Nat.pow_pos (by decide))
  apply Nat.le_of_not_gt
  intro t
  exact (Nat.not_lt_of_ge p) (Nat.pow_lt_pow_left t (by decide))

end Shift.Depth
