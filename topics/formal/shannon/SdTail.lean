import Std

/-! Pascal coefficients and upper binomial tails, with no library beyond Std. -/

namespace Shift.Depth

def bin : Nat → Nat → Nat
  | 0, j => if j = 0 then 1 else 0
  | _+1, 0 => 1
  | d+1, j+1 => bin d j + bin d (j+1)

/-- The number of bit strings of length d having at least j marked turns. -/
def tail : Nat → Nat → Nat
  | 0, j => if j = 0 then 1 else 0
  | d+1, j => tail d (j-1) + tail d j

@[simp] theorem bin_zero (d : Nat) : bin d 0 = 1 := by
  cases d <;> simp [bin]

@[simp] theorem bin_self (d : Nat) : bin d d = 1 := by
  have large : ∀ n k, n < k → bin n k = 0 := by
    intro n
    induction n with
    | zero => intro k h; simp [bin,show k ≠ 0 by omega]
    | succ n ih =>
      intro k h
      cases k with
      | zero => omega
      | succ k => rw [bin,ih k (by omega),ih (k+1) (by omega)]
  induction d with
  | zero => exact bin_zero _
  | succ d ih => rw [bin,ih,large _ _ (by omega)]

@[simp] theorem tail_zero (d : Nat) : tail d 0 = 2^d := by
  induction d with
  | zero => simp [tail]
  | succ d ih => simp [tail,ih,Nat.pow_succ,Nat.mul_two]

theorem tail_large {d j : Nat} (h : d < j) : tail d j = 0 := by
  induction d generalizing j with
  | zero => simp [tail,show j ≠ 0 by omega]
  | succ d ih => rw [tail,ih (j:=j-1) (by omega),ih (j:=j) (by omega)]

theorem tail_step (d j : Nat) : tail d j = bin d j + tail d (j+1) := by
  induction d generalizing j with
  | zero => simp [tail,bin]
  | succ d ih =>
    cases j with
    | zero =>
      have z := ih 0
      rw [bin_zero] at z
      rw [tail,bin_zero,tail]
      change tail d 0 + tail d 0 = 1 + (tail d 0 + tail d (0+1))
      omega
    | succ j =>
      rw [tail,tail,bin]
      change tail d j + tail d (j+1) = bin d j + bin d (j+1) + (tail d (j+1) + tail d (j+1+1))
      have a := ih j
      have b := ih (j+1)
      omega

theorem tail_mono {i j : Nat} (d : Nat) (h : i ≤ j) : tail d j ≤ tail d i := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans (show tail d (k+1) ≤ tail d k by
      rw [tail_step d k]; omega) ih

theorem tail_double (d j : Nat) : 2 * tail d j ≤ tail (d+1) j := by
  rw [tail]
  have h := tail_mono (i:=j-1) (j:=j) d (by omega)
  omega

theorem tail_block (d j n : Nat) :
    tail d j = ((List.range n).map (fun i => bin d (j+i))).sum + tail d (j+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    have hs := tail_step d (j+n)
    rw [← Nat.add_assoc j n 1]
    omega

theorem tail_eq_bin_sum (d j : Nat) :
    tail d j = ((List.range (d+1-j)).map (fun i => bin d (j+i))).sum := by
  have h := tail_block d j (d+1-j)
  rw [tail_large (d:=d) (j:=j+(d+1-j)) (by omega)] at h
  omega

end Shift.Depth
