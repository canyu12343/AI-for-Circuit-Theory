import FgMod
namespace Fixed.Low.Chunk
open Ratios

variable {l r : List Chunk} {i : Axis} {a b : Chunk} {d : Nat}

theorem tokenBound (c : Option Axis) : (token c).natAbs ≤ 2^106 := by
  cases c with
  | none => decide
  | some j => rcases tri j with rfl|rfl|rfl <;> decide

theorem little (h : ∀ a ∈ l, a.height ≤ d) :
    (total l).natAbs ≤ l.length * 2^(d+106) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp h
    have f : a.val.natAbs ≤ 2^(d+106) := by
      rw [val,Int.natAbs_mul,Shift.eval_abs,Nat.pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) p) (tokenBound _)
    rw [total_step,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*_)]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add f (ih q))

theorem large (h : ∀ a ∈ r, d ≤ a.height) : (2:Int)^d ∣ total r := by
  induction r with
  | nil => simp [total]
  | cons a r ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp h
    have u : (2:Int)^d ∣ a.s.weight := by
      rw [←Int.natAbs_dvd_natAbs,Shift.eval_abs,Int.natAbs_pow]
      exact Nat.pow_dvd_pow 2 p
    rw [total_step]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left u) (ih q)

theorem wall (short : l.length ≤ 9)
    (low : ∀ a ∈ l, a.height ≤ d) (high : ∀ a ∈ r, d+110 ≤ a.height)
    (e : total l+total r=0) : total l=0 ∧ total r=0 := by
  have u := large high
  have h : total r= -total l := by omega
  rw [h,Int.dvd_neg,←Int.natAbs_dvd_natAbs,Int.natAbs_pow] at u
  have b : (total l).natAbs < 2^(d+110) := by
    apply Nat.lt_of_le_of_lt (little low)
    rw [show d+110=d+106+4 by omega,Nat.pow_add 2 (d+106) 4,Nat.mul_comm l.length]
    have sl : l.length<2^4 := Nat.lt_of_le_of_lt short (by decide)
    exact Nat.mul_lt_mul_of_pos_left sl (Nat.two_pow_pos (d+106))
  have g : total l=0 := by
    apply Classical.byContradiction
    intro bad
    exact (Nat.not_le_of_lt b) (Nat.le_of_dvd (Int.natAbs_pos.mpr bad) u)
  exact ⟨g,by omega⟩

theorem group {s : List Chunk} (p : (l++r).Perm s) (i : Axis) :
    total l + total r = total s ∧ count i l + count i r = count i s := by
  suffices aux : ∀ a b : List Chunk, a.Perm b → total a=total b ∧ count i a = count i b by
    simpa only [total,count,List.map_append,List.sum_append] using aux _ _ p
  intro x y h
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons x _ ih => rw [total_step,total_step,count_step,count_step];omega
  | swap x y l => simp only [total_step,count_step];omega
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.trans jh.2⟩

end Fixed.Low.Chunk
