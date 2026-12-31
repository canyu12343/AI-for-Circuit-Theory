import FgSupport
namespace Fixed.Low
open Ratios

theorem tri : ∀ i : Axis, i=0 ∨ i=1 ∨ i=2 := by decide

theorem board_size : ∀ j, (board j).length=16 := by decide

theorem board_far (j : Axis) : Far (board j) := by
  unfold Far
  rcases tri j with rfl|rfl|rfl <;> decide

theorem board_small (j : Axis) : ∀ v ∈ board j, v < 33000 := by
  rcases tri j with rfl|rfl|rfl <;> decide

def places (j : Axis) : Axis → Nat :=
  if j=0 then fun a => if a=0 then 0 else 100
  else if j=1 then fun a => if a=0 then 0 else 200
  else fun a => if a=1 then 32668 else 0

def dPlace (j : Axis) : Nat :=
  if j=0 then 231 else if j=1 then 275 else 239

def miss (j : Axis) : Axis := if j=0 then 2 else if j=1 then 1 else 0

def hue (i j : Axis) : Axis :=
  if i=0 then (if j=1 then 0 else 1)
  else if i=1 then (if j=0 then 0 else 2)
  else if j=0 then 1 else 2

def inDiff (i : Axis) (d : Nat) :=
  ∃ a ∈ board i, ∃ b ∈ board i, a<b ∧ b=a+d

theorem locate_digit (i c : Axis) : ∀ a ∈ board i, ∀ b ∈ board i,
    b=a+small c → a=places i c := by
  rcases tri i with rfl|rfl|rfl <;> rcases tri c with rfl|rfl|rfl <;> decide

theorem locate_tag (i : Axis) : ∀ a ∈ board i, ∀ b ∈ board i,
    b=a+105 → a=dPlace i := by
  rcases tri i with rfl|rfl|rfl <;> decide

theorem small_range : ∀ c, 0<small c ∧ small c ≤ 35 := by decide

theorem ask_eq (i : Nat) : ask i = binary [0,105,40000+i,40000+i+15] := by
  rw [ask,mark,unit,show small 0=15 by rfl]
  rw [Int.mul_add,Int.mul_one,←Int.pow_add]
  simp only [binary_cons,binary_nil,Int.add_zero,Int.pow_zero,Int.add_assoc]

theorem ask_far (i : Nat) : Far [0,105,40000+i,40000+i+15] := by
  simp [Far]
  all_goals omega

theorem cal_inj {i j : Axis} (h : calTarget i=calTarget j) : i=j := by
  have q : (board i).Perm (board j) := by
    have w := Single.rigid_two (board_far j) ((colored_sum _).trans h)
      (show (colored (board i)).length≤(board j).length by simp [colored,board_size])
    simpa [colored,Function.comp_def] using w.map Prod.snd
  have f : ∀ i j, board i ⊆ board j → i=j := by
    change ∀ i j, (∀ a ∈ board i, a∈board j) → i=j
    decide
  exact f _ _ q.subset

end Fixed.Low
