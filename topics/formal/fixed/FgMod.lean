import FgGuide
namespace Fixed.Low
open Ratios

def modulus (i : Axis) : Int :=
  if i=0 then 129 else if i=1 then 33 else 9

def token : Option Axis → Int
  | none => mark
  | some i => unit i

theorem mask : ∀ i c, (modulus i ∣ token c ↔ c≠some i) := by
  intro i c
  cases c with
  | none => rcases tri i with rfl|rfl|rfl <;> decide
  | some c => rcases tri i with rfl|rfl|rfl <;> rcases tri c with rfl|rfl|rfl <;> decide

theorem half {n : Int} (i : Axis) (h : modulus i ∣ 2*n) : modulus i ∣ n := by
  rcases tri i with rfl|rfl|rfl
  · change (129:Int) ∣ 2*n at h
    change (129:Int) ∣ n
    omega
  · change (33:Int) ∣ 2*n at h
    change (33:Int) ∣ n
    omega
  · change (9:Int) ∣ 2*n at h
    change (9:Int) ∣ n
    omega

structure Chunk where
  letter : Option Axis
  s : Shift

namespace Chunk
def val (a : Chunk) := a.s.weight*token a.letter
def height (a : Chunk) := a.s.n
def hit (i : Axis) (a : Chunk) : Nat := if a.letter=some i then 1 else 0
def total (l : List Chunk) := (l.map val).sum
def count (i : Axis) (l : List Chunk) := (l.map (hit i)).sum

theorem strips (i : Axis) (n : Nat) (x : Int) (h : modulus i ∣ 2^n*x) :
    modulus i ∣ x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc] at h
    exact ih (half i h)

theorem masked (i : Axis) (a : Chunk) : modulus i ∣ a.val ↔ a.letter≠some i := by
  rw [←mask]
  unfold val
  constructor
  · intro h
    unfold Shift.weight at h
    split at h
    · exact strips i _ _ h
    rw [Int.neg_mul,Int.dvd_neg] at h
    exact strips i _ _ h
  exact fun h => Int.dvd_mul_of_dvd_right h

theorem total_step (x : Chunk) (l : List Chunk) :
    total (x::l)=x.val+total l := by simp [total]

theorem count_step (i : Axis) (x : Chunk) (l : List Chunk) :
    count i (x::l)=hit i x+count i l := by simp [count]

theorem vanish0 (i : Axis) {l : List Chunk} (h : count i l=0) :
    modulus i ∣ total l := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [count_step,hit] at h
    rw [total_step]
    split at h
    · omega
    · rename_i e
      exact Int.dvd_add ((masked i a).mpr e) (ih (by omega))

theorem vanish1 (i : Axis) {l : List Chunk} (h : count i l=1) :
    ¬modulus i ∣ total l := by
  induction l with
  | nil => simp [count] at h
  | cons a l ih =>
    rw [count_step,hit] at h
    rw [total_step]
    intro u
    split at h
    · rename_i e
      have f := Int.dvd_sub u (vanish0 i (l:=l) (by omega))
      rw [Int.add_sub_cancel] at f
      exact ((masked i a).mp f) e
    · rename_i e
      have f := Int.dvd_sub u ((masked i a).mpr e)
      rw [Int.add_comm,Int.add_sub_cancel] at f
      exact ih (by omega) f

theorem no_single {l : List Chunk} (v : total l=0) (i : Axis) : count i l ≠ 1 :=
  fun h => vanish1 i h (by rw [v];exact Int.dvd_zero _)

theorem present {a : Chunk} {l : List Chunk} {i : Axis}
    (m : a ∈ l) (e : a.letter=some i) : 0<count i l := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [count_step]
    rcases List.mem_cons.mp m with rfl|u
    · simp [hit,e];omega
    · have := ih u;omega

end Chunk
end Fixed.Low
