import FuGate

namespace Fixed.Build
open Ratios

/-- At odd indices the previous exponent is already positive. Thus the
    division by two in the alternating step never creates a fraction. -/
def adjust (i e : Nat) := if i%2=0 then e+1 else e-1

def level : Nat → Nat
  | 0 => 0
  | i+1 => level i + adjust i (level i)

def next (i : Nat) := adjust i (level i)

def xi (i : Nat) : Shift := ⟨decide (i=0),level i⟩

def eta (i : Nat) : Shift := ⟨decide (i=0),next i⟩

theorem add_level (i : Nat) : level (i+1)=level i+next i := rfl

theorem level_pos {i : Nat} (p : 0<i) : 0<level i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i=0
    · subst i; decide
    rw [add_level]
    have := ih (by omega)
    omega

theorem adjusted_even {i : Nat} (h : i%2=0) : next i=level i+1 := by
  simp [next,adjust,h]

theorem adjusted_odd {i : Nat} (h : i%2≠0) : level i=next i+1 := by
  have := level_pos (i:=i) (by omega)
  simp only [next,adjust,h,↓reduceIte]
  omega

theorem level_lt (i : Nat) : level i < 2^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [add_level,Nat.pow_succ]
    unfold next adjust
    split <;> omega

theorem next_le (i : Nat) : next i ≤ 2^i := by
  have := level_lt i
  unfold next adjust
  split <;> omega

theorem ratio_even {i : Nat} (h : i%2=0) : (eta i).weight=2*(xi i).weight := by
  simp only [Shift.weight,xi,eta,adjusted_even h,Int.pow_succ]
  by_cases e : i=0 <;> simp [e] <;> omega

theorem ratio_odd {i : Nat} (h : i%2≠0) : (xi i).weight=2*(eta i).weight := by
  simp only [Shift.weight,xi,eta]
  rw [adjusted_odd h,Int.pow_succ]
  have e : i≠0 := by omega
  simp [e]
  omega

theorem product (i : Nat) : (xi (i+1)).weight = -((xi i).weight*(eta i).weight) := by
  simp only [Shift.weight,xi,eta,add_level,Int.pow_add]
  by_cases e : i=0 <;> simp [e,Int.neg_mul,Int.mul_neg]

#print axioms product
#print axioms ratio_odd
#print axioms level_lt
end Fixed.Build
