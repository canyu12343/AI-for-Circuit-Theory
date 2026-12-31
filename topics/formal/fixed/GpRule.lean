import GpPanel
import FuShifts

namespace Fixed.Tri
open Build

/-- A physical realization with an explicit nonnegative left shift and
    zero right shift. Either of the two input orders may be chosen. -/
structure AtShift (p : Nat) (a b v : Int) : Prop where
  real : RealGate a b v
  law : EqAt p 0 a b v ∨ EqAt p 0 b a v

def ShiftCap (w : Nat) (a b v : Int) : Prop :=
  ∃ p : Nat, p≤w ∧ AtShift p a b v

theorem ShiftCap.limited {w : Nat} {a b v : Int} (h : ShiftCap w a b v) :
    Build.Limited w a b v := by
  obtain ⟨p,g,x⟩ := h
  exact ⟨p,0,g,Nat.zero_le _,x.law⟩

namespace Provide

variable {a b v : Int} {p w : Nat}

theorem cap (e : AtShift p a b v) (h : p≤w) : ShiftCap w a b v :=
  ⟨p,h,e⟩

theorem leftOp (ha : Odd a) (hb : Odd b) (hv : Odd v)
    (eq : EqAt p 0 a b v) : AtShift p a b v :=
  ⟨⟨ha,hb,hv,.inl ⟨p,0,eq⟩⟩,.inl eq⟩

theorem rightOp (ha : Odd a) (hb : Odd b) (hv : Odd v)
    (eq : EqAt p 0 b a v) : AtShift p a b v :=
  ⟨⟨ha,hb,hv,.inr ⟨p,0,eq⟩⟩,.inr eq⟩

theorem root {n : Nat} (h : 0<n) : AtShift n 1 1 (F n) :=
  ⟨first h,.inl (.inl (by rw [F,Int.pow_zero,Int.one_mul,Int.mul_one,Int.add_comm]))⟩

theorem join {n : Nat} (ha : Odd a) (hb : Odd b) (h : 0<n) :
    AtShift n a b (a+2^n*b) :=
  ⟨joined ha hb h,.inr (.inl (by rw [Int.pow_zero,Int.one_mul,Int.add_comm]))⟩

end Provide
end Fixed.Tri
