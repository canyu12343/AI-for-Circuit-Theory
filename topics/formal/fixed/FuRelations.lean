import FuCoeffs
import FaLabels

namespace Fixed.Build
open Ratios Four.Power

def leftLabel (i : Nat) : Label := if i%2=0 then .b else .c
def rightLabel (i : Nat) : Label := if i%2=0 then .c else .b
def pairLabel (i : Nat) : Label := if i%2=0 then .ab else .ac

theorem turn (i : Nat) : leftLabel (i+1)=rightLabel i := by
  unfold leftLabel rightLabel
  split <;> split <;> first | rfl | omega

theorem pairTotal (i : Nat) : (pairLabel i).total=Label.a.total+(leftLabel i).total := by
  unfold pairLabel leftLabel
  split <;> rfl

def rawX (i : Nat) := (xi i).weight*Label.a.total + (leftLabel i).total
def rawY (i : Nat) := (eta i).neg.weight*Label.a.total + (rightLabel i).total
def rawZ (i : Nat) := (eta i).weight*(leftLabel i).total + (rightLabel i).total

theorem initial : rawX 0 = Label.ab.total := by
  change 1*Label.a.total+Label.b.total = Label.a.total+Label.b.total
  rw [Int.one_mul]

theorem raw_gate (a : Shift) (x y : Int) : Gate x y (a.weight*x+y) :=
  ⟨a,Shift.one,Shift.one,by simp⟩

theorem makeRawX (i : Nat) :
    Gate Label.a.total (rightLabel i).total (rawX (i+1)) := by
  rw [rawX,turn]
  exact raw_gate _ _ _

theorem makeRawY (i : Nat) :
    Gate Label.a.total (rightLabel i).total (rawY i) := raw_gate _ _ _

theorem makeRawZ (i : Nat) :
    Gate (leftLabel i).total (rightLabel i).total (rawZ i) := raw_gate _ _ _

/-- The first test forms 2X+Y in even steps, X+2Y in odd ones. -/
theorem rawFirst (i : Nat) : Gate (rawX i) (rawY i) Label.bc.total := by
  by_cases h : i%2=0
  · refine ⟨⟨true,1⟩,Shift.one,Shift.one,?_⟩
    change 2*rawX i+1*rawY i=1*(2*Label.b.total+Label.c.total)
    simp only [rawX,rawY,leftLabel,rightLabel,h,↓reduceIte,Shift.changeSign,
      Int.one_mul,Int.mul_add,Int.neg_mul,ratio_even h,Int.mul_assoc]
    omega
  refine ⟨Shift.one,⟨true,1⟩,Shift.one,?_⟩
  change 1*rawX i+2*rawY i=1*(2*Label.b.total+Label.c.total)
  simp only [rawX,rawY,leftLabel,rightLabel,h,↓reduceIte,Shift.changeSign,
    Int.one_mul,Int.mul_add,Int.neg_mul,Int.mul_neg,ratio_odd h,Int.mul_assoc]
  omega

/-- Z-Y is an exact signed shift of the required A+b slot. -/
theorem rawSecond (i : Nat) : Gate (rawY i) (rawZ i) (pairLabel i).total := by
  refine ⟨Shift.one.neg,Shift.one,eta i,?_⟩
  simp only [rawY,rawZ,Shift.changeSign,Shift.value_one,pairTotal,Int.one_mul,
    Int.neg_mul,Int.mul_add]
  omega

/-- Z-ηX is the next X, even though X is not a parent of that variable. -/
theorem rawThird (i : Nat) : Gate (rawX i) (rawZ i) (rawX (i+1)) := by
  refine ⟨(eta i).neg,Shift.one,Shift.one,?_⟩
  simp only [rawX,rawZ,turn,Shift.changeSign,Shift.value_one,Int.one_mul,
    product,Int.neg_mul,Int.mul_add]
  rw [← Int.mul_assoc (eta i).weight (xi i).weight,
    Int.mul_comm (eta i).weight (xi i).weight]
  omega

#print axioms rawFirst
#print axioms rawSecond
#print axioms rawThird
end Fixed.Build
