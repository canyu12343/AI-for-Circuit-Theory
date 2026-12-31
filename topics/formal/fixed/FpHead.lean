import FpVars

namespace Fixed.Low.Emit
open Ratios Probes Build

/-- A test derives l from two operands, then l + q w = 2^f A.
    A scaled copy of D is inserted on the w side of the final sum. -/
structure Plan (u v w : Int) where
  l : Int
  q : Shift
  f : Nat
  head : Gate u v l
  nz : l ≠ 0
  identity : l+q.weight*w=2^f*A
  sep : ∀ s : Nat, 2^s*(q.weight*w)+2^f*mark ≠ 0

theorem plus_sep {w p : Int} (hw : 0<w) (hp : 0<p) (s f : Nat) :
    2^s*(p*w)+2^f*mark ≠ 0 :=
  Int.ne_of_gt (Int.add_pos (Int.mul_pos (Int.pow_pos (by decide)) (Int.mul_pos hp hw))
    (Int.mul_pos (Int.pow_pos (by decide)) mark_odd.pos))

theorem minus_sep (s f : Nat) : 2^s*(-1*W)+2^f*mark ≠ 0 := by
  rw [Int.neg_mul,Int.one_mul,Int.mul_neg]
  exact fun h => mark_ne s f (by omega)

theorem power_A (j : Nat) : 2^(j+1)*A = 2^j*A+2^j*A := by
  rw [Int.pow_succ,Int.mul_comm (2^j),Int.mul_assoc]
  omega

def l1 (i : Nat) := if i%2=0 then t*x i+y i else x i+t*y i
def f1 (i : Nat) := if i%2=0 then inc i+1 else amp i+1

theorem l1_plus (i : Nat) : 0<l1 i := by
  have pt : 0<t := Int.pow_pos (by decide)
  unfold l1
  split
  · exact Int.add_pos (Int.mul_pos pt (x_pos i)) (y_pos i)
  exact Int.add_pos (x_pos i) (Int.mul_pos pt (y_pos i))

private theorem even_sum (x y z : Int) : x+y+(x+z)+ -(y+z)=x+x := by omega
private theorem odd_sum (x y z : Int) : x+z+(x+y)+ -(y+z)=x+x := by omega

set_option exponentiation.threshold 65536 in
theorem l1_eq (i : Nat) : l1 i+ -1*W = 2^f1 i*A := by
  by_cases h : i%2=0
  · simp only [l1,f1,h,↓reduceIte,power_A,x,y,b,c,W,Int.mul_add,Int.neg_mul,
      Int.one_mul,←Int.mul_assoc t (mulX i),←even h]
    change mulY i*A + t*B + (mulY i*A+C) + -(t*B+C) = mulY i*A+mulY i*A
    exact even_sum (mulY i*A) (t*B) C
  simp only [l1,f1,h,↓reduceIte,power_A,x,y,b,c,W,Int.mul_add,Int.neg_mul,
    Int.one_mul,←Int.mul_assoc t (mulY i),←odd h]
  change mulX i*A+C+(mulX i*A+t*B)+ -(t*B+C)=mulX i*A+mulX i*A
  exact odd_sum (mulX i*A) (t*B) C

def first (i : Nat) : Plan (x i) (y i) W where
  l := l1 i
  q := Shift.one.neg
  f := f1 i
  head := by
    unfold l1
    split
    · exact binary_form _ _ _
    rw [Int.add_comm]
    exact gate_swap (binary_form _ _ _)
  nz := Int.ne_of_gt (l1_plus i)
  identity := l1_eq i
  sep := fun s => minus_sep s _

def second (i : Nat) : Plan (y i) (z i) (pair (link i)) where
  l := y i-z i
  q := ⟨true,inc i⟩
  f := inc i+1
  head := ⟨Shift.one,Shift.one.neg,Shift.one,by simp [Int.sub_eq_add_neg]⟩
  nz := by
    intro zero
    unfold y z at zero
    have eq : mulY i*A=mulY i*b i := by omega
    have u : 0<mulY i := Int.pow_pos (by decide)
    exact side_ne i (Int.eq_of_mul_eq_mul_left (Int.ne_of_gt u) eq)
  identity := by
    rw [power_A,as_link,Int.mul_add,y,z]
    change mulY i*A+c i-(mulY i*b i+c i)+(mulY i*A+mulY i*b i)=mulY i*A+mulY i*A
    omega
  sep := fun s => plus_sep (pair_odd _).pos
    (show 0 < (2:Int)^inc i from Int.pow_pos (by decide)) s _

theorem l3_eq (i : Nat) : mulY i*x i-z i = mulX (i+1)*A-c i := by
  rw [x,z,Int.mul_add,step,Int.mul_assoc]
  omega

def third (i : Nat) : Plan (x i) (z i) (x (i+1)) where
  l := mulY i*x i-z i
  q := Shift.one
  f := amp (i+1)+1
  head := by
    refine ⟨⟨true,inc i⟩,Shift.one.neg,Shift.one,?_⟩
    rw [Shift.changeSign,Shift.value_one,Int.neg_mul,Int.one_mul,Int.one_mul,
      Int.sub_eq_add_neg]
    rfl
  nz := by
    rw [l3_eq]
    exact fun h => other_ne i (amp (i+1)) (Int.eq_of_sub_eq_zero h)
  identity := by
    rw [power_A,l3_eq,Shift.value_one,Int.one_mul,x,b_next]
    change mulX (i+1)*A-c i+(mulX (i+1)*A+c i) = mulX (i+1)*A+mulX (i+1)*A
    omega
  sep := fun s => plus_sep (x_pos _) (show (0:Int)<1 by decide) s _

#print axioms first
#print axioms second
#print axioms third
end Fixed.Low.Emit
