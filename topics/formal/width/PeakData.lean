import SevenBase

namespace Safe.Peak
open Gap Safe.Dual Safe.Seven

def limit (w : Nat) : Int := 2^(2*w-7)*(31*2^(w-5)+4) - 2^w + 45

structure Stage (w : Nat) (M J H a B C d b c η : Int) (p r s : Nat) : Prop where
  hw : 14≤w
  base : M=2^w
  high : limit w<H
  mid : M≤J
  top : J<H
  oj : IsOdd J
  oh : IsOdd H
  sa : Small M a
  sb : Small M B
  sc : Small M C
  sd : Small M d
  pp : 1≤p
  pr : 1≤r
  ps : 1≤s
  sb' : Signed b B
  sc' : Signed c C
  sign : η=1 ∨ η= -1
  eq1 : H=2^p*a+b
  eq2 : H=2^r*J+c
  eq3 : H+η*J=2^s*d

def Classification :=
  ∀ {w : Nat} {M J H a B C d b c η : Int} {p r s : Nat},
    Stage w M J H a B C d b c η p r s →
    Single (b-c) ∨ Single (b+η*J) ∨
    (Gate a B J ∧ Gate B B C ∧ Gate a a d) ∨ Handles M J H a B C d


theorem mid_limit {w : Nat} (hw : 14≤w) : (2:Int)^(3*w-8) ≤ limit w := by
  unfold limit
  have lo := up (show w≤2*w-7 by omega)
  have e : (2:Int)^(3*w-8)=2^(2*w-7)*(16*2^(w-5)) := by
    rw [show 16*(2:Int)^(w-5)=2^(w-1) from pow_prod (m:=4) (by omega)]
    exact (pow_prod (by omega)).symm
  rw [e,Int.mul_add,Int.mul_left_comm (2^(2*w-7)) 16,
    Int.mul_left_comm (2^(2*w-7)) 31]
  have := Int.mul_pos (positive (2*w-7)) (positive (w-5))
  have := positive w
  omega

theorem square {w : Nat} {M H : Int} (hw : 14≤w) (base:M=2^w)
    (high:limit w<H) : M*M≤H := by
  rw [base,←Int.pow_add]
  exact Int.le_trans (up (by omega : w+w≤3*w-8)) (Int.le_of_lt
    (Int.lt_of_le_of_lt (mid_limit hw) high))

#print axioms square
end Safe.Peak
