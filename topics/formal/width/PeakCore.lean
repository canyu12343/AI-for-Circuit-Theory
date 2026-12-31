import PeakNine
import PeakGraphBound
namespace Safe.Peak
open Gap Safe.Dual Safe.Seven

theorem polynomial {w : Nat} (hw : 14≤w) :
    limit w=31*2^(3*w-12)+2^(2*w-5)-2^w+45 := by
  unfold limit
  rw [Int.mul_add,Int.mul_left_comm (2^(2*w-7)) 31,
    pow_prod (show 2*w-7+(w-5)=3*w-12 by omega),
    show (2:Int)^(2*w-7)*4=2^(2*w-5) from pow_prod (m:=2*w-7) (n:=2) (show 2*w-7+2=2*w-5 by omega)]

theorem narrower {w : Nat} (hw : 14≤w) : limit w<2^(3*w-7) := by
  rw [polynomial hw,show (2:Int)^(3*w-7)=32*2^(3*w-12)
    from (pow_prod (m:=5) (by omega)).symm]
  have := up (show 2*w-5≤3*w-12 by omega)
  have := up hw
  omega

theorem from_coarse (classify : Seven.Classification) : Classification :=
  reduction classify nine_checked

#print axioms polynomial
#print axioms narrower
#print axioms from_coarse
end Safe.Peak
