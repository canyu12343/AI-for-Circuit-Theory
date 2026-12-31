import USSplit
namespace Safe.US
open Gap Safe.Dual Safe.Seven
variable {w p r s u n : Nat} {M J H a B C d b c η f q g x y z : Int}

namespace Split
variable (v : Split w M J H a B C d b c η p r s u f)
include v

theorem amp : s≤p+w := by
  have lower := up (Nat.le_of_lt v.toScene.first)
  rw [←v.base] at lower
  have t := Int.mul_le_mul_of_nonneg_left (by have:=v.sa.2.1;omega : a≤M-1)
    (Int.le_of_lt (positive p))
  rw [Int.mul_sub,Int.mul_one] at t
  have eq1 := v.eq1
  have eq3 := v.eq3
  have := (v.sb'.bounds v.sb).2
  have top := v.top
  have mid := v.mid
  have := v.big
  have s0 := Int.mul_le_mul_of_nonneg_left (by have:=v.sd.1;omega : 1≤d)
    (Int.le_of_lt (positive s))
  rw [Int.mul_one] at s0
  apply Classical.byContradiction
  intro gt
  have hi := up (show p+w+1≤s by omega)
  rw [Int.pow_succ,Int.pow_add,←v.base] at hi
  rcases v.sign with e|e <;> subst η <;> omega

theorem medium (su:u≤w) : J<M*M := by
  have t := Int.mul_le_mul_of_nonneg_left (by have:=v.sa.2.1;omega : a≤M-1)
    (Int.le_of_lt (positive u))
  rw [Int.mul_sub,Int.mul_one] at t
  have bound := up su
  rw [←v.base] at bound
  have b := Int.mul_le_mul_of_nonneg_right bound (show 0≤M-1 by have:=v.big;omega)
  rw [Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one] at b
  have := v.eqJ
  have := v.smallF
  omega

theorem smallQ (su:u≤w) (eq:2^u*q=b+η*f) : -2^(w-u+1)<q ∧ q<2^(w-u+1) := by
  apply pmul_abs (r:=u)
  rw [pow_prod (show u+(w-u+1)=w+1 by omega),Int.pow_succ,←v.base,eq]
  have := v.sb'.bounds v.sb
  have := v.smallF
  rcases v.sign with e|e <;> subst η <;> omega

theorem numer (su:u≤w) (hi : cost w<s)
    (eqD : 2^(s-u)*d=(2^r+η)*a+q) :
    ∃g:Int, 2^r*g=a+η*q ∧ 2^(s-p)*d=a+η*g := by
  have := v.first
  have := v.topShift
  have := v.hw
  unfold cost at hi
  let g:=η*(2^(s-p)*d-a)
  rw [show s-u=r+(s-p) by omega,Int.pow_add] at eqD
  refine ⟨g,?_⟩
  dsimp [g]
  rcases v.sign with e|e <;> subst η <;> grind

end Split
end Safe.US
