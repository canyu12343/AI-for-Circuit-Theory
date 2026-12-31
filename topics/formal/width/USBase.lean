import SevenGraphBound
namespace Safe.US
open Gap Safe.Dual Safe.Seven
variable {w p r s u n : Nat} {M J H a B C d b c η f q g x y z : Int}

/-- A shift ceiling simultaneously for input and output exponents. -/
def cost (w : Nat) := 2*w+w/2

structure Scene (w : Nat) (M J H a B C d b c η : Int) (p r s : Nat) : Prop where
  hw : 14≤w
  base : M=2^w
  high : M*M≤H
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

def Enough (w : Nat) (M J : Int) (p r s : Nat) :=
  J<M*M ∧ p≤cost w ∧ r≤cost w ∧ s≤cost w

def Star (J a B C d : Int) := Gate J B d ∧ Gate J C B ∧ Gate d d a

namespace Scene
variable (v : Scene w M J H a B C d b c η p r s)
include v

theorem big : 16384≤M := by rw [v.base];exact up v.hw

theorem first : w<p := by
  apply Classical.byContradiction
  intro no
  have t := up (show p≤w by omega)
  rw [←v.base] at t
  have i := Int.mul_le_mul_of_nonneg_right t (Int.le_of_lt v.sa.1)
  have k := Int.mul_le_mul_of_nonneg_left (by have:=v.sa.2.1;omega : a≤M-1)
    (show 0≤M by have:=v.big;omega)
  rw [Int.mul_sub,Int.mul_one] at k
  have := v.high
  have := (v.sb'.bounds v.sb).2
  have := v.eq1
  omega

theorem low (h : H+J<2*(M*M) ∨ s≤w) : Enough w M J p r s := by
  have mj := v.mid
  have small := v.big
  have high := v.high
  have eq1 := v.eq1
  have eq2 := v.eq2
  have eq3 := v.eq3
  have ab := v.sb'.bounds v.sb
  have cd := v.sc'.bounds v.sc
  have j1 := Int.mul_le_mul_of_nonneg_right (up v.pr) (show 0≤J by omega)
  have limit : ∀ {a:Int} {u:Nat}, 0<a → 2^u*a<2*(M*M) → u≤cost w := by
    intro a u pa lt
    apply Classical.byContradiction
    intro gt
    have e := up (show 1+(w+w)≤u by unfold cost at gt;omega)
    rw [Int.pow_add,Int.pow_add,←v.base] at e
    have i := Int.mul_le_mul_of_nonneg_left (show 1≤a by omega)
      (Int.le_of_lt (positive u))
    rw [Int.mul_one] at i
    omega
  rcases h with ge|le
  · refine ⟨by have:=v.top;omega,limit v.sa.1 (by omega),
      limit (by omega : 0<J) (u:=r) (by omega),limit v.sd.1 ?_⟩
    rcases v.sign with l|l <;> subst η <;> omega
  have i := up le
  rw [←v.base] at i
  have k := Int.mul_le_mul_of_nonneg_right i (Int.le_of_lt v.sd.1)
  have sd := v.sd.2.1
  have t := Int.mul_le_mul_of_nonneg_left (by omega : d≤M-1) (show 0≤M by omega)
  rw [Int.mul_sub,Int.mul_one] at t
  have e : H-J≤M*M-M := by rcases v.sign with l|l <;> subst η <;> omega
  exact ⟨by omega,limit v.sa.1 (by omega),limit (by omega : 0<J) (u:=r) (by omega),
    by unfold cost;omega⟩

end Scene
end Safe.US
