import UZResidue
import SevenWide
namespace Safe.UZ
open Gap Safe.Dual Safe.Seven Safe.US
variable {w p r s u n i k j m : Nat} {M J H a B C d b c η f q g x y z : Int}


structure Thin (w:Nat) (M J H a B C d b c η:Int) (p r s u:Nat) (f q:Int) (i k:Nat)
    : Prop extends Span w M J H a B C d b c η p r s u f q i k where
  short : i+k≤2
  deep : 5≤r
  oneD : d=1
  oneQ : q=1 ∨ q= -1

namespace Thin
variable (v : Thin w M J H a B C d b c η p r s u f q i k)
include v

theorem posW : 12≤u-k := by have:=v.short;have:=v.hw;have:=v.iw;omega
theorem capM : M≤4*2^(u-k) := by
  have e := up (show w≤2+(u-k) by have:=v.short;have:=v.iw;omega)
  rw [←v.base,Int.pow_add] at e
  exact e

theorem smallF' : -(2^(u-k))<f ∧ f<2^(u-k) := by
  have h := up (show w+1≤r+(u-k) by have:=v.short;have:=v.deep;have:=v.iw;omega)
  rw [Int.pow_succ,Int.pow_add,←v.base] at h
  apply pmul_abs (r:=r)
  rw [v.eqF]
  have := v.sb'.bounds v.sb
  have := v.sc'.bounds v.sc
  omega

theorem denseA : 3*M<4*(2^k*a) := by
  have eq := v.eqD
  rw [v.oneD,Int.mul_one] at eq
  have eq2 := v.times
  rw [eq] at eq2
  have e : 2^r*M=2^r*(2^k*a)+η*(2^k*a)+2^k*q := by grind
  have := v.big
  have := up (show k≤2 by have:=v.short;omega)
  have := positive k
  have := Int.mul_pos (positive k) v.sa.1
  have := Int.mul_le_mul_of_nonneg_right (up v.deep) (show 0≤M by omega)
  apply Classical.byContradiction;intro no
  have prod := Int.mul_le_mul_of_nonneg_left (show 4*(2^k*a)≤3*M by omega)
    (Int.le_of_lt (positive r))
  have prod' : 4*(2^r*(2^k*a))≤3*(2^r*M) := by grind
  rcases v.sign with h|h <;> rcases v.oneQ with t|t <;> subst η <;> subst q <;> omega

theorem wideJ : 2^(u-k)*M+2*M<2*J := by
  have e := v.eqJ
  have e' := pow_prod (show u-k+k=u by have:=v.posW;omega)
  rw [←e',Int.mul_assoc] at e
  have h := Int.mul_lt_mul_of_pos_left v.denseA (positive (u-k))
  have t : 3*(2^(u-k)*M)<4*(2^(u-k)*(2^k*a)) := by grind
  have lb := Int.mul_le_mul_of_nonneg_left v.big (Int.le_of_lt (positive (u-k)))
  have bound : 16384*2^(u-k)≤2^(u-k)*M := by
    rw [Int.mul_comm 16384];exact lb
  have := v.capM;have:=v.smallF';have:=positive (u-k)
  omega

theorem firstPow {l:Int} (sx:Small M x) (sy:Small M y) (signed:Signed l y)
    (eq:J=2^n*x+l) : u-k≤n := by
  apply Classical.byContradiction;intro no
  have bound := up (show n+1≤u-k by omega)
  rw [Int.pow_succ] at bound
  have h := Int.mul_le_mul_of_nonneg_right bound (Int.le_of_lt sx.1)
  have h' := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt sx.2.1) (Int.le_of_lt (positive (u-k)))
  have e : 2*(2^n*x)≤2^(u-k)*M := by grind
  have := sy.1;have:=sy.2.1;have:=v.wideJ
  unfold Signed at signed
  omega

theorem row (sx:Small M x) (sy:Small M y) (g:Input J x y) :
    ∃t:Int, -4≤t ∧ t≤4 ∧ Signed (f-2^(u-k)*t) y ∧ ∃n:Nat,2^k*a+t=2^n*x := by
  obtain ⟨v0,_,l,sl,eq⟩ := g
  obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le (v.firstPow sx sy sl eq)
  let t := 2^n*x-2^k*a
  have z : f-2^(u-k)*t=l := by
    have e := v.eqJ
    have u' := pow_prod (show u-k+k=u by have:=v.posW;omega)
    rw [←u'] at e
    rw [en,Int.pow_add] at eq
    unfold t;grind
  have near : -((2:Int)^(u-k)*5)<2^(u-k)*t ∧ 2^(u-k)*t<2^(u-k)*5 := by
    have := v.capM;have:=v.smallF';have:=sy.1;have:=sy.2.1
    unfold Signed at sl
    omega
  have := pmul_abs near
  exact ⟨t,by omega,by omega,z.symm ▸ sl,n,by unfold t;omega⟩

end Thin
end Safe.UZ
