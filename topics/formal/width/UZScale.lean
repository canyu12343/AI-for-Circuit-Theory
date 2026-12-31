import USCases
/-! The high mixed shift has a dyadic quotient with two short remainders. -/
namespace Safe.UZ
open Gap Safe.Dual Safe.Seven Safe.US
variable {w p r s u n i k j m : Nat} {M J H a B C d b c η f q g x y z : Int}

structure Span (w:Nat) (M J H a B C d b c η:Int) (p r s u:Nat) (f q:Int) (i k:Nat)
    : Prop extends Split w M J H a B C d b c η p r s u f where
  hi : 2*w<s
  su : u≤w
  oddQ : IsOdd q
  eqQ : 2^u*q=b+η*f
  eqD : 2^(s-u)*d=(2^r+η)*a+q
  iw : i+u=w
  kw : s+k=p+w

namespace Span
variable (v : Span w M J H a B C d b c η p r s u f q i k)
include v

theorem small : i+k<r := by
  have := v.iw;have := v.kw;have := v.first;have := v.hi;omega

theorem room : w<s-u := by have := v.hi;have := v.su;omega

theorem times : (2:Int)^(s-u)*2^k=2^r*M := by
  have h := v.kw
  have e := v.first
  have h0 := v.room
  rw [←Int.pow_add,show s-u+k=r+w by omega,Int.pow_add,←v.base]

theorem fBound : -(2^u)<f ∧ f<2^u := by
  have h := v.small
  have e := v.iw
  have top := up (show w+1≤r+u by omega)
  rw [Int.pow_succ,Int.pow_add,←v.base] at top
  have := v.sb'.bounds v.sb
  have := v.sc'.bounds v.sc
  apply pmul_abs (r:=r)
  rw [v.eqF]
  omega

theorem qBound : -(2^i)≤q ∧ q≤2^i := by
  have lo : -((2:Int)^i+1)<q ∧ q<2^i+1 := by
    apply pmul_abs (r:=u)
    rw [Int.mul_add,Int.mul_one,pow_prod (show u+i=w by have:=v.iw;omega),←v.base,v.eqQ]
    have := v.sb'.bounds v.sb
    have := v.fBound
    rcases v.sign with h|h <;> subst η <;> omega
  omega

theorem dBound : d≤2^k := by
  have qi := up (show i≤r by have:=v.small;omega)
  have := v.qBound
  have cmp := up (Nat.le_of_lt v.room)
  rw [←v.base] at cmp
  have la := Int.mul_le_mul_of_nonneg_left (show a≤M-1 by have:=v.sa.2.1;omega)
    (show 0≤2^r+η by have:=up v.pr;have:=v.sign;omega)
  rw [Int.mul_sub,Int.mul_one,Int.add_mul,Int.add_mul] at la
  apply Classical.byContradiction
  intro no
  have lb := Int.mul_le_mul_of_nonneg_left (show (2:Int)^k+1≤d by omega)
    (Int.le_of_lt (positive (s-u)))
  rw [Int.mul_add,Int.mul_one,v.times,v.eqD,Int.add_mul] at lb
  have := v.sa.1
  have := v.big
  rcases v.sign with h|h <;> subst η <;> omega

theorem minusI (neg:η= -1) : 1≤i := by
  by_cases z:i=0
  · have uq : (2:Int)^u=M := by rw [show u=w by have:=v.iw;omega,←v.base]
    have ql := v.qBound
    rw [z,Int.pow_zero] at ql
    obtain ⟨_,o⟩ := v.oddQ
    have := v.eqF
    have eq := v.eqQ
    rw [uq,neg,Int.neg_mul,Int.one_mul] at eq
    have := v.sb'.bounds v.sb
    have := v.sc'.bounds v.sc
    have high := up v.pr
    have pos := positive r
    rcases (show q=1 ∨ q= -1 by omega) with t|t
    · rw [t,Int.mul_one] at eq
      have := Int.mul_le_mul_of_nonpos_right high (show f≤0 by omega)
      omega
    rw [t,Int.mul_neg,Int.mul_one] at eq
    have := Int.mul_le_mul_of_nonneg_right high (show 0≤f by omega)
    omega
  omega

theorem minusK (neg:η= -1) : 1≤k := by
  by_cases z:k=0
  · have top := up (Nat.le_of_lt v.toScene.first)
    rw [←v.base] at top
    have la := Int.mul_le_mul_of_nonneg_left (show a≤M-1 by have:=v.sa.2.1;omega)
      (Int.le_of_lt (positive p))
    rw [Int.mul_sub,Int.mul_one] at la
    have lb := Int.mul_le_mul_of_nonneg_left (show 1≤d by have:=v.sd.1;omega)
      (Int.le_of_lt (positive s))
    rw [Int.mul_one,←v.eq3,neg,Int.neg_mul,Int.one_mul,show s=p+w by have:=v.kw;omega,
      Int.pow_add,←v.base] at lb
    have := v.eq1
    have := v.mid
    have := v.big
    have := v.sb'.bounds v.sb
    omega
  omega

end Span
end Safe.UZ
