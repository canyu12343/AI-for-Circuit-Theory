import PeakCase
namespace Safe.Peak
open Gap Safe.Dual Safe.Seven

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

structure Frame (w : Nat) (M J H a B C d b c η : Int) (p r s u : Nat) (f : Int)
    (h i : Nat) (q : Int) (τ : Nat) (g : Int) : Prop extends Case w M J H a B C d b c η p r s u f h i q where
  tt : 1≤τ
  gt : 3≤g
  og : IsOdd g
  eg : a+η*q=2^τ*g

namespace Frame
variable (z : Frame w M J H a B C d b c η p r s u f h i q τ g)
include z

theorem rBig : 7≤r := by have := z.hw;have := z.hh;have := z.hi;omega
theorem rMin : (128:Int)≤2^r := up z.rBig

theorem kw : K h≤32 := by have := z.hlo;exact up (show 7-h≤5 by omega)

theorem dq : -32≤D h i*(η*q) ∧ D h i*(η*q)≤32 := by
  have := z.kw
  have t := abs_mult z.toCase.qAbs (Int.le_of_lt (positive (7-h-i))) z.toCase.eqR
  simp only [D] at *
  rcases z.sign with sg|sg <;> subst η <;>
    simp only [Int.one_mul,Int.neg_one_mul,Int.mul_neg] <;> omega

theorem wHalf : M=2*2^(w-1) := z.base.trans (pair_half (by have := z.hw;omega))

theorem nraw : (2^r+η)*a+q=2^r*a+η*(2^τ*g) := by
  rw [←z.eg]
  rcases z.sign with e|e <;> subst η <;> grind

theorem divided (lt : τ<r) : d=2^(r-τ)*a+η*g := by
  have o := oddshift (x:=η*g) (y:= -a) (f:=2^(r-τ)*a+η*g)
    (unit_odd z.og z.sign) (show 1≤r-τ by omega) (by grind)
  symm
  apply Isame o z.sd.2.2 z.sd.1 (n:=τ) (m:=s-u)
  rw [z.eqD,z.nraw,pscale (show τ≤r by omega) (a:=a)]
  grind

theorem full (lt : τ<r) : 2^τ*d=(2^r+η)*a+q := by
  rw [z.divided lt,z.nraw,pscale (show τ≤r by omega) (a:=a)]
  grind

theorem dt : 2^(r-1)≤D h i*2^τ := by
  rcases Nat.lt_or_ge τ r with lt|ge
  · have one := z.above
    have met := Int.mul_le_mul_of_nonneg_left (by omega : 2^(w-1)+1≤D h i*a)
      (show 0≤2^r+η by have := z.rMin;have := z.sign;omega)
    have val : (D h i*2^τ)*d=(2^r+η)*(D h i*a)+D h i*q := by
      rw [Int.mul_assoc,z.full lt,Int.mul_add,←Int.mul_assoc,Int.mul_comm (D h i),Int.mul_assoc]
    have bound := z.qAbs
    have dq := abs_mult bound (Int.le_of_lt (positive (7-h-i))) z.eqR
    have kw := z.kw
    have rr := z.rMin
    have wh := z.wHalf
    have rh := pair_half z.pr
    have re : (2^r+η)*2^(w-1)=2^(r-1)*M+η*2^(w-1) := by
      rw [rh,wh];grind
    rw [Int.mul_add,re,Int.mul_one] at met
    have den := Int.mul_lt_mul_of_pos_left z.sd.2.1
      (Int.mul_pos (positive (7-h-i)) (positive τ))
    apply Classical.byContradiction;intro no
    have k := Int.mul_le_mul_of_nonneg_right (by omega : D h i*2^τ≤2^(r-1)-1)
      (show 0≤M by have := z.big;omega)
    rw [Int.sub_mul,Int.one_mul] at k
    have := z.big
    simp only [D] at *
    rcases z.sign with e|e <;> subst η <;> omega
  · rw [show D h i*2^τ=2^(7-h-i+τ) from pow_prod rfl]
    exact up (by omega)

theorem tj : w+i≤τ+8 := by
  have k := z.dt
  rw [show D h i*2^τ=2^(7-h-i+τ) from pow_prod rfl] at k
  have hi := z.hi
  have hh := z.hh
  apply Classical.byContradiction;intro no
  have := Int.pow_lt_pow_of_lt (a:=(2:Int)) (by decide) (show 7-h-i+τ<r-1 by omega)
  omega

theorem tw : τ<w := by
  apply Classical.byContradiction;intro no
  have t := Int.mul_le_mul_of_nonneg_left z.gt (Int.le_of_lt (positive τ))
  have b := up (show w≤τ by omega)
  rw [←z.base] at b
  have := z.big
  have := z.eg
  have := z.qSmall
  have := z.sa.2.1
  rcases z.sign with e|e <;> subst η <;> omega


theorem gap : 2^(w-1)+K h≤D h i*a := by
  have := z.hw
  have := z.peakLo
  have := up (show 9≤w-5 by omega)
  have := z.kw
  rw [show (2:Int)^(w-1)=16*2^(w-5) from (pow_prod (m:=4) (by omega)).symm]
  omega

theorem gBound (small : h≤5) : g<2^h := by
  have hp := positive h
  have ht := z.hlo
  have hi := z.hi
  have hr := z.rMin
  have lim := up (show h≤5 by omega)
  have hm := pow_prod (show r+h=w by have := z.hh;omega)
  rw [←z.base] at hm
  apply Classical.byContradiction;intro no
  have ne : (2:Int)^h≠g := by
    intro e
    have dh := pair_half (show 1≤h by omega)
    rw [e] at dh
    exact odd_doubled z.og dh
  have nb : 2^h+1≤g := by omega
  rcases Nat.lt_or_ge τ r with lt|ge
  · have rg : (2:Int)^(r-τ)≤2*D h i := by
      have tj := z.tj
      have hh := z.hh
      rw [show 2*D h i=(2:Int)^(1+(7-h-i)) from pow_prod (m:=1) (n:=7-h-i) rfl]
      exact up (by omega)
    have nq : -64≤2^(r-τ)*q ∧ 2^(r-τ)*q≤64 := by
      have t := abs_mult z.qAbs (Int.le_of_lt (positive (r-τ))) rfl
      have u := Int.mul_le_mul_of_nonneg_right rg (Int.le_of_lt (positive i))
      rw [Int.mul_assoc,z.eqR] at u
      have := z.kw
      omega
    have eq : d=(2^r+η)*g-η*(2^(r-τ)*q) := by
      have e := z.eg
      have pe := pow_prod (show r-τ+τ=r by omega)
      rw [z.divided lt,show a=2^τ*g-η*q by omega,Int.mul_sub,←Int.mul_assoc,pe]
      grind
    have bound := Int.mul_le_mul_of_nonneg_left nb (show 0≤2^r+η by have := z.sign;omega)
    rw [Int.mul_add,Int.add_mul,hm,Int.mul_one] at bound
    have := z.sd.2.1
    rcases z.sign with e|e <;> subst η <;> omega
  · have u := Int.mul_le_mul_of_nonneg_left nb (Int.le_of_lt (positive r))
    have v := Int.mul_le_mul_of_nonneg_right (up ge) (show 0≤g by omega)
    rw [Int.mul_add,hm,Int.mul_one] at u
    have := z.eg
    have := z.sa.2.1
    have := z.qSmall
    rcases z.sign with e|e <;> subst η <;> omega


theorem gSmall : Small M g := by
  have := z.eg
  have := z.gt
  have := z.sa.2.1
  have := z.big
  have := z.qSmall
  have := Int.mul_le_mul_of_nonneg_right (up z.tt) (show 0≤g by omega)
  exact ⟨by omega,by rcases z.sign with e|e <;> subst η <;> omega,z.og⟩
end Frame
#print axioms Frame.dt
#print axioms Frame.gBound
end Safe.Peak
