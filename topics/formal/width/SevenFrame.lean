import SevenCase
namespace Safe.Seven
open Gap Safe.Dual

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

structure Frame (w : Nat) (M J H a B C d b c η : Int) (p r s u : Nat) (f : Int)
    (h i : Nat) (q : Int) (τ : Nat) (g : Int) : Prop extends Case w M J H a B C d b c η p r s u f h i q where
  tt : 1≤τ
  gt : 3≤g
  og : IsOdd g
  eg : a+η*q=2^τ*g

theorem pair_half {n : Nat} (hn : 1≤n) : (2:Int)^n=2*2^(n-1) :=
  (pow_prod (show 1+(n-1)=n by omega)).symm

theorem abs_mult {x a b c : Int} (lo : -a≤x ∧ x≤a) (cb : 0≤b) (eq : b*a=c) :
    -c≤b*x ∧ b*x≤c := by
  have l := Int.mul_le_mul_of_nonneg_left lo.1 cb
  have h := Int.mul_le_mul_of_nonneg_left lo.2 cb
  rw [Int.mul_neg] at l
  omega

theorem pscale {v u : Nat} {a : Int} (e : u≤v) :
    (2:Int)^v*a=2^u*(2^(v-u)*a) := by
  rw [←Int.mul_assoc,pow_prod (show u+(v-u)=v by omega)]

namespace Frame
variable (z : Frame w M J H a B C d b c η p r s u f h i q τ g)
include z

theorem rBig : 3≤r := by have := z.hw;have := z.hh;have := z.hi;omega
theorem rMin : (8:Int)≤2^r := up z.rBig

theorem kw : K h≤16 := by have := z.hlo;exact up (show 6-h≤4 by omega)

theorem dq : -16≤D h i*(η*q) ∧ D h i*(η*q)≤16 := by
  have := z.kw
  have t := abs_mult z.toCase.qAbs (Int.le_of_lt (positive (6-h-i))) z.toCase.eqR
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
    have dq := abs_mult bound (Int.le_of_lt (positive (6-h-i))) z.eqR
    have kw := z.kw
    have rr := z.rMin
    have wh := z.wHalf
    have rh := pair_half z.pr
    have re : (2^r+η)*2^(w-1)=2^(r-1)*M+η*2^(w-1) := by
      rw [rh,wh];grind
    rw [Int.mul_add,re,Int.mul_one] at met
    have den := Int.mul_lt_mul_of_pos_left z.sd.2.1
      (Int.mul_pos (positive (6-h-i)) (positive τ))
    apply Classical.byContradiction;intro no
    have k := Int.mul_le_mul_of_nonneg_right (by omega : D h i*2^τ≤2^(r-1)-1)
      (show 0≤M by have := z.big;omega)
    rw [Int.sub_mul,Int.one_mul] at k
    have := z.big
    simp only [D] at *
    rcases z.sign with e|e <;> subst η <;> omega
  · rw [show D h i*2^τ=2^(6-h-i+τ) from pow_prod rfl]
    exact up (by omega)

theorem tj : w+i≤τ+7 := by
  have k := z.dt
  rw [show D h i*2^τ=2^(6-h-i+τ) from pow_prod rfl] at k
  have hi := z.hi
  have hh := z.hh
  apply Classical.byContradiction;intro no
  have := Int.pow_lt_pow_of_lt (a:=(2:Int)) (by decide) (show 6-h-i+τ<r-1 by omega)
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
  have bound := z.above
  apply Classical.byContradiction;intro no
  have dt := z.dt
  rw [show D h i*2^τ=2^(6-h-i+τ) from pow_prod rfl] at dt
  have hi := z.hi
  have hh := z.hh
  have hw := z.hw
  have tj := z.tj
  have l : r-1≤6-h-i+τ := by omega
  have l' : r-1≤w-1 := by omega
  have e : 2^(6-h-i+τ)*g-2^(w-1)=2^(r-1)*(2^(6-h-i+τ-(r-1))*g-2^(w-1-(r-1))) := by
    rw [Int.mul_sub,←Int.mul_assoc,pow_prod (show r-1+(6-h-i+τ-(r-1))=6-h-i+τ by omega),
      pow_prod (show r-1+(w-1-(r-1))=w-1 by omega)]
  have ep : 2^(6-h-i+τ)*g=D h i*a+D h i*(η*q) := by
    rw [Int.pow_add,Int.mul_assoc,←z.eg,Int.mul_add]
  have kw := z.kw
  have dq := z.dq
  have v : 2*K h≤2^(r-1) := by
    rw [Int.mul_comm,←Int.pow_succ]
    exact up (show 6-h+1≤r-1 by omega)
  have sub:=abs_mult z.qAbs (Int.le_of_lt (positive (6-h-i))) z.eqR
  have tight : -K h≤D h i*(η*q) ∧ D h i*(η*q)≤K h := by
    unfold D at *
    rcases z.sign with sg|sg <;> subst η <;>
      simp only [Int.one_mul,Int.neg_one_mul,Int.mul_neg] <;> omega
  have t := pow_gap e (by omega)
  have g := Isame z.og one_odd (by decide)
    (show 2^(6-h-i+τ)*g=2^(w-1)*1 by omega)
  have := z.gt
  omega

end Frame
#print axioms Frame.gap
end Safe.Seven
