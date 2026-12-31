import SevenGridCore
namespace Safe.Seven.Mesh
open Gap Safe.Dual
variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

abbrev X (w:Nat) : Int := 2^(w-8)
abbrev ticket (w h i τ:Nat) (g q η:Int) := Key.mk h i (w-τ) g q η

theorem linear_pow {k n:Nat} (hw:8≤w) (hk:k≤8) (e:k+n=w) :
    (2:Int)^n=2^(8-k)*X w := (pow_prod (show 8-k+(w-8)=n by omega)).symm

namespace Evidence
variable (z:Frame w M J H a B C d b c η p r s u f h i q τ g)
include z

theorem lower : 2≤X w := up (show 1≤w-8 by have:=z.hw;omega)
theorem positive : 1≤w-8 := by have:=z.hw;omega
theorem scaled : M=256*X w :=
  z.base.trans (linear_pow (k:=0) (by have:=z.hw;omega) (by decide) (by omega))
theorem scaled_half : (2:Int)^(w-1)=128*X w :=
  linear_pow (k:=1) (by have:=z.hw;omega) (by decide) (by have:=z.hw;omega)
theorem row_scale : W w h=2^(8-(6-h))*X w :=
  linear_pow (k:=6-h) (by have:=z.hw;omega) (by omega) (by have:=z.hw;omega)
theorem short_j : w-τ≤7-i ∧ 1≤w-τ ∧ w-τ+i≤7 := by
  have:=z.tw;have:=z.tj;omega

theorem eqA : (ticket w h i τ g q η).first.eval (X w)=a := by
  have e:=linear_pow (n:=τ) (k:=w-τ) (w:=w) (by have:=z.hw;omega)
    (by have:=z.tj;omega) (by have:=z.tw;omega)
  have eq:=z.eg
  rw [e] at eq
  change 2^(8-(w-τ))*g*X w + -(η*q)=a
  grind

theorem low_f (hh:h≤4) : -32< -(η*f) ∧ -(η*f)<32 := by
  have :=z.fAbs
  have :=up (show h+1≤5 by omega)
  rcases z.sign with e|e <;> subst η <;> omega

theorem eqB (hh:h≤4) : ((ticket w h i τ g q η).second f).eval (X w)=B := by
  apply unsigned_eq (lower z) (low_f z hh) _ _ z.sb.1
  · exact multiple (by have:=z.hi;have:=z.hlo;omega : i≤4) q
  have e:=linear_pow (by have:=z.hw;omega) (by have:=z.hi;omega) z.ii
  have eq:=z.eqQ
  rw [e] at eq
  have b0:2^(8-i)*q*X w + -(η*f)=b:=by grind
  change Signed (2^(8-i)*q*X w + -(η*f)) B
  exact b0.symm ▸ z.sb'

theorem eqC (hh:h≤4) : ((ticket w h i τ g q η).third f).eval (X w)=C := by
  apply unsigned_eq (lower z) (low_f z hh) _ _ z.sc.1
  · exact Int.dvd_sub (multiple (by have:=z.hi;have:=z.hlo;omega : i≤4) q) (multiple hh f)
  have e:=linear_pow (by have:=z.hw;omega) (by have:=z.hi;omega) z.ii
  have l:=linear_pow (by have:=z.hw;omega) (by omega) z.hh
  have eq:=z.eqQ
  have f0:=z.eqF
  rw [e] at eq
  rw [l] at f0
  have c0:(2^(8-i)*q-2^(8-h)*f)*X w + -(η*f)=c:=by grind
  change Signed ((2^(8-i)*q-2^(8-h)*f)*X w + -(η*f)) C
  exact c0.symm ▸ z.sc'

theorem biasD {j:Nat} (hh:h≤4) (ji:j+i≤7) :
    let n:=(j-h)+(8-j)
    let v:=2^(j-h)*(-(η*q))+η*(2^(h-j)*g)
    (-(2^(n+1))<v ∧ v<2^(n+1)) := by
  intro n v
  have hi:=z.hi
  have e:=abs_mult z.qAbs (Int.le_of_lt (Safe.Dual.positive (j-h)))
    (pow_prod (m:=j-h) (n:=i) rfl)
  have eq:=up (show j-h+i≤n by unfold n;omega)
  have l:=Int.mul_lt_mul_of_pos_left (z.gBound hh) (Safe.Dual.positive (h-j))
  rw [←Int.pow_add] at l
  have le:=up (show h-j+h≤n by unfold n;omega)
  have pg:=Int.mul_pos (Safe.Dual.positive (h-j)) (show 0<g by have:=z.gt;omega)
  unfold v
  rw [Int.pow_succ]
  rcases z.sign with k|k <;> subst η <;>
    simp only [Int.neg_one_mul,Int.one_mul,Int.mul_neg,Int.neg_neg] <;> omega

theorem eqD (hh:h≤4) : (ticket w h i τ g q η).last.eval (X w)=d := by
  let j:=w-τ
  have jj:j+i≤7:=(short_j z).2.2
  have bound:=biasD z hh jj
  obtain ⟨oc,k,eq⟩:=carve_ok (positive z) z.og bound
  have et:=eqA z
  change 2^(8-j)*g*X w+ -(η*q)=a at et
  let x:=(ticket w h i τ g q η).last.eval (X w)
  have er:2^k*x=2^(j-h)*a+η*(2^(h-j)*g) := by
    rw [Int.pow_add,Int.mul_assoc (2^(j-h)) _ g,Int.mul_assoc (2^(j-h)) _ (2^(w-8))] at eq
    change 2^(j-h)*(2^(8-j)*g*X w)+(2^(j-h)*(-(η*q))+η*(2^(h-j)*g))=2^k*x at eq
    rw [←et,Int.mul_add]
    omega
  let n:=min r τ
  have pr0 : n+(j-h)=r:=by have:=z.hh;have:=z.tw;unfold n j;omega
  have pt0 : n+(h-j)=τ:=by have:=z.hh;have:=z.tw;unfold n j;omega
  apply iso (n:=n+k) (k:=s-u) oc z.sd.2.2 z.sd.1
  change 2^(n+k)*x=2^(s-u)*d
  rw [Int.pow_add,Int.mul_assoc,er,z.eqD,z.nraw,Int.mul_add,
    ←Int.mul_assoc,pow_prod pr0,Int.mul_left_comm (2^n) η,←Int.mul_assoc (2^n),
    pow_prod pt0]

#print axioms eqD
end Evidence
end Safe.Seven.Mesh
