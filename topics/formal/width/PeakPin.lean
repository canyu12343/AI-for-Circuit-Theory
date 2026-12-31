import PeakRows
namespace Safe.Peak
open Gap Safe.Dual Safe.Seven

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

theorem pin_shift {n k : Nat} (large : (512:Int)≤2^k)
    (odd : IsOdd g) (lo : 3≤g) (hi : g≤31)
    (lower : 31*2^k-28≤2^n*g) (upper : 2^n*g≤32*2^k+32) :
    g=31 ∧ n=k := by
  have le : k≤n := by
    apply Classical.byContradiction;intro no
    have t := Int.pow_lt_pow_of_lt (a:=(2:Int)) (by decide) (show n<k by omega)
    have c := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt (positive n))
    omega
  obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le le
  rw [ej,Int.pow_add,Int.mul_assoc] at lower upper
  have a : 31≤2^j*g := by
    apply Classical.byContradiction;intro no
    have := Int.mul_le_mul_of_nonneg_left (by omega : 2^j*g≤30)
      (Int.le_of_lt (positive k))
    omega
  have b : 2^j*g≤32 := by
    apply Classical.byContradiction;intro no
    have := Int.mul_le_mul_of_nonneg_left (by omega : 33≤2^j*g)
      (Int.le_of_lt (positive k))
    omega
  rcases (show 2^j*g=31 ∨ 2^j*g=32 by omega) with v|v
  · have e : g=31 := Isame (n:=j) (m:=0) odd ⟨15,rfl⟩ (by decide)
      (by rw [v];decide)
    have f := fact (a:=g) (p:=j) (by decide : (0:Int)<31) odd v.symm
    have f' := fact (a:=31) (p:=0) (by decide : (0:Int)<31) ⟨15,rfl⟩ (by decide)
    exact ⟨e,by omega⟩
  have e : g=1 := Isame (n:=j) (m:=5) odd one_odd (by decide) (by rw [v];decide)
  omega

namespace Frame
variable (z : Frame w M J H a B C d b c η p r s u f h i q τ g)
include z

theorem pin (small : h≤5) (below : H<2^(3*w-7)) :
    g=31 ∧ (7-h-i)+τ=w-5 := by
  have hw := z.hw
  have lm := z.peakLo
  have hm := z.peakHi below
  have gm := z.gBound small
  have gh := up small
  have dq := z.dq
  have eq : 2^(7-h-i+τ)*g=D h i*a+D h i*(η*q) := by
    rw [Int.pow_add,Int.mul_assoc,←z.eg,Int.mul_add]
  have m : M=32*2^(w-5) :=
    z.base.trans (pow_prod (m:=5) (by omega)).symm
  exact pin_shift (up (by omega : 9≤w-5)) z.og z.gt (by omega) (by omega) (by omega)

theorem lock (small : h≤5) (below : H<2^(3*w-7)) :
    h=5 ∧ i=0 ∧ g=31 ∧ τ=w-7 ∧ η=1 ∧ q= -1 := by
  obtain ⟨eg,et⟩ := z.pin small below
  have hw := z.hw
  have hh := z.hh
  have ii := z.ii
  have hi := z.hi
  have eh : h=5 := by
    have := z.gBound small
    apply Classical.byContradiction;intro no
    have := up (show h≤4 by omega)
    omega
  subst h
  have cq : D 5 i*(η*q)≤ -4 := by
    have e : 2^(7-5-i+τ)*g=D 5 i*a+D 5 i*(η*q) := by
      rw [Int.pow_add,Int.mul_assoc,←z.eg,Int.mul_add]
    rw [et,eg] at e
    have := z.peakLo
    omega
  have bound := z.qAbs
  obtain ⟨v,ev⟩ := z.oddQ
  have ei : i=0 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with e|e|e
    · exact e
    · subst i
      change 2*(η*q)≤ -4 at cq
      rcases z.sign with sg|sg <;> subst η <;> omega
    subst i
    change 1*(η*q)≤ -4 at cq
    rcases z.sign with sg|sg <;> subst η <;> omega
  subst i
  change 4*(η*q)≤ -4 at cq
  refine ⟨rfl,rfl,eg,by omega,?_⟩
  rcases z.sign with sg|sg
  · exact ⟨sg,by subst η;omega⟩
  subst η
  have eq : q=1 := by omega
  have eqQ := z.eqQ
  rw [eq,Int.mul_one,show u=w by omega,←z.base] at eqQ
  have sb := z.sb'.bounds z.sb
  have sc := z.sc'.bounds z.sc
  have eqF := z.eqF
  have := Int.mul_le_mul_of_nonpos_right (up z.pr) (show f≤0 by omega)
  omega

theorem slot (small : h≤5) (below : H<2^(3*w-7)) :
    h=5 ∧ i=0 ∧ -64<f ∧ f≤ -47 ∧
    a=31*2^(w-7)+1 ∧ B=128*2^(w-7)+f ∧
    C=(-128-4*f)*2^(w-7)-f ∧ d=124*2^(w-7)+35 := by
  obtain ⟨eh,ei,eg,et,es,eq⟩ := z.lock small below
  subst h;subst i;subst g;subst η;subst q
  have hw := z.hw
  have rr := z.hh
  have ii := z.ii
  have eqQ := z.eqQ
  have eqF := z.eqF
  have aeq := z.eg
  have da := z.divided (show τ<r by omega)
  rw [show r-τ=2 by omega] at da
  rw [show u=w by omega,←z.base] at eqQ
  rw [et] at aeq
  have mf : M=128*2^(w-7) := z.base.trans (pow_prod (m:=7) (by omega)).symm
  have rf : (2:Int)^r=4*2^(w-7) := (pow_prod (m:=2) (by omega)).symm
  have eqA : a=31*2^(w-7)+1 := by omega
  have exactA : D 5 0*a=31*2^(w-5)+4 := by
    rw [show D 5 0=4 by decide,show (2:Int)^(w-5)=4*2^(w-7)
      from (pow_prod (m:=2) (by omega)).symm]
    omega
  have e := z.peakEq
  rw [exactA] at e
  have lo := z.high
  unfold limit at lo
  rw [←z.base] at lo
  obtain ⟨_,_⟩ := z.oddF
  have := z.fAbs
  have range : -64<f ∧ f≤ -47 := by omega
  have eb := z.sb'
  have ec := z.sc'
  have := z.sb.1
  have := z.sc.1
  have := z.big
  have scg : 0<c := by
    have t := Int.mul_le_mul_of_nonneg_left range.2 (Int.le_of_lt (positive r))
    omega
  unfold Signed at eb ec
  refine ⟨rfl,rfl,range.1,range.2,eqA,by omega,?_,by omega⟩
  have vc : C=c := by omega
  have eqB : b= -(128*2^(w-7))-f := by omega
  rw [rf] at eqF
  grind

end Frame
#print axioms Frame.slot
end Safe.Peak
