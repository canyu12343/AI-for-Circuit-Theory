import UZRows
namespace Safe.UZ
open Gap Safe.Dual Safe.Seven Safe.US
variable {w p r s u n i k j m : Nat} {M J H a B C d b c η f q g x y z : Int}

open Safe.Dyad
variable {F t e:Int} {T basis:List Int} {forced:List Event} {known:Int→Prop}
    {prior used:Int→Int→Prop}

def Reach (x y:Int) := Link x y ∨ Gate x 3 y
theorem Reach.rev (r:Reach x y) : Reach y x := by
  rcases r with h|h
  · exact .inl h.rev
  exact .inr (Safe.Dual.rev h)
theorem Reach.use (r:Reach x y) (cl:Closed T F 3 known) (root:known 1) (hx:known x)
    (permission:y∈T ∨ y=F ∨ y=3) : known y := by
  rcases r with h|h
  · exact h.use cl root hx permission
  have k3 := cl 1 1 3 root root (.inr (.inr rfl)) (.inl ⟨1,by decide,by decide⟩)
  exact cl _ _ _ hx k3 permission h

theorem fromGate (casesE:e=1 ∨ e=3) (g:Gate x e y) : Reach x y := by
  rcases casesE with rfl|rfl
  · exact .inl (.inr g)
  exact .inr g

theorem four (l:-4≤t) (r:t≤4) (nt:t≠0) :
    ∃e:Int,∃m:Nat,(e=1 ∨ e=3) ∧ (t=2^m*e ∨ t= -(2^m*e)) := by
  by_cases z:t=3 ∨ t= -3
  · exact ⟨3,0,.inr rfl,z⟩
  by_cases h:t=4 ∨ t= -4
  · exact ⟨1,2,.inl rfl,h⟩
  obtain ⟨m,p⟩ := small_t (by omega : -2≤t ∧ t≤2) nt
  exact ⟨1,m,.inl rfl,by rw [Int.mul_one];exact p⟩

namespace Thin
variable (v : Thin w M J H a B C d b c η p r s u f q i k)
include v
theorem dual (sf:Signed f F) (pf:0<F) (sx:Small M x) (sy:Small M y)
    (g:Input J x y) : Reach a x ∧ Reach F y := by
  obtain ⟨t,lo,hi,sg,n,eq⟩ := v.row sx sy g
  by_cases nz:t=0
  · rw [nz,Int.add_zero] at eq
    rw [nz,Int.mul_zero,Int.sub_zero] at sg
    exact ⟨.inl (.inl (Isame v.sa.2.2 sx.2.2 sx.1 eq)),
      .inl (.inl (unique_pos_sign pf sy.1 sf sg))⟩
  obtain ⟨e,m,tag,forms⟩ := four lo hi nz
  have oe : IsOdd e := by
    rcases tag with rfl|rfl
    · exact one_odd
    exact ⟨1,by decide⟩
  have pe : 0<e := by omega
  constructor
  · apply fromGate tag
    apply Tri.gate (p:=k) (q:=m) (r:=n) v.sa.2.2 oe sx.2.2
    unfold Tri
    omega
  apply fromGate tag
  suffices h:Gate F y e from (gate_pivot h).swap
  apply gate_diff pf sy.1 sf sg (show 1≤u-k+m by have:=v.posW;omega) _ pe
  rw [Int.pow_add,Int.mul_assoc]
  rcases forms with h|h <;> rw [h] <;> (try rw [Int.mul_neg]) <;> omega

theorem pair (sf:Signed f F) (pf:0<F) (sx:Small M x) (sy:Small M y)
    (g:Gate x y J) : (Reach a x ∧ Reach F y) ∨ (Reach a y ∧ Reach F x) :=
  (inputs_min sx sy v.mid g).imp (v.dual sf pf sx sy) (v.dual sf pf sy sx)

theorem bridge (sf:Signed f F) (pf:0<F) : Link B F := by
  have s : Signed (-η*f) F := by
    unfold Signed at *
    rcases v.sign with h|h <;> subst η <;> omega
  apply link_shift v.sb.1 pf v.sb' s v.posU
  have e := v.eqQ
  rw [Int.neg_mul]
  rcases v.oneQ with h|h <;> rw [h] at e <;> omega

theorem recoverC (sf:Signed f F) (pf:0<F) : Gate B F C := by
  have e := v.eqF
  have g := gate_diff v.sb.1 v.sc.1 v.sb' v.sc' v.pr (z:=F)
    (by rcases sf with h|h <;> rw [h] at e <;> (try rw [Int.mul_neg] at e) <;> omega) pf
  exact (gate_pivot g).swap

theorem initial (sf:Signed f F) (pf:0<F) (sT:∀x∈T,Small M x) (ha:a∈T)
    (lay:Layout J a B C d basis forced) (hist:History J T basis forced prior used)
    (root:known 1) (init:∀x∈basis,known x) (cl:Closed T F 3 known) : known a ∧ known F := by
  have ab : known a→known B→known a ∧ known F :=
    fun ka kb=>⟨ka,(v.bridge sf pf).use cl root kb (.inr (.inl rfl))⟩
  rcases lay with ⟨b1,_⟩|⟨b1,_⟩|⟨x,y,b1,g,_⟩
  · exact ab (init _ (by simp [b1])) (init _ (by simp [b1]))
  · exact ab (init _ (by simp [b1])) (init _ (by simp [b1]))
  have mx : x∈basis := by simp [b1]
  have my : y∈basis := by simp [b1]
  rcases v.pair sf pf (sT _ (hist.start x mx)) (sT _ (hist.start y my)) g with
      ⟨lx,ly⟩|⟨ly,lx⟩
  · exact ⟨lx.rev.use cl root (init _ mx) (.inl ha),
      ly.rev.use cl root (init _ my) (.inr (.inl rfl))⟩
  exact ⟨ly.rev.use cl root (init _ my) (.inl ha),
      lx.rev.use cl root (init _ mx) (.inr (.inl rfl))⟩

theorem repair : Handles M J H a B C d := by
  intro T sT _ ha hb hc _ basis forced prior used lay hist
  let F := (f.natAbs:Int)
  have sf := sign_odd v.oddF
  have pf : 0<F := by obtain ⟨_,h⟩ := v.oddF;unfold F;omega
  have hf : Small M F := ⟨pf,by have := v.smallF;unfold F;omega,abs_odd sf v.oddF⟩
  have mh := Int.le_of_lt (Int.lt_of_le_of_lt v.mid v.top)
  have sm : Small M 3 := ⟨by decide,by have:=v.big;omega,1,by decide⟩
  refine ⟨F,3,sm_increase _ hf mh,sm_increase _ sm mh,?_⟩
  intro known root init cl y goal _
  obtain ⟨ka,kf⟩ := v.initial sf pf sT ha lay hist root init cl
  have kb := (v.bridge sf pf).rev.use cl root kf (.inl hb)
  have kc := cl _ _ _ kb kf (.inl hc) (v.recoverC sf pf)
  have kd : known d := v.oneD.symm ▸ root
  rcases goal with fixed|⟨x,extra⟩
  · have t := Forced_k lay fixed
    simp at t
    rcases t with h|h|h|h <;> subst y <;> assumption
  obtain ⟨mx,my,_,g,_⟩ := hist.extra _ _ extra
  rcases v.pair sf pf (sT _ mx) (sT _ my) g with ⟨_,ly⟩|⟨ly,_⟩
  · exact ly.use cl root kf (.inl my)
  exact ly.use cl root ka (.inl my)

end Thin
#print axioms Thin.repair
end Safe.UZ
