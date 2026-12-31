import UZRepair
namespace Safe.UZ
open Gap Safe.Dual Safe.Seven Safe.US
variable {w p r s u n i k j m : Nat} {M J H a B C d b c η f q g x y z : Int}


def left (w:Nat) := 2*w+w/2-3
def right (w:Nat) := 2*w+w/2-5
def admissible (w:Nat) (x:Int) (p:Nat) := p≤left w ∧ (x≠1→p≤right w)
def Ready (w:Nat) (M J d:Int) (p r s:Nat) :=
  J<M*M ∧ p≤2*w ∧ r≤2*w ∧ admissible w d s

theorem smallOK (w:Nat) (hw:14≤w) (x:Int) (p:Nat) (small:p≤2*w) : admissible w x p := by
  unfold admissible left right
  omega

theorem short (v : Scene w M J H a B C d b c η p r s) (h : H+J<2*(M*M) ∨ s≤w) : J<M*M ∧ p≤2*w ∧ r≤2*w ∧ s≤2*w := by
  have mj := v.mid
  have small := v.big
  have high := v.high
  have eq1 := v.eq1
  have eq2 := v.eq2
  have eq3 := v.eq3
  have ab := v.sb'.bounds v.sb
  have cd := v.sc'.bounds v.sc
  have j1 := Int.mul_le_mul_of_nonneg_right (up v.pr) (show 0≤J by omega)
  have limit : ∀ {a:Int} {u:Nat}, 0<a → 2^u*a<2*(M*M) → u≤2*w := by
    intro a u pa lt
    apply Classical.byContradiction
    intro gt
    have e := up (show 1+(w+w)≤u by omega)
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
    by omega⟩


namespace Span
variable (v : Span w M J H a B C d b c η p r s u f q i k)
include v

theorem index (three:3≤m) (h:s-u=m*r) : 2*r+k≤w := by
  have h' := Nat.mul_le_mul_right r three
  have := v.first;have:=v.kw;have:=v.room
  omega

theorem unit (big:right w<s) (len:2*r+k≤w) (sg:q=d ∨ q= -d) : d=1 := by
  have := v.iw;have:=v.kw;have:=v.first
  have lim : i≤1 ∨ k≤1 := by unfold right at big;omega
  have := v.sd.1
  obtain ⟨_,odd⟩ := v.sd.2.2
  rcases lim with l|l
  · have := v.qBound;have:=up l;omega
  have := v.dBound;have:=up l;omega

theorem finish : Handles M J H a B C d ∨ admissible w d s := by
  obtain ⟨m,two,h,sg⟩ := v.aligned
  rcases Nat.eq_or_lt_of_le two with eq|lt
  · subst m
    have sj : Small H J := ⟨by have:=v.mid;have:=v.big;omega,v.top,v.oj⟩
    exact .inl ((v.square h).repair sj (by have:=v.mid;have:=v.big;have:=v.top;omega))
  have len := v.index lt h
  by_cases big:right w<s
  · have one := v.unit big len sg
    by_cases deep:left w<s
    · have := v.iw;have:=v.kw;have:=v.first;have:=v.hw
      unfold left at deep
      have th : Thin w M J H a B C d b c η p r s u f q i k :=
        ⟨v,by omega,by omega,one,by omega⟩
      exact .inl th.repair
    exact .inr ⟨by omega,fun z=>(z one).elim⟩
  exact .inr ⟨by unfold left;unfold right at big;omega,fun _=>by omega⟩

end Span

theorem classify (v:Scene w M J H a B C d b c η p r s) :
    Safe.Seven.Single (b+η*J) ∨
    (Gate a B J ∧ Gate B B C ∧ Gate a a d) ∨
    Handles M J H a B C d ∨ Ready w M J d p r s := by
  by_cases low : H+J<2*(M*M) ∨ s≤w
  · obtain ⟨j,lp,lr,ls⟩:=short v low
    exact .inr (.inr (.inr ⟨j,lp,lr,smallOK _ v.hw _ _ ls⟩))
  by_cases sg:Safe.Seven.Single (b+η*J)
  · exact .inl sg
  obtain ⟨u,f,zs⟩:=v.split (by omega) (by omega) sg
  by_cases nz : b+η*f=0
  · exact .inr (.inl (zs.flat nz))
  obtain ⟨q,oq,eqQ,eqD⟩:=zs.mkQ nz
  have su:=zs.bounded_u nz
  have first:=zs.first;have top:=zs.topShift
  have normal : admissible w d s→Ready w M J d p r s :=
    fun ok=>⟨zs.medium su,by omega,by omega,ok⟩
  by_cases hi:2*w<s
  · have span : Span w M J H a B C d b c η p r s u f q (w-u) (p+w-s) :=
      ⟨zs,hi,su,oq,eqQ,eqD,by omega,by have:=zs.amp;omega⟩
    exact .inr (.inr (span.finish.imp_right normal))
  exact .inr (.inr (.inr (normal (smallOK _ v.hw _ _ (by omega)))))

#print axioms classify
end Safe.UZ
