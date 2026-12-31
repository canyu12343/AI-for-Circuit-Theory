import UZClassify
namespace Safe.UR
open Gap Safe.Dual Safe.Seven Safe.US
variable {w p r s u n i k j m : Nat} {M J H a B C d b c η f q g x y z : Int}


def left (w:Nat) := 2*w+w/2-3
/-- Equivalently max (2*w) ((w-4)+3*((w-4)/2)) for w ≥ 14. -/
def right (w:Nat) := 2*w+(w/2-(10+w%2))
def admissible (w:Nat) (x:Int) (p:Nat) := p≤left w ∧ (11≤x→p≤right w)
def Ready (w:Nat) (M J d:Int) (p r s:Nat) :=
  J<M*M ∧ p≤2*w ∧ r≤2*w ∧ admissible w d s

theorem smallOK (w:Nat) (hw:14≤w) (x:Int) (p:Nat) (small:p≤2*w) : admissible w x p := by
  unfold admissible left right
  omega

theorem formula (hw:14≤w) : right w = max (2*w) (w-4+3*((w-4)/2)) := by
  unfold right
  omega

/-- At least four bits of slack on each side are necessary when the
    scaled odd endpoint is too large for the single-gate shortcut. -/
theorem finish (v:Safe.UZ.Span w M J H a B C d b c η p r s u f q i k) :
    Handles M J H a B C d ∨ admissible w d s := by
  rcases v.finish with rep|old
  · exact .inl rep
  obtain ⟨m,two,h,sg⟩ := v.aligned
  rcases Nat.eq_or_lt_of_le two with eq|lt
  · subst m
    have sj : Small H J := ⟨by have:=v.mid;have:=v.big;omega,v.top,v.oj⟩
    exact .inl ((v.square h).repair sj (by have:=v.mid;have:=v.big;have:=v.top;omega))
  refine .inr ⟨old.1,?_⟩
  intro hd
  have hi : 4≤i := by
    apply Classical.byContradiction
    intro ge
    have := up (show i≤3 by omega)
    have := v.qBound
    omega
  have hk : 4≤k := by
    apply Classical.byContradiction
    intro ge
    have := up (show k≤3 by omega)
    have := v.dBound
    omega
  rw [formula v.hw]
  have := v.iw
  have := v.kw
  have := v.first
  have := v.room
  have := v.hw
  rcases Nat.eq_or_lt_of_le (show 3≤m by omega) with e|big
  · subst m
    omega
  have := Nat.mul_le_mul_right r (show 4≤m by omega)
  omega

theorem classify (v:Scene w M J H a B C d b c η p r s) :
    Safe.Seven.Single (b+η*J) ∨
    (Gate a B J ∧ Gate B B C ∧ Gate a a d) ∨
    Handles M J H a B C d ∨ Ready w M J d p r s := by
  by_cases low : H+J<2*(M*M) ∨ s≤w
  · obtain ⟨j,lp,lr,ls⟩:=Safe.UZ.short v low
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
  · have span : Safe.UZ.Span w M J H a B C d b c η p r s u f q (w-u) (p+w-s) :=
      ⟨zs,hi,su,oq,eqQ,eqD,by omega,by have:=zs.amp;omega⟩
    exact .inr (.inr ((finish span).imp_right normal))
  exact .inr (.inr (.inr (normal (smallOK _ v.hw _ _ (by omega)))))

#print axioms classify
end Safe.UR
