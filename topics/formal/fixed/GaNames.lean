import GaCover
namespace Fixed.Tri
open Low Ratios
variable {m i j t : Nat} {x : Int} {N : Net}

theorem tileF (w : Tile x) : Dyadic x (F w.gap) := by
  have eq : binary [w.pos,w.pos+w.gap]=2^w.pos*F w.gap := by
    simp only [binary_cons,binary_nil,F,Int.add_zero,Int.pow_add,Int.mul_add,Int.mul_one]
  apply w.val.thenEq
  rw [eq]
  exact (Dyadic.byRight (x:=F w.gap) ⟨true,w.pos⟩).rev

def Labeled (N : Net) (m : Nat) :=
  Dyadic (N.S 0) (F g₁) ∧ Dyadic (N.S 1) (F g₂) ∧
  Dyadic (N.S 2) (F (start m)) ∧
  ∀ j<2*m, ∃ i<2*m, Dyadic (N.S (j+3)) (F (h m i))

theorem labels {f : Slots m → Slots m} (inj : Function.Injective f)
    (spot : ∀ i, Seen (cal m (f i).val) (N.S (owner i.val))) : Labeled N m := by
  have move {i j : Slots m} (ne : i≠j) (eq : owner i.val=owner j.val) :
      Dyadic (N.S (owner i.val)) (F (p m (f i).val)) ∧
      owner (f i).val=owner (f j).val := by
    obtain ⟨v,l,g⟩ := spot i
    have r := spot j
    rw [←eq] at r
    obtain ⟨a,b⟩ := same_gap (f i).isLt (f j).isLt (fun e => ne (inj (Fin.ext e))) v l g r
    exact ⟨by rw [←a];exact tileF v,
      owner_seed (op_range (f i).isLt) (op_range (f j).isLt) (a.symm.trans b)⟩
  have stable : Stable f := by
    intro i j e
    by_cases ne : i=j
    · rw [ne]
    exact (move ne e).2
  have counts := preserve inj (fun i => count (owner i.val)) (stable.le inj)
  have route (a : Nat) (ha : a<2*m+3) :
      ∃ b<2*m+3, count b=count a ∧ Dyadic (N.S a) (F (seed m b)) := by
    have r := pair_len a
    let i := group m ha ⟨0,by omega⟩
    let j := group m ha ⟨1,by omega⟩
    have oi : owner i.val=a := owner_group _ _
    have oj : owner j.val=a := owner_group _ _
    have no : i≠j := fun q=>Nat.zero_ne_one (congrArg Fin.val (group_inj ha q))
    have l := (move no (oi.trans oj.symm)).1
    rw [oi] at l
    exact ⟨_,op_range (f i).isLt,by rw [←counts i,oi],l⟩
  obtain ⟨a,_,x,g⟩ := route 0 (by omega)
  obtain ⟨b,_,y,r⟩ := route 1 (by omega)
  obtain ⟨d,_,z,q⟩ := route 2 (by omega)
  have A : a=0 := by
    unfold count at x
    repeat' split at x
    all_goals omega
  have B : b=1 := by
    unfold count at y
    repeat' split at y
    all_goals omega
  have D : d=2 := by
    unfold count at z
    repeat' split at z
    all_goals omega
  subst a b d
  refine ⟨g,r,q,?_⟩
  intro j hj
  obtain ⟨k,hk,e,p⟩ := route (j+3) (by omega)
  have l : 3≤k := by
    unfold count at e
    repeat' split at e
    all_goals omega
  exact ⟨k-3,by omega,by simpa [seed,show k≠0 by omega,show k≠1 by omega,show k≠2 by omega] using p⟩
end Fixed.Tri
