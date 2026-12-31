import GcLink
namespace Fixed.Tri
open Low Ratios

variable {i j m k t x y a b n w : Nat}

theorem anchored (hi : i<m) (remote : Away m n w)
    (line : Four j g₁ k g₂ ⊆ w::zone m i n) :
    j=n ∧ k=r+n := by
  have sz := size₀ m
  have left : Inc (zone m i n) j g₁ :=
    ordinary hi remote (by decide) (Nat.le_trans (by decide : g₁≤g₂) (Nat.le_of_lt sz.2))
      (line (by simp [Four])) (line (by simp [Four]))
  have right : Inc (zone m i n) k g₂ :=
    ordinary hi remote (by decide) (Nat.le_of_lt sz.2)
      (line (by simp [Four])) (line (by simp [Four]))
  constructor
  · refine zone_uni _ _ _ left ⟨?_,?_,by decide⟩
    · simp [zone,link]
    simp [zone,link,Nat.add_comm n g₁]
  refine zone_uni _ _ _ right ⟨?_,?_,by decide⟩
  · simp [zone,link]
  simp [zone,link,show r+n+g₂=r+g₂+n by omega]

theorem strong (hi : i<m) (u : Eight (P i) g₁ g₂ x y) (big : 3*B₀ m<x) :
    x+c=y ∨ y+c=x := by
  obtain ⟨j,k,a,b,w,n,f,p,h⟩ := distant hi u (.inl big)
  obtain ⟨_,sub⟩ := removeOne hi f h p
  obtain ⟨rfl,eq⟩ := anchored hi f sub
  let A := Four j g₁ k g₂
  let L := [e i+j,e i+j+c]
  have display : zone m i j=A++L := by
    unfold A L Four zone
    rw [eq]
    simp [link,show r+j+g₂=r+g₂+j by omega,show e i+j+c=e i+c+j by omega,Nat.add_comm j g₁]
  rw [display] at h
  have g : (w::w::(A++L)).Perm (A++(w::w::L)) := by
    have e := List.perm_append_comm (l₁:=[w,w]) (l₂:=A)
    have t := e.append (List.Perm.refl L)
    rw [List.append_assoc,List.append_assoc] at t
    exact t
  have k := (List.perm_append_left_iff A).mp (h.trans g)
  exact pairNear big k (far_pair (n:=j) hi f (by simp [zone,link]))

theorem no_falseT (hi : i<m) (ht : t<2*m)
    (u : Eight (P i) g₁ g₂ (d m t) (h m t)) : False := by
  have z := strong hi u (by unfold B₀ d Q;omega)
  unfold d h c Q at z;omega

end Fixed.Tri
