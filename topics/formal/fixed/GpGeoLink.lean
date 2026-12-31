import GaAsk

namespace Fixed.Tri
variable {i x y n : Nat}

theorem link_sp (i : Nat) : Spaced (link i) := by
  simp [Spaced,link,g₁,g₂,e,c,r,Q]
  omega

private def lower := [0,g₁,r,r+g₂]

private theorem lower_unique : Unique lower := by
  intro x y n a b
  simp only [lower,Inc,List.mem_cons,List.not_mem_nil,or_false,g₁,g₂,r,Q] at a b
  omega

private theorem lower_not (u : x ∈ lower) (v : y ∈ lower) : x+c≠y := by
  simp only [lower,List.mem_cons,List.not_mem_nil,or_false,g₁,g₂,r,Q] at u v
  unfold c Q
  omega

private theorem where_link (a : Inc (link i) x n) :
    (n<14*Q ∧ (Inc lower x n ∨ x=e i ∧ n=c)) ∨
    (14*Q≤n ∧ x∈lower ∧ (x+n=e i ∨ x+n=e i+c)) := by
  have splitit (z : Nat) (h : z∈link i) : z∈lower ∨ z=e i ∨ z=e i+c := by
    simp only [lower,link,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    omega
  have size (z : Nat) (h : z∈lower) : z ≤ 13*Q := by
    simp only [lower,List.mem_cons,List.not_mem_nil,or_false,g₁,g₂,r,Q] at h
    unfold Q
    omega
  have big : 40*Q≤e i := by unfold e Q; omega
  have small : c<14*Q := by decide
  have q : 0<Q := by decide
  have hn := a.2.2
  rcases splitit x a.1 with u|u|u <;> rcases splitit (x+n) a.2.1 with v|v|v
  · exact .inl ⟨by have := size _ v;omega,.inl ⟨u,v,hn⟩⟩
  · exact .inr ⟨by have := size _ u;omega,u,.inl v⟩
  · exact .inr ⟨by have := size _ u;omega,u,.inr v⟩
  · have := size _ v;omega
  · omega
  · exact .inl ⟨by omega,.inr ⟨u,by omega⟩⟩
  · have := size _ v;omega
  · omega
  omega

theorem link_unique (i : Nat) : Unique (link i) := by
  intro x y n a b
  rcases where_link a with ⟨p,q⟩|⟨p,u,q⟩ <;>
    rcases where_link b with ⟨s,t⟩|⟨s,v,t⟩
  · rcases q with q|⟨rfl,rfl⟩ <;> rcases t with t|⟨rfl,h⟩
    · exact lower_unique q t
    · exact False.elim (lower_not q.1 (y:=x+n) q.2.1 (by omega))
    · exact False.elim (lower_not t.1 t.2.1 rfl)
    rfl
  · omega
  · omega
  have f := lower_not u v
  have g := lower_not v u
  omega

#print axioms link_unique
end Fixed.Tri
