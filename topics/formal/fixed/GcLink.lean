import GcTwins
namespace Fixed.Tri
open Low Ratios
variable {m i x y j k a b n w : Nat} {N : Net}

theorem home (g : N.Run Gate m) (ok : N.Has m) (hi : i<m) :
    ∃ t<m, P t=N.Z i := by
  obtain ⟨f,_,u⟩:=cover (fun i : Fin m=>P i.val) (fun j=>N.Z j.val)
    (fun _ _ h => Fin.ext (P_inj h))
    (by
      intro t
      obtain ⟨k,z,h⟩ := assign_link g ok t.isLt
      exact ⟨⟨k,z⟩,h⟩)
  exact ⟨_,(f ⟨i,hi⟩).isLt,u ⟨i,hi⟩⟩

theorem perm3 {u v t w z a : Nat} (e : [u,v,t].Perm [w,z,a]) (ne : u≠w) :
    (u=z ∧ (v=w ∧ t=a ∨ v=a ∧ t=w)) ∨ (u=a ∧ (v=w ∧ t=z ∨ v=z ∧ t=w)) := by
  have two {i j} (p : [v,t].Perm [i,j]) : v=i ∧ t=j ∨ v=j ∧ t=i := by
    have m := p.subset (a:=v) (by simp)
    simp at m
    rcases m with rfl|rfl
    · left;exact ⟨rfl,List.perm_singleton.mp p.cons_inv |> List.cons.inj |> And.left⟩
    right
    have r := List.perm_singleton.mp (p.trans (List.Perm.swap _ _ _)).cons_inv
    exact ⟨rfl,(List.cons.inj r).1⟩
  have m:=e.subset (a:=u) (by simp)
  simp [ne] at m
  rcases m with rfl|rfl
  · exact Or.inl ⟨rfl,two (e.trans (.swap _ _ _)).cons_inv⟩
  exact Or.inr ⟨rfl,two ((e.trans (.cons _ (.swap _ _ _))).trans (.swap _ _ _)).cons_inv⟩

theorem pairNear (gap : 3*B₀ m<x)
    (e : (Four a x b y).Perm [w,w,j,j+c]) (apart : w+B₀ m<j ∨ j+B₀ m<w) :
    x+c=y ∨ y+c=x := by
  have sz : c<B₀ m := by unfold c B₀ Q;omega
  have h : a=w ∨ a+x=w := by
    have H := e.subset (a:=a) (by simp [Four])
    have J := e.subset (a:=a+x) (by simp [Four])
    simp at H J;omega
  rcases h with rfl|rfl
  · have := perm3 e.cons_inv (by omega)
    omega
  have v : [a,a+x,b,b+y].Perm [a+x,a+x,j,j+c] := e
  have := perm3 ((List.Perm.swap _ _ _).trans v).cons_inv (by omega)
  omega
end Fixed.Tri
