import GcWhich
namespace Fixed.Tri
open Low Ratios
open Single (ss)
variable {A B L : List Nat} {w l r : Digits}

def close (x y : Nat) := x≤y+120 ∧ y≤x+120
def Apart (A : List Nat) := A.Pairwise (fun a b=>¬close a b)
def Paid (A L : List Nat) := ∀ x∈A,∃ y∈L,x≤y+60 ∧ y≤x+60

theorem Apart.nd (v : Apart A) : A.Nodup :=
  v.imp (by intro a b h e;exact h (by unfold close;omega))

theorem Apart.sep (v : Apart A) {a b : Nat} (ha : a∈A) (hb : b∈A)
    (t : close a b) : a=b := by
  induction A with
  | nil => contradiction
  | cons k l ih =>
    obtain ⟨q,p⟩ := List.pairwise_cons.mp v
    rcases List.mem_cons.mp ha with rfl|u <;> rcases List.mem_cons.mp hb with rfl|e
    · rfl
    · exact (q _ e t).elim
    · exact (q _ u ⟨t.2,t.1⟩).elim
    exact ih p u e

theorem Apart.pay (nd : Apart A) (p : Paid A L) : A.length≤L.length := by
  have go : ∀ a : Nat,∃ b, a∈A → b∈L ∧ a≤b+60 ∧ b≤a+60 := by
    intro a
    by_cases h:a∈A
    · obtain ⟨b,t⟩:=p _ h
      exact ⟨b,fun _=>t⟩
    exact ⟨0,fun e=>(h e).elim⟩
  obtain ⟨f,h⟩:=Classical.axiomOfChoice go
  have g : (A.map f).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
    intro a b ma mb e z
    have := h a ma;have := h b mb
    exact e (by unfold close;omega)))
  have sub : A.map f ⊆ L := by
    intro k mk
    obtain ⟨a,v,rfl⟩:=List.mem_map.mp mk
    exact (h a v).1
  simpa using g.length_le_of_subset sub

theorem charge (s : ss (w++l)=0) (sz : w.length+l.length≤12)
    (nd : Apart (w.map Prod.snd)) : Paid (w.map Prod.snd) (l.map Prod.snd) := by
  intro e me
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp me
  obtain ⟨p,d,h,z⟩:=closeTo (w:=w++l) (by rw [List.length_append];omega) s a.2
  rw [List.filter_append] at z
  have only : w.filter p = [a] := by
    have ma := d a rfl
    have bound : (w.filter p).map Prod.snd ⊆ [a.2] := by
      intro i u
      obtain ⟨b,n,rfl⟩:=List.mem_map.mp u
      obtain ⟨n,f⟩:=List.mem_filter.mp n
      have q:=h b f
      rw [List.length_append] at q
      exact List.mem_singleton.mpr (nd.sep (List.mem_map_of_mem n)
        (List.mem_map_of_mem t) (by unfold close;omega))
    have unique := (nd.nd.sublist (List.filter_sublist.map Prod.snd)).length_le_of_subset bound
    have m : a∈w.filter p := List.mem_filter.mpr ⟨t,ma⟩
    generalize w.filter p=v at *
    rcases v with _|⟨b,_|u⟩
    · contradiction
    · simp at m;rw [m]
    simp at unique
  by_cases f:l.filter p=[]
  · rw [only,f,List.append_nil] at z;exact (oneNonzero _ z).elim
  obtain ⟨b,g⟩ := List.exists_mem_of_ne_nil _ f
  obtain ⟨mb,v⟩:=List.mem_filter.mp g
  have := h _ v
  rw [List.length_append] at this
  exact ⟨_,List.mem_map_of_mem mb,by omega⟩
end Fixed.Tri
