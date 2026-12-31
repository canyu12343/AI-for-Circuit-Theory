import SqPackAtoms
namespace Single.Square.Web

variable {W : Web} {F : Nat → List Nat} {t xs ys zs : List Nat}

theorem union_unique (d : Apart xs ys) (a : xs.Nodup) (b : ys.Nodup) :
    (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨a,b,?_⟩
  rintro i h _ m rfl
  exact d i h m

theorem sub_of_full (s : xs ⊆ ys) (d : xs.Nodup)
    (e : xs.length = ys.length) : ys ⊆ xs := by
  intro i h
  by_cases mem : i∈xs
  · exact mem
  have nd : (i::xs).Nodup := List.nodup_cons.mpr ⟨mem,d⟩
  have sub : i::xs ⊆ ys := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h
    exact s hj
  have p := nd.length_le_of_subset sub
  simp only [List.length_cons] at p
  omega

structure Twin (W : Web) (F : Nat → List Nat) (xs ys : List Nat) (v : Nat) : Prop where
  range : v < W.m
  left : xs.length = 2
  right : ys.length = 2
  fst : xs ⊆ F v
  snd : ys ⊆ F v
  fills : F v ⊆ xs ++ ys

theorem Realized.twin (R : W.Realized t F) (sx : xs ⊆ t) (sy : ys ⊆ t)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (lo : 2≤xs.length) (d : Apart xs ys) (h : Related xs ys) :
    ∃ v, Twin W F xs ys v := by
  obtain ⟨v,hv,a,b⟩ := R.tile sx sy nx lo d h
  obtain ⟨len,_,_⟩ := R.four hv
  have nd := union_unique d nx ny
  have sub : xs ++ ys ⊆ F v := by
    intro i m
    exact (List.mem_append.mp m).elim (fun h => a h) (fun h => b h)
  have top := nd.length_le_of_subset sub
  have e := h.len
  rw [List.length_append] at top
  exact ⟨v,hv,by omega,by omega,a,b,sub_of_full sub nd (by rw [List.length_append];omega)⟩

theorem Realized.no_three (R : W.Realized t F)
    (sx : xs ⊆ t) (sy : ys ⊆ t) (sz : zs ⊆ t)
    (nx : xs.Nodup) (lo : 2≤xs.length)
    (nd : ys.Nodup) (ns : zs.Nodup)
    (a : Apart xs ys) (b : Apart xs zs) (c : Apart ys zs)
    (p : Related xs ys) (q : Related xs zs) : False := by
  obtain ⟨v,d⟩ := R.twin sx sy nx nd lo a p
  obtain ⟨w,e⟩ := R.twin sx sz nx ns lo b q
  have eq := R.only d.range e.range d.fst e.fst nx lo
  subst w
  have nil : zs = [] := by
    cases zs with
    | nil => rfl
    | cons j l =>
      have r := d.fills (e.snd (List.mem_cons_self (a:=j)))
      rcases List.mem_append.mp r with h|h
      · exact (b j h List.mem_cons_self).elim
      exact (c j h List.mem_cons_self).elim
  have := e.right
  rw [nil] at this
  contradiction

#print axioms Realized.twin
#print axioms Realized.no_three
end Single.Square.Web
