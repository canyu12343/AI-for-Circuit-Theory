import SkSlotsBase
import SkLower
import SkSeeds
namespace Single
namespace Plus

theorem remove_many {xs t : List Nat} (nd : xs.Nodup) (sub : xs ⊆ t) :
    ∃ u, t.Perm (xs ++ u) := by
  induction xs generalizing t with
  | nil => exact ⟨t,List.Perm.refl _⟩
  | cons x xs ih =>
    obtain ⟨ne,nu⟩ := List.nodup_cons.mp nd
    have rest : xs ⊆ t.erase x := by
      intro y m
      have dif : y ≠ x := by intro eq; subst y; contradiction
      exact (List.mem_erase_of_ne dif).mpr (sub (List.mem_cons_of_mem _ m))
    obtain ⟨u,h⟩ := ih nu rest
    exact ⟨u,(List.perm_cons_erase (sub List.mem_cons_self)).trans (List.Perm.cons _ h)⟩

theorem pair_rest {l : List Nat} {k : Nat} (h : l.length = 2*k) :
    ∃ r : List Seed, l.Perm (expand r) := by
  induction k generalizing l with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero h
    subst l
    exact ⟨[],List.Perm.refl _⟩
  | succ k ih =>
    match l with
    | [] => simp at h <;> omega
    | [_] => simp at h <;> omega
    | a::b::l =>
      simp only [List.length_cons] at h
      obtain ⟨r,p⟩ := ih (l:=l) (by omega)
      rcases Nat.le_total a b with h | h
      · refine ⟨⟨a,b-a⟩::r,?_⟩
        change (a::b::l).Perm (a::(a+(b-a))::expand r)
        rw [Nat.add_sub_of_le h]
        exact List.Perm.cons _ (List.Perm.cons _ p)
      · refine ⟨⟨b,a-b⟩::r,?_⟩
        change (a::b::l).Perm (b::(b+(a-b))::expand r)
        rw [Nat.add_sub_of_le h]
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ p))

/-- No repeated anchor or repeated mate, and no mate is an anchor. -/
theorem pick_distinct {xs : List Nat} (nd : xs.Nodup) (f : Nat → Nat)
    (side : ∀ x ∈ xs, x + f x ∉ xs)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, x+f x = y+f y → x = y) :
    (expand (xs.map fun x => ⟨x,f x⟩)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have sb : xs ⊆ x::xs := fun _ m => List.mem_cons_of_mem _ m
    have tail := ih nd (fun y m e => side _ (sb m) (sb e))
      (fun y m z w => inj _ (sb m) _ (sb w))
    let r : List Seed := xs.map fun y => ⟨y,f y⟩
    have d : x+f x ∉ x::xs := side _ List.mem_cons_self
    have desc : ∀ u ∈ expand r, ∃ y ∈ xs, u=y ∨ u=y+f y := by
      intro u m
      obtain ⟨s,v,h⟩ := List.mem_flatMap.mp m
      obtain ⟨y,p,rfl⟩ := List.mem_map.mp v
      exact ⟨y,p,by simpa [Seed.bits] using h⟩
    change (x::(x+f x)::expand r).Nodup
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,tail⟩⟩
    · intro m
      rcases List.mem_cons.mp m with e|m
      · exact d (List.mem_cons.mpr (Or.inl e.symm))
      obtain ⟨y,p,h⟩ := desc _ m
      rcases h with rfl | e
      · exact ne p
      · exact side _ (sb p) (List.mem_cons.mpr (Or.inl e.symm))
    · intro m
      obtain ⟨y,p,h⟩ := desc _ m
      rcases h with e | e
      · exact d (sb (e.symm ▸ p))
      · exact ne ((inj x List.mem_cons_self y (sb p) e).symm ▸ p)

#print axioms pick_distinct
end Plus
end Single
