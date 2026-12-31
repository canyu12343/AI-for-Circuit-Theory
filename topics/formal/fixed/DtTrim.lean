import DtHardware

namespace Fixed.Two

variable {ts us : List Int} {E : Int → Pair}

/-- Keep just the widest selected interval ending at each right endpoint.
    The discarded intervals are contained in the ones that remain. -/
structure Trim (E : Int → Pair) (ts us : List Int) : Prop where
  sub : us ⊆ ts
  uniq : (us.map (fun t => hi (E t))).Nodup
  active : ∀ t∈us, 0<dist (E t)
  all : ∀ t∈ts, 0<dist (E t) →
    ∃ u∈us, hi (E u)=hi (E t) ∧ lo (E u)≤lo (E t)

theorem trim (E : Int → Pair) (ts : List Int) : ∃ us, Trim E ts us := by
  induction ts with
  | nil => exact ⟨[],by simp,by simp,by simp,by simp⟩
  | cons t ts ih =>
    obtain ⟨us,h⟩ := ih
    by_cases z : 0<dist (E t) → ∃ u∈us, hi (E u)=hi (E t) ∧ lo (E u)≤lo (E t)
    · refine ⟨us,fun a m => List.mem_cons.mpr (.inr (h.sub m)),h.uniq,h.active,?_⟩
      intro a m
      rcases List.mem_cons.mp m with rfl|m
      · exact z
      exact h.all a m
    have act : 0<dist (E t) := by
      by_cases a : 0<dist (E t)
      · exact a
      exact (z (fun b => (a b).elim)).elim
    let vs := us.filter (fun a => hi (E a)≠hi (E t))
    have mv : ∀ a, a∈vs ↔ a∈us ∧ hi (E a)≠hi (E t) := by intro a;simp [vs]
    refine ⟨t::vs,?_,?_,?_,?_⟩
    · intro a m
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      exact List.mem_cons.mpr (.inr (h.sub ((mv a).mp m).1))
    · rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_,h.uniq.sublist (List.filter_sublist.map _)⟩
      intro m
      obtain ⟨a,u,e⟩ := List.mem_map.mp m
      exact ((mv a).mp u).2 e
    · intro a m
      rcases List.mem_cons.mp m with rfl|m
      · exact act
      exact h.active a ((mv a).mp m).1
    intro a m p
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,rfl,Nat.le_refl _⟩
    obtain ⟨u,mu,e,k⟩ := h.all a m p
    by_cases b : hi (E u)=hi (E t)
    · have less : lo (E t)<lo (E u) :=
        Nat.lt_of_not_le (fun l => z (fun _ => ⟨u,mu,b,l⟩))
      exact ⟨t,List.mem_cons_self,b.symm.trans e,by omega⟩
    exact ⟨u,List.mem_cons.mpr (.inr ((mv u).mpr ⟨mu,b⟩)),e,k⟩

theorem Trim.clean (h : Trim E ts us) : us.Nodup := by
  exact (List.pairwise_map.mp h.uniq).imp (fun ne eq => ne (congrArg (fun t => hi (E t)) eq))

theorem Trim.keep (h : Trim E ts us) (b : Nat) {t : Int} (m : t∈ts) :
    Keep (sq (base b (us.map E))) (E t).1 (E t).2 := by
  apply sq.on_span
  intro k l r
  have pp : 0<dist (E t) := by unfold dist delta;omega
  obtain ⟨a,ma,e,d⟩ := h.all t m pp
  have mem : ((E a).1,(E a).2)∈us.map E := List.mem_map.mpr ⟨a,ma,rfl⟩
  unfold hi lo at *
  exact sq.covered mem b k (by omega) (by omega)

#print axioms trim
#print axioms Trim.keep
end Fixed.Two
