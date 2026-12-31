import SlRun

namespace Shift.Count

variable {V : Type} {u : V} {op : Nat → V → V → V} {b : Nat}
    {src c d e : List V} {x y z : V} {n m i : Nat}
    {p q : List Token}

theorem Visit.weaken (v : Visit u op b src x c d n p) :
    Visit u op b (z :: src) x c d n p := by
  refine ⟨v.grows,?_,v.clean,v.cost,v.result,v.tag⟩
  intro a ha
  exact (v.whereFrom _ ha).imp_right (fun h => List.mem_cons_of_mem _ h)

theorem Visit.merge (l : Visit u op b src x c d n p)
    (r : Visit u op b src y d e m q) (hi : i < b)
    (absent : op i x y ∉ c) (fresh : op i x y ∉ src) :
    Visit u op b (op i x y :: src) (op i x y) c (op i x y :: e)
      (n+m+1) (p ++ q ++ [(true,i)]) := by
  have incl : ∀ v ∈ e, v ∈ c ∨ v ∈ src := by
    intro a ha
    rcases r.whereFrom _ ha with h|h
    · exact l.whereFrom _ h
    · exact Or.inr h
  have lc := l.cost
  have rc := r.cost
  refine ⟨fun {_} h => List.mem_cons_of_mem _ (r.grows (l.grows h)),?_,?_,?_,?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with h|h
    · exact Or.inr (List.mem_cons.mpr (Or.inl h))
    · exact (incl _ h).imp_right (fun hh => List.mem_cons_of_mem _ hh)
  · refine List.nodup_cons.mpr ⟨?_,r.clean⟩
    intro h
    exact (incl _ h).elim absent fresh
  · simp only [List.length_cons]
    omega
  · intro stack
    rw [run_seq, run_seq, l.result, r.result]
    rfl
  · intro a ha j k trail ht
    simp only [List.length_cons] at ha
    have hr := r.tag a (by omega) _ _ _ (pref_g hi ht)
    have hl := l.tag a (by omega) _ _ _ hr
    rw [show n+m+1+j = n+(m+(j+1)) by omega,
        show n+m+1+1+k = n+1+(m+1+k) by omega]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hl

theorem visit_any (h : Reach u op b src) (hx : x ∈ u :: src) (hc : c.Nodup) :
    ∃ d n p, Visit u op b src x c d n p := by
  classical
  induction h generalizing x c with
  | empty =>
    have hu : x = u := by simpa using hx
    obtain ⟨p,v⟩ := cached u op b (xs := []) hc (x := x) (by simp [hu])
    exact ⟨_,_,p,v⟩
  | @step l y z t _ hy hz ht ih =>
    by_cases h0 : x ∈ u :: c
    · obtain ⟨p,v⟩ := cached u op b (xs := op t y z :: l) hc h0
      exact ⟨_,_,p,v⟩
    by_cases h1 : x ∈ u :: l
    · obtain ⟨d,n,p,v⟩ := ih h1 hc
      exact ⟨d,n,p,v.weaken⟩
    have e : x = op t y z := by
      simp only [List.mem_cons] at hx h1
      exact hx.resolve_left (fun a => h1 (Or.inl a)) |>.resolve_right (fun a => h1 (Or.inr a))
    subst x
    obtain ⟨d,n,p,v⟩ := ih hy hc
    obtain ⟨e,m,q,w⟩ := ih hz v.clean
    exact ⟨_,_,_,v.merge w ht (fun hh => h0 (List.mem_cons_of_mem _ hh))
                                (fun hh => h1 (List.mem_cons_of_mem _ hh))⟩

end Shift.Count
