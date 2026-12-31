import FaPair

namespace Fixed

/-- Two entire copies at the distinguished address list. Each other
    word blocks at most one address, as does each unstructured term. -/
theorem pivot (S : Addresses) {k : Int} {p : List Int} {a b : Term}
    {ws : List Word} {r : List Term}
    (clean : p.Nodup) (inside : S.accepts p) (valid : ∀ w ∈ ws, S.accepts w.addr)
    (different : ∀ w ∈ ws, ∀ i ∈ p, i ∉ w.addr)
    (small : 1+ws.length+r.length < p.length)
    (proper : Proper k (twoWords p a b (ws.flatMap Word.terms ++ r)))
    (short : (twoWords p a b (ws.flatMap Word.terms ++ r)).length ≤ 128)
    (zero : score k (twoWords p a b (ws.flatMap Word.terms ++ r))=0) :
    a.exp=b.exp ∧ a.pos≠b.pos ∧ score k (ws.flatMap Word.terms ++ r)=0 := by
  have v : ∀ w ∈ (Word.mk b p :: ws), S.accepts w.addr := by
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact inside
    exact valid w m
  obtain ⟨i,m,mapped,alone⟩ := S.free_address (r:=r) a clean inside v
    (by rw [List.length_cons]; omega)
  refine pivot_at m proper short zero ?_
  intro z n hit
  rcases List.mem_append.mp n with u|u
  · obtain ⟨j,mj,rfl⟩ := List.mem_map.mp u
    obtain ⟨ne,jp⟩ := clean.mem_erase_iff.mp mj
    exact ne (S.single_unique (inside j jp) (inside i m)
      (a:=a) (b:=a.atAddr i)
      (by exact ⟨hit.2,hit.1⟩) (by unfold near; omega))
  rcases List.mem_append.mp u with u|u
  · obtain ⟨j,mj,rfl⟩ := List.mem_map.mp u
    obtain ⟨ne,jp⟩ := clean.mem_erase_iff.mp mj
    exact ne (mapped (Word.mk b p) (by simp) j jp hit).symm
  rcases List.mem_append.mp u with u|u
  · obtain ⟨w,mw,mu⟩ := List.mem_flatMap.mp u
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mu
    have e := mapped w (List.mem_cons_of_mem _ mw) j mj hit
    exact different w mw i m (e.symm ▸ mj)
  exact alone z u hit

theorem length_terms {ws : List Word} {n : Nat} (len : ∀ w ∈ ws, w.addr.length ≤ n) :
    (ws.flatMap Word.terms).length ≤ n*ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have a := len w (by simp)
    have b := ih (fun t m => len t (by simp [m]))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have c : w.terms.length=w.addr.length := List.length_map _
    omega

theorem length_twoWords (p : List Int) (a b : Term) (tail : List Term) :
    (twoWords p a b tail).length = 2*p.length + tail.length := by
  simp only [twoWords,Word.terms,List.length_append,List.length_map]
  omega

/-- The 32-address guard against up to two other words of at most eight
    addresses each and an unstructured sum of at most 26 signed powers. -/
theorem guard (S : Addresses) {k : Int} {p : List Int} {a b : Term}
    {ws : List Word} {r : List Term}
    (plen : p.length = 32) (clean : p.Nodup) (inside : S.accepts p)
    (valid : ∀ w ∈ ws, S.accepts w.addr)
    (different : ∀ w ∈ ws, ∀ i ∈ p, i ∉ w.addr)
    (few : ws.length ≤ 2) (tiny : ∀ w ∈ ws, w.addr.length ≤ 8)
    (cap : r.length ≤ 26)
    (proper : Proper k (twoWords p a b (ws.flatMap Word.terms ++ r)))
    (zero : score k (twoWords p a b (ws.flatMap Word.terms ++ r))=0) :
    a.exp=b.exp ∧ a.pos≠b.pos ∧ score k (ws.flatMap Word.terms ++ r)=0 := by
  refine pivot S clean inside valid different (by omega) proper ?_ zero
  have := length_terms tiny
  rw [length_twoWords,List.length_append]
  omega

/-- The two test copies of D cancel exactly, leaving at most six short
    words for the independent three-letter argument. -/
theorem cancelD (S : Addresses) {k : Int} {d : List Int} {a b : Term}
    {ws : List Word}
    (dlen : d.length = 8) (clean : d.Nodup) (inside : S.accepts d)
    (valid : ∀ w ∈ ws, S.accepts w.addr)
    (different : ∀ w ∈ ws, ∀ i ∈ d, i ∉ w.addr)
    (few : ws.length ≤ 6) (tiny : ∀ w ∈ ws, w.addr.length ≤ 3)
    (proper : Proper k (twoWords d a b (ws.flatMap Word.terms)))
    (zero : score k (twoWords d a b (ws.flatMap Word.terms))=0) :
    a.exp=b.exp ∧ a.pos≠b.pos ∧ score k (ws.flatMap Word.terms)=0 := by
  have q : (twoWords d a b (ws.flatMap Word.terms)).length ≤ 128 := by
    have := length_terms tiny
    rw [length_twoWords]
    omega
  have u := pivot (ws:=ws) (r:=[]) (a:=a) (b:=b) (k:=k)
    S clean inside valid different (by simp; omega)
    (by simpa using proper) (by simpa using q) (by simpa using zero)
  simpa using u

#print axioms pivot
#print axioms guard
#print axioms cancelD
end Fixed
