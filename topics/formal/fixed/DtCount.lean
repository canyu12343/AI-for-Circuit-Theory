import DtTrim

namespace Fixed.Two

variable {P : Plan} {A : Labels} {X : Nat → Tip} {ts us : List Int} {w : Nat}
  {t : Int} {e : Pair} {E : Int → Pair}

def gaps (P : Plan) (X : Nat → Tip) := (List.range P.n).map (fun i => (X (i+1)).n)

private theorem gap_mem (a : Normal P A X) {i : Nat} (l : i≤P.n) (u : 2<(X i).n) :
    (X i).n∈gaps P X := by
  have n : i≠0 := by
    rintro rfl
    rw [a.root] at u
    exact (by decide : ¬2<Tip.one.n) u
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by rw [show i-1+1=i by omega]⟩

theorem Reserved.both (a : Normal P A X) (h : Reserved P A X w t e) (u : 0<dist e) :
    lo e∈gaps P X ∧ hi e∈gaps P X := by
  obtain ⟨_,l,j,r,_,z⟩ := h.placed u
  subst e
  simp only [lo,hi] at *
  have m := gap_mem a (P.valid _ r).1 (by omega)
  have n := gap_mem a (P.valid _ r).2 (by omega)
  rcases Nat.le_total (X (P.left j)).n (X (P.right j)).n with v|v
  · rw [Nat.min_eq_left v,Nat.max_eq_right v]
    exact ⟨m,n⟩
  rw [Nat.min_eq_right v,Nat.max_eq_left v]
  exact ⟨n,m⟩

theorem Trim.terminals (h : Trim E ts us) (r : ∀ t∈ts, Reserved P A X w t (E t)) :
    us.length≤P.m := by
  have sub : us ⊆ (List.range P.m).map A.last := by
    intro u m
    obtain ⟨_,_,j,b,v,_⟩ := (r u (h.sub m)).placed (h.active u m)
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr b,v⟩
  simpa using h.clean.length_le_of_subset sub

/-- The smallest retained right endpoint has a strictly smaller source
    gap available. This gives one more actual gate than retained edges. -/
theorem Trim.sources (h : Trim E ts us) (a : Normal P A X)
    (r : ∀ t∈ts, Reserved P A X w t (E t)) : us.length≤P.n-1 := by
  let vs := us.map fun t => hi (E t)
  by_cases z : vs=[]
  · have l : us=[] := by simpa [vs] using z
    rw [l,List.length_nil]
    exact Nat.zero_le _
  obtain ⟨u,m,eq⟩ := List.mem_map.mp (show vs.min z∈vs from List.min_mem z)
  have d := h.active u m
  have b : lo (E u)<vs.min z := by
    rw [←eq]
    unfold lo hi
    unfold dist delta at d
    omega
  have nd : (lo (E u)::vs).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,h.uniq⟩
    intro k
    exact (Nat.not_le_of_gt b) (List.min_le_of_mem k)
  have subset : lo (E u)::vs ⊆ gaps P X := by
    intro n k
    rcases List.mem_cons.mp k with e|v
    · rw [e]
      exact ((r _ (h.sub m)).both a d).1
    obtain ⟨y,p,rfl⟩ := List.mem_map.mp v
    exact ((r _ (h.sub p)).both a (h.active _ p)).2
  have c := nd.length_le_of_subset subset
  simp only [vs,gaps,List.length_cons,List.length_map,List.length_range] at c
  omega

def Plan.capacity (P : Plan) := min (P.n-1) P.m

theorem Plan.half (P : Plan) : P.capacity≤(P.K-1)/2 := by
  unfold Plan.K Plan.capacity
  omega

theorem Trim.size (h : Trim E ts us) (a : Normal P A X)
    (r : ∀ t∈ts, Reserved P A X w t (E t)) : us.length≤P.capacity :=
  Nat.le_min.mpr ⟨h.sources a r,h.terminals r⟩

#print axioms Trim.size
end Fixed.Two
