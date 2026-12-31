import GtAll

namespace Fixed.Tri.Sweep.Ledger
variable {m t i j : Nat} {v : Int}

def requests (m : Nat) :=
  (List.range (4*m+15)).map (C m) ++
  ((List.range m).map P ++ (List.range (2*m)).map (T m))

theorem req_len (m : Nat) : (requests m).length=7*m+15 := by
  simp only [requests,List.length_append,List.length_map,List.length_range]
  omega

private theorem disjoint {a b : List Nat} (ga : Spaced a) (gb : Spaced b)
    (ne : a.length≠b.length) : binary a≠binary b :=
  fun h => ne (congrArg List.length (spaced_eq ga gb h))

theorem req_nd (m : Nat) : (requests m).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.pairwise_map.mpr (List.nodup_range.imp_of_mem ?_),?_,?_⟩
  · intro a b ha hb ne eq
    exact ne (C_inj (List.mem_range.mp ha) (List.mem_range.mp hb) eq)
  · apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (List.nodup_range.imp ?_),
      List.pairwise_map.mpr (List.nodup_range.imp_of_mem ?_),?_⟩
    · exact fun ne eq => ne (P_inj eq)
    · intro a b ha hb ne eq
      exact ne (T_inj (List.mem_range.mp ha) (List.mem_range.mp hb) eq)
    intro v hv u hv' eq; subst u
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,hj,e⟩ := List.mem_map.mp hv'
    exact disjoint (ask_sp (List.mem_range.mp hj)) (link_sp i) (by simp [ask,link]) e
  intro v hv u hv' eq; subst u
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  rcases List.mem_append.mp hv' with h|h
  · obtain ⟨j,_,e⟩:=List.mem_map.mp h
    exact disjoint (link_sp j) (cal_sp (List.mem_range.mp hi)) (by simp [link,cal]) e
  obtain ⟨j,hj,e⟩:=List.mem_map.mp h
  exact disjoint (ask_sp (List.mem_range.mp hj)) (cal_sp (List.mem_range.mp hi))
    (by simp [cal,ask]) e

theorem req_mem :
    v∈requests m ↔ (∃ t<4*m+15,C m t=v) ∨ (∃ i<m,P i=v) ∨ (∃ j<2*m,T m j=v) := by
  simp [requests]

theorem req_covered {N : Net} :
    N.Has m ↔ ∀ v∈requests m,N.Hits m v := by
  constructor
  · intro h v hv
    rcases req_mem.mp hv with ⟨_,a,rfl⟩|⟨_,a,rfl⟩|⟨_,a,rfl⟩
    · exact h.1 _ a
    · exact h.2.1 _ a
    exact h.2.2 _ a
  intro h
  exact ⟨fun t ht => h _ (req_mem.mpr (.inl ⟨t,ht,rfl⟩)),
    fun i hi => h _ (req_mem.mpr (.inr (.inl ⟨i,hi,rfl⟩))),
    fun j hj => h _ (req_mem.mpr (.inr (.inr ⟨j,hj,rfl⟩)))⟩

theorem req_range (hv : v∈requests m) :
    Build.Odd v ∧ 1<v ∧ Build.Fits (peak m+1) v := by
  have := lower_range m
  have := narrow m
  have := B₀_lt m
  rcases req_mem.mp hv with ⟨_,a,rfl⟩|⟨_,a,rfl⟩|⟨_,a,rfl⟩
  · exact ⟨(C_odd _ _).1,(C_odd _ _).2,cap_fits a⟩
  · exact ⟨(P_odd _).1,(P_odd _).2,(P_fit a).widen (by omega)⟩
  exact ⟨(T_odd _ _).1,(T_odd _ _).2,(T_fit a).widen (by omega)⟩

#print axioms req_nd
#print axioms req_range
end Fixed.Tri.Sweep.Ledger
