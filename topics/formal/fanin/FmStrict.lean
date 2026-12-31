import FmSort

/-! Convert a valid value-and-time circuit to an ordinary positive
strictly increasing g-addition chain. Only gates no bigger than the
endpoint and no later than the requested deadline can be needed. -/
namespace FanIn.Mixed
open FanIn.Tail

variable {net : Graph} {g d x : Nat} {v : Gate}

private theorem sum_floor {ys : List Nat} (pos : ∀ y∈ys, 0<y) :
    ys.length≤ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have := pos _ (List.mem_cons_self ..)
    have old := ih (fun _ h => pos _ (List.mem_cons_of_mem _ h))
    rw [List.length_cons,List.sum_cons]
    omega

private theorem input_pos (c : Circuit g net) (ready : Ready net d x) : 0<x := by
  induction d generalizing x with
  | zero =>
    rcases ready with e|⟨u,hu,_,tm⟩
    · omega
    · have := (c u hu).1
      omega
  | succ d ih =>
    by_cases e : x=1
    · omega
    obtain ⟨args,lo,_,val,haveAll⟩ := ready.parents c e
    have bound := sum_floor (ys:=args) (fun _ h => ih (haveAll _ h))
    omega

theorem gate_growth (c : Circuit g net) (v : Gate) (hv : v∈net) :
    1<v.value ∧ ∀ y∈v.args, y<v.value := by
  obtain ⟨_,lo,_,val,haveAll⟩ := c v hv
  have pos : ∀ y∈v.args, 0<y := fun _ h => input_pos c (haveAll _ h)
  have size := sum_floor pos
  refine ⟨by omega,?_⟩
  intro y hy
  obtain ⟨left,right,e⟩ := List.mem_iff_append.mp hy
  have l : left.length≤left.sum := by
    apply sum_floor
    intro z hz
    exact pos z (by rw [e]; simp [hz])
  have r : right.length≤right.sum := by
    apply sum_floor
    intro z hz
    exact pos z (by rw [e]; simp [hz])
  rw [e,List.length_append,List.length_cons] at lo
  rw [e,List.sum_append,List.sum_cons] at val
  omega

/-- A chain starts at 1, ends at x, increases strictly, and lists only
legal fan-in-g gates. Each input occurs in the preceding part of the
chain with a strictly smaller time label (or is the initial unit). -/
structure Strict (g d x : Nat) (chain : Graph) : Prop where
  circuit : Circuit g chain
  inc : (1::outputs chain).Pairwise (fun a b => a<b)
  last : (1::outputs chain).getLast?=some x
  time : ∀ v∈chain, v.time≤d
  earlier : ∀ before v after, chain=before++v::after →
    ∀ y∈v.args, y=1 ∨ ∃ u∈before, u.value=y ∧ u.time<v.time

private theorem in_prefix (c : Circuit g net)
    (sort : List.Pairwise (fun a b : Nat => a<b) (outputs net)) :
    ∀ before v after, net=before++v::after →
      ∀ y∈v.args, y=1 ∨ ∃ u∈before, u.value=y ∧ u.time<v.time := by
  intro before v after eq y hy
  have hv : v∈net := by rw [eq]; simp
  obtain ⟨pos,_,_,_,args⟩ := c v hv
  have lower := (gate_growth c v hv).2 y hy
  rcases args _ hy with u|⟨z,hz,val,t⟩
  · exact Or.inl u
  · refine Or.inr ⟨z,?_,val,by omega⟩
    rw [eq,List.mem_append] at hz
    rcases hz with old|later
    · exact old
    · rw [eq,outputs,List.map_append,List.map_cons] at sort
      have above := (List.pairwise_cons.mp (List.pairwise_append.mp sort).2.1).1
      rcases List.mem_cons.mp later with e|mem
      · subst z
        omega
      · have := above _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
        omega

private theorem last_of_max {ys : List Nat}
    (sorted : ys.Pairwise (fun a b => a<b)) (mem : x∈ys) (high : ∀ y∈ys, y≤x) :
    ys.getLast?=some x := by
  obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp mem
  subst ys
  cases right with
  | nil => exact List.getLast?_eq_some_iff.mpr ⟨_,rfl⟩
  | cons a right =>
    have lo := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 a
      (List.mem_cons_self ..)
    have := high a (by simp)
    omega


/-- Deduplicate without changing the endpoint or increasing the
deadline. For each repeated value the earliest producer survives. -/
theorem normalize_keep (c : Circuit g net) (ready : Ready net d x) :
    ∃ chain, chain.length≤net.length ∧ Strict g d x chain ∧
      ∀ y≤x, Ready net d y → Ready chain d y := by
  let ok := fun v : Gate => decide (v.value≤x ∧ v.time≤d)
  let selected := net.filter ok
  have spec (v : Gate) : v∈selected ↔ v∈net ∧ v.value≤x ∧ v.time≤d := by
    simp [selected,ok]
  obtain ⟨chain,sub,size,sort,first⟩ := sort_values selected
  have props (v : Gate) (hv : v∈chain) : v∈net ∧ v.value≤x ∧ v.time≤d :=
    (spec v).mp (sub hv)
  have legal : Circuit g chain := by
    intro v hv
    obtain ⟨old,lo,hi⟩ := props _ hv
    obtain ⟨pos,lower,upper,eq,inputs⟩ := c _ old
    refine ⟨pos,lower,upper,eq,?_⟩
    intro y hy
    have less := (gate_growth c v old).2 y hy
    rcases inputs _ hy with e|⟨u,hu,val,t⟩
    · exact Or.inl e
    · obtain ⟨z,hz,same,fast⟩ := first u ((spec u).2 ⟨hu,by omega,by omega⟩)
      exact Or.inr ⟨z,hz,same.trans val,Nat.le_trans fast t⟩
  have inc : (1::outputs chain).Pairwise (fun a b => a<b) := by
    refine List.pairwise_cons.mpr ⟨?_,sort⟩
    intro y hy
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hy
    exact e ▸ (gate_growth legal v hv).1
  have endpt : x∈1::outputs chain := by
    rcases ready with eq|⟨v,hv,val,t⟩
    · simp [eq]
    · obtain ⟨u,hu,same,_⟩ := first _ ((spec v).2 ⟨hv,by omega,t⟩)
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hu,same.trans val⟩)
  have largest : ∀ y∈1::outputs chain, y≤x := by
    intro y hy
    rcases List.mem_cons.mp hy with e|h
    · have := input_pos c ready
      omega
    obtain ⟨v,hv,e⟩ := List.mem_map.mp h
    exact e ▸ (props _ hv).2.1
  refine ⟨chain,Nat.le_trans size (List.length_filter_le ok net),
    ⟨legal,inc,last_of_max inc endpt largest,fun _ h => (props _ h).2.2,in_prefix legal sort⟩,?_⟩

  intro y small source
  rcases source with e|⟨u,hu,val,t⟩
  · exact Or.inl e
  · obtain ⟨z,hz,same,fast⟩ := first u ((spec u).2 ⟨hu,by omega,t⟩)
    exact Or.inr ⟨z,hz,same.trans val,Nat.le_trans fast t⟩

theorem normalize (c : Circuit g net) (ready : Ready net d x) :
    ∃ chain, chain.length≤net.length ∧ Strict g d x chain := by
  obtain ⟨chain,h,strict,_⟩ := normalize_keep c ready
  exact ⟨chain,h,strict⟩

end FanIn.Mixed
