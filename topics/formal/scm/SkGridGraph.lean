import SkGridGraphBase

namespace Single.SimpleGraph
variable (G:SimpleGraph) {D i x v:Nat} {vs:List Nat}

theorem anchor_row (le:3*G.m≤2^D) (hi:i<G.m) :
    (G.grid D).row ((G.grid D).point i 0)=i ∧
    (G.grid D).col ((G.grid D).point i 0)=0:=
  (G.grid D).coordinates (Nat.lt_of_lt_of_le hi (G.room le)) G.positive (.inl rfl)

theorem hit_iff (le:3*G.m≤2^D) (hi:i<G.m) :
    (G.grid D).frame.hit ((G.grid D).point i 0) v ↔ v=G.first i ∨ v=G.second i:=by
  change (v<G.cols ∧ v≠0 ∧ G.incident ((G.grid D).row ((G.grid D).point i 0)) v) ↔ _
  rw [(G.anchor_row le hi).1,incident]
  have:=G.ends i hi
  omega

theorem real_anchor (le:3*G.m≤2^D) (hi:i<G.m) :
    (G.grid D).point i 0∈G.targets D ∧
    (G.grid D).frame.anchor ((G.grid D).point i 0)=true:=by
  refine ⟨(G.full le _).mpr ⟨i,0,Nat.lt_of_lt_of_le hi (G.room le),
    G.positive,.inl rfl,rfl⟩, (G.grid D).anchor_iff.mpr
      ⟨(G.anchor_row le hi).2,G.first i,?_⟩⟩
  exact (G.hit_iff le hi).mpr (.inl rfl)

theorem only_anchor (le:3*G.m≤2^D) (mx:x∈G.targets D)
    (ax:(G.grid D).frame.anchor x=true) :
    ∃i,i<G.m ∧ x=(G.grid D).point i 0:=by
  obtain ⟨co,v,hv⟩:=(G.grid D).anchor_iff.mp ax
  have iv:G.incident ((G.grid D).row x) v:=hv.2.2
  have eq:=((G.grid D).info ((G.full le _).mp mx)).2.2.2
  rw [co] at eq
  exact ⟨_,iv.1,eq⟩

/-- The additional single-cell rows contribute no anchors to the price. -/
theorem count (le:3*G.m≤2^D) :
    (G.grid D).frame.count (G.targets D)=G.m:=by
  let F:=(G.targets D).filter (G.grid D).frame.anchor
  let A:=G.strip D G.m (fun _=>0)
  have fsub:F⊆A:=by
    intro x mx
    obtain ⟨m,h⟩:=List.mem_filter.mp mx
    exact G.strip_mem.mpr (G.only_anchor le m h)
  have asub:A⊆F:=by
    intro x mx
    obtain ⟨i,hi,rfl⟩:=G.strip_mem.mp mx
    exact List.mem_filter.mpr (G.real_anchor le hi)
  have fnd:F.Nodup:=List.Pairwise.filter _ (G.good le).1
  have and0:A.Nodup:=G.strip_clean ⟨G.room le,fun _ _=>G.positive⟩
  exact (Nat.le_antisymm (fnd.length_le_of_subset fsub)
    (and0.length_le_of_subset asub)).trans (G.strip_length (D:=D) (k:=G.m) (f:=fun _=>0))

/-- Board covers are literally vertex covers of the input graph, retaining
    the vertex labels and the size of the list. -/
theorem covers_iff (le:3*G.m≤2^D) :
    (G.grid D).frame.Covers (G.targets D) vs ↔ G.Covers vs:=by
  constructor
  · intro cover i hi
    obtain ⟨m,a⟩:=G.real_anchor le hi
    obtain ⟨v,hv,hit⟩:=cover _ m a
    rcases (G.hit_iff le hi).mp hit with e|e
    · exact .inl (e ▸ hv)
    exact .inr (e ▸ hv)
  intro cover x mx ax
  obtain ⟨i,hi,rfl⟩:=G.only_anchor le mx ax
  rcases cover i hi with f|s
  · exact ⟨_,f,(G.hit_iff le hi).mpr (.inl rfl)⟩
  exact ⟨_,s,(G.hit_iff le hi).mpr (.inr rfl)⟩

theorem slots (le:3*G.m≤2^D) :
    (G.grid D).frame.Slots (G.targets D) (fun v=>3*Grid.ruler G.cols v):=
  Grid.explicit_slots (G.simple (G.rows D)) (G.full le)

theorem spaced (le:3*G.m≤2^D) :
    (G.targets D).Pairwise (fun i j=>i+2≤j ∨ j+2≤i):=
  (G.grid D).spaced_two (G.good le)

/-- In particular the target bit positions have polynomial size in the
    number of edges and the number of numbered columns. -/
theorem bound (le:3*G.m≤2^D) (hx:x∈G.targets D) :
    x<3*((4*(G.cols*G.cols)*G.cols+1)*(2*(G.rows D*G.rows D)*G.rows D)):=by
  obtain ⟨i,j,hi,hj,_,rfl⟩:=(G.full le _).mp hx
  exact Grid.explicit_bound (G.simple (G.rows D)) hi hj

theorem polynomial (hx:x∈G.targets G.depth) :
    x<3*((4*(G.cols*G.cols)*G.cols+1)*(2*((4*G.m)*(4*G.m))*(4*G.m))):=by
  obtain ⟨le,hi⟩:=G.depth_bounds
  have small:G.rows G.depth≤4*G.m:=by unfold rows;omega
  exact Nat.lt_of_lt_of_le (G.bound le hx)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul small small)) small)))

#print axioms count
#print axioms covers_iff
#print axioms slots
#print axioms polynomial
end Single.SimpleGraph
