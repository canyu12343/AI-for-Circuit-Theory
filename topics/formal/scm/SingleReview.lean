import SkGridBits
import SkThreshold

namespace Single.SimpleGraph
variable (G : SimpleGraph)

/-- The decision reduction keeps a single scalar with explicitly bounded binary encoding. -/
theorem main (k : Nat) :
    let t := G.targets G.depth
    (0 < ds t ∧ ds t % 2 = 1 ∧ ds t < dot G.bitLimit) ∧
    t.length = 2^G.depth ∧ 3*G.m ≤ 2^G.depth ∧ 2^G.depth < 6*G.m ∧
    (∀ n (c : Circuit n) (o : Nat), o ≤ n → c.value o = ds t → G.depth ≤ c.level o) ∧
    ((∃ vs, G.Covers vs ∧ vs.length ≤ k) ↔ ∃ n ≤ G.cap k, Solves t G.depth n) ∧
    ((∃ vs, G.Covers vs ∧ vs.length ≤ k) ↔ ∃ n ≤ G.cap k, Builds t G.depth n) :=
  ⟨G.scalar,G.length G.depth_bounds.1,G.depth_bounds.1,G.depth_bounds.2,
   fun _ c _ out eq => G.depth_forced G.depth_bounds.1 c out eq,G.reduction k,G.reduction_sync k⟩

/-- No external optimality premise is required for the existence of an attaining cover. -/
theorem minimum : ∃ vs, G.Covers vs ∧ ∀ w, G.Covers w → vs.length ≤ w.length := by
  have seed : G.Covers ((List.range G.m).map G.first) := by
    intro i h
    exact Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)
  suffices ∀ k : Nat, (∃ w, G.Covers w ∧ w.length ≤ k) →
      ∃ vs, G.Covers vs ∧ ∀ w, G.Covers w → vs.length ≤ w.length from
    this _ ⟨_,seed,Nat.le_refl _⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨w,c,h⟩
    exact ⟨w,c,fun _ _ => Nat.le_trans h (Nat.zero_le _)⟩
  | succ k ih =>
    rintro ⟨w,c,h⟩
    by_cases low : ∃ u, G.Covers u ∧ u.length ≤ k
    · exact ih low
    refine ⟨w,c,?_⟩
    intro u e
    have ne : ¬ u.length ≤ k := fun le => low ⟨u,e,le⟩
    omega

theorem exact_cost :
    ∃ vs, G.Covers vs ∧ (∀ w, G.Covers w → vs.length ≤ w.length) ∧
      Builds (G.targets G.depth) G.depth (G.cap vs.length) ∧
      ∀ n, Solves (G.targets G.depth) G.depth n → G.cap vs.length ≤ n := by
  obtain ⟨w,c,h⟩ := G.minimum
  exact ⟨w,c,h,G.optimum c h⟩

#print axioms main
#print axioms exact_cost
#print axioms decode
#print axioms encode
#print axioms binary
end Single.SimpleGraph
