import ExCircuit

/-! From local monotone wiring to a simultaneous upper solution. -/

namespace Excess.Construction

variable {n w : Nat} {b : Board n} {D : Wiring n} {s : List (Fin n)}
  {c : Nat} {ys : List Nat}

theorem Wired.allTrue (h : Wired b w D) : b.accepts (List.finRange n) := by
  have hc : 0 < copies n := by unfold copies; omega
  have active : ∀ j, j < D.size → D.truth (List.finRange n) 0 j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      apply (h.values _ 0 hc j hj).mpr
      exact Tile.all (h.valid 0 hc j hj)
        (fun a ha => ih a ha (Nat.lt_trans ha hj))
  exact (h.answer _ 0 hc).mp (active _ h.output_lt)

theorem Wired.activate (h : Wired b w D) (hc : c < copies n)
    (sub : b.targets ⊆ ys) (seed : ∀ i ∈ s, Can ys (D.extra i))
    (yes : b.accepts s) : Can ys (b.finish c) := by
  have forward : ∀ j, j < D.size → D.truth s c j → Can ys (D.line c j) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj value
      exact Tile.forward (h.valid c hc j hj) sub seed
        (fun a ha => ih a ha (Nat.lt_trans ha hj)) ((h.values s c hc j hj).mp value)
  rw [← h.finish c hc]
  exact forward _ h.output_lt ((h.answer s c hc).mpr yes)

theorem Wired.sweep (h : Wired b w D) (hc : c < copies n)
    (sub : b.targets ⊆ ys) (finish : Can ys (b.finish c)) :
    ∀ j, j < D.size → Can ys (D.line c j) ∧
      ∀ z, Tile.inside z (D.tile c j) → Can ys z := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    exact Tile.complete (h.valid c hc j hj) sub finish
      (fun a ha => (ih a ha (Nat.lt_trans ha hj)).1)

/-- This proof computes reachability of the true subgraph first. Using
    feedback before that point would not justify the upper bound. -/
theorem Wired.recipe (h : Wired b w D) (lay : Layout b)
    (yes : b.accepts s) : Recipe b w s := by
  let xs := b.targets ++ s.map D.extra
  have sub : b.targets ⊆ xs := fun _ hx => List.mem_append.mpr (Or.inl hx)
  have seed : ∀ i ∈ s, Can xs (D.extra i) := by
    intro i hi
    have a : D.extra i ∈ xs :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, hi, rfl⟩))
    apply (h.extra i).2.2.extend
    intro x hx
    rcases List.mem_cons.mp hx with rfl | inT
    · exact a
    · exact sub inT
  have all : ∀ x ∈ xs, Can xs x := by
    intro x hx
    rcases List.mem_append.mp hx with target | activated
    · rcases h.inventory x target with pub | ⟨c, hc, j, hj, which⟩
      · exact pub.extend sub
      have out := h.activate hc sub seed yes
      have record := h.sweep hc sub out j hj
      rcases which with eq | internal
      · rw [eq]; exact record.1
      · exact record.2 x internal
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp activated
      exact seed i hi
  have paid : 1 ∉ xs := by
    intro h1
    rcases List.mem_append.mp h1 with t | e
    · exact lay.paid t
    obtain ⟨i, _, eq⟩ := List.mem_map.mp e
    exact (h.extra i).1 eq
  obtain ⟨rank, valid⟩ := rank_of_can paid all
  refine ⟨D.extra, rank, valid, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with t | e
  · exact h.fit x t
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp e
  exact (h.extra i).2.1

end Excess.Construction
