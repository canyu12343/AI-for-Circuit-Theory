import ExSeparate
import ExSchedule

/-!
Conditional theorems shared by the two MCM reductions. The lower theorem
has no width, depth, or construction restriction. The attaining program
also satisfies the supplied stored-width limit.
-/

namespace Excess

variable {n k w : Nat} {b : Board n} {E : Table n} {l : Program}

structure Certified (b : Board n) (E : Table n) : Prop where
  layout : Layout b
  table : Positions b E
  faces : Triangles b E
  separate : Separation b E

/-- An actual input support is extracted using at most the number of
    auxiliary occurrences in this program, not just the budget k. -/
theorem Certified.extract (cert : Certified b E) (ok : Legal l) (all : Covers b l)
    (limit : l.length ≤ b.targets.length + n) :
    ∃ s : List (Fin n), s.Nodup ∧ b.accepts s ∧
      s.length ≤ (helpers b l).length ∧ b.targets.length + s.length ≤ l.length :=
  extract_core cert.layout ok all (pair_limit cert.layout cert.separate ok)
    (local_rules cert.layout cert.table cert.faces cert.separate) limit

def Attain (b : Board n) (k : Nat) : Prop :=
  ∃ s : List (Fin n), s.Nodup ∧ b.accepts s ∧ s.length ≤ k

def Feasible (b : Board n) (k : Nat) : Prop :=
  ∃ l, Legal l ∧ Covers b l ∧ l.length ≤ b.targets.length + k

def FeasibleAt (b : Board n) (k w : Nat) : Prop :=
  ∃ l, Legal l ∧ Covers b l ∧ Fits l w ∧ l.length ≤ b.targets.length + k

theorem Certified.sound (cert : Certified b E) (allTrue : b.accepts (List.finRange n))
    (yes : Feasible b k) : Attain b k := by
  obtain ⟨l, ok, all, lim⟩ := yes
  by_cases low : k ≤ n
  · obtain ⟨s, nd, good, _, bound⟩ := cert.extract ok all (by omega)
    exact ⟨s, nd, good, by omega⟩
  · exact ⟨List.finRange n, List.nodup_finRange n, allTrue, by simp; omega⟩

theorem Certified.threshold (cert : Certified b E)
    (allTrue : b.accepts (List.finRange n))
    (make : ∀ s : List (Fin n), s.Nodup → b.accepts s → Recipe b w s) :
    (Feasible b k ↔ Attain b k) ∧ (FeasibleAt b k w ↔ Attain b k) := by
  have up : Attain b k → FeasibleAt b k w := by
    rintro ⟨s, nd, good, len⟩
    obtain ⟨l, ok, all, fit, size⟩ := (make s nd good).realize
    exact ⟨l, ok, all, fit, by omega⟩
  have drop : FeasibleAt b k w → Feasible b k := by
    rintro ⟨l, ok, all, _, len⟩
    exact ⟨l, ok, all, len⟩
  exact ⟨⟨cert.sound allTrue, drop ∘ up⟩, ⟨cert.sound allTrue ∘ drop, up⟩⟩

/-- The exact gate count follows already from a local recipe just for a
    minimum support. Its size and the lower bound apply also at k = 0. -/
theorem Certified.optimum (cert : Certified b E)
    (minimum : ∀ s : List (Fin n), s.Nodup → b.accepts s → k ≤ s.length)
    (witness : ∃ s : List (Fin n), s.Nodup ∧ b.accepts s ∧ s.length = k ∧ Recipe b w s) :
    (∃ l, Legal l ∧ Covers b l ∧ Fits l w ∧ l.length = b.targets.length + k) ∧
      (∀ l, Legal l → Covers b l → b.targets.length + k ≤ l.length) := by
  obtain ⟨s, nd, _, eq, recipe⟩ := witness
  obtain ⟨l, ok, all, fit, len⟩ := recipe.realize
  refine ⟨⟨l, ok, all, fit, by omega⟩, ?_⟩
  intro p legal done
  by_cases small : p.length ≤ b.targets.length + n
  · obtain ⟨t, nt, good, _, lim⟩ := cert.extract legal done small
    have h := minimum t nt good
    omega
  · have sub : s ⊆ List.finRange n := fun i _ => List.mem_finRange i
    have cap := nd.length_le_of_subset sub
    rw [List.length_finRange] at cap
    omega

end Excess
