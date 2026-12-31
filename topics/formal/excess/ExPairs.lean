import ExBase

/-! Budget counting, including diagonal pairs and repeated occurrences. -/

namespace Excess

variable {n : Nat} {b : Board n} {l : Program}

theorem helper_iff {x : Nat} :
    x ∈ helpers b l ↔ x ∈ labels l ∧ ¬ Ordinary b x := by
  simp [helpers, Ordinary]

private theorem split_length (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    cases hx : p x <;> simp [hx] <;> omega

/-- A repeated target only consumes budget. A repeated helper may be counted
    repeatedly, so a program normalization theorem is not required here. -/
theorem helper_budget (d : Layout b) (all : Covers b l) :
    b.targets.length + (helpers b l).length ≤ l.length := by
  let p := fun x => decide (x ∉ 1 :: b.targets)
  have cover : b.targets ⊆ (labels l).filter (fun x => !(p x)) := by
    intro x hx
    exact List.mem_filter.mpr ⟨all hx, by simp [p, hx]⟩
  have a := d.distinct.length_le_of_subset cover
  have h := split_length p (labels l)
  have e : (labels l).length = l.length := by simp [labels]
  change b.targets.length + ((labels l).filter p).length ≤ l.length
  omega

/-- A local, per-pair restriction. No cardinality bound on the program is
    included. It will be deduced separately from arithmetic separation. -/
def PairLimit (b : Board n) (l : Program) : Prop :=
  ∀ h j u v w, PairHit b l h j u → PairHit b l h j v → PairHit b l h j w →
    u = v ∨ u = w ∨ v = w

private theorem cover_two (P : Nat → Prop)
    (small : ∀ u v w, P u → P v → P w → u = v ∨ u = w ∨ v = w) :
    ∃ bad : List Nat, bad.length ≤ 2 ∧ ∀ c, P c → c ∈ bad := by
  by_cases h : ∃ u, P u
  · obtain ⟨u, hu⟩ := h
    by_cases k : ∃ v, P v ∧ u ≠ v
    · obtain ⟨v, hv, hne⟩ := k
      refine ⟨[u, v], by simp, ?_⟩
      intro c hc
      rcases small u v c hu hv hc with e | e | e
      · exact False.elim (hne e)
      · simp [e]
      · simp [e]
    · refine ⟨[u], by simp, ?_⟩
      intro c hc
      by_cases he : u = c
      · simp [he]
      · exact False.elim (k ⟨c, hc, he⟩)
  · exact ⟨[], by decide, fun c hc => False.elim (h ⟨c, hc⟩)⟩

private theorem cover_row (small : PairLimit b l) (h : Nat) (hs : List Nat) :
    ∃ bad : List Nat, bad.length ≤ 2 * hs.length ∧
      ∀ j ∈ hs, ∀ c, PairHit b l h j c → c ∈ bad := by
  induction hs with
  | nil => exact ⟨[], by decide, by simp⟩
  | cons j t ih =>
    obtain ⟨d, hd, cov⟩ := cover_two (PairHit b l h j) (small h j)
    obtain ⟨f, hf, prev⟩ := ih
    refine ⟨d ++ f, by simp only [List.length_append, List.length_cons]; omega, ?_⟩
    intro k hk c hit
    apply List.mem_append.mpr
    rcases List.mem_cons.mp hk with rfl | hm
    · exact Or.inl (cov c hit)
    · exact Or.inr (prev k hm c hit)

/-- The new row for h covers h with itself and h with every later label.
    This proves twice the triangular number without a division by two. -/
theorem cover_pairs (small : PairLimit b l) (hs : List Nat) :
    ∃ bad : List Nat, bad.length ≤ hs.length * (hs.length + 1) ∧
      ∀ h ∈ hs, ∀ j ∈ hs, ∀ c, PairHit b l h j c → c ∈ bad := by
  induction hs with
  | nil => exact ⟨[], by decide, by simp⟩
  | cons h t ih =>
    obtain ⟨d, hd, cov⟩ := cover_row small h (h :: t)
    obtain ⟨f, hf, prev⟩ := ih
    refine ⟨d ++ f, ?_, ?_⟩
    · have eq : (t.length + 1) * (t.length + 1 + 1) =
          2 * (t.length + 1) + t.length * (t.length + 1) := by grind
      simp only [List.length_cons] at hd
      simp only [List.length_append, List.length_cons, eq]
      omega
    · intro i hi j hj c hit
      apply List.mem_append.mpr
      rcases List.mem_cons.mp hi with rfl | him
      · exact Or.inl (cov j hj c hit)
      rcases List.mem_cons.mp hj with rfl | hjm
      · exact Or.inl (cov i hi c hit.flip)
      · exact Or.inr (prev i him j hjm c hit)

end Excess
