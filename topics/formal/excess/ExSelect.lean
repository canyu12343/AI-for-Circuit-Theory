import ExPairs

/-! One fixed reference per helper, followed by the disjoint-copy count. -/

namespace Excess

variable {n : Nat} {b : Board n} {l : Program}

private theorem activate (s : List (Fin n)) (hs : s.Nodup) (idx : Option (Fin n)) :
    ∃ t : List (Fin n), s ⊆ t ∧ t.Nodup ∧ t.length ≤ s.length + 1 ∧ Allowed t idx := by
  cases idx with
  | none => exact ⟨s, fun _ h => h, hs, by omega, by simp [Allowed]⟩
  | some i =>
    by_cases h : i ∈ s
    · exact ⟨s, fun _ hr => hr, hs, by omega, by simp [Allowed, h]⟩
    · exact ⟨i :: s, fun _ hr => List.mem_cons_of_mem i hr,
        List.nodup_cons.mpr ⟨h, hs⟩, by simp, by simp [Allowed]⟩

def Reference (b : Board n) (l : Program) (h : Nat)
    (s : List (Fin n)) (bad : List Nat) : Prop :=
  ∃ d u a, SingleHit b l h d u a ∧ d ∈ bad ∧
    (∀ c, b.touch a = some c → c ∈ bad) ∧ Allowed s (b.index a)

theorem Reference.grow {h : Nat} {s t : List (Fin n)} {bad more : List Nat}
    (ref : Reference b l h s bad) (st : s ⊆ t) (bm : bad ⊆ more) :
    Reference b l h t more := by
  obtain ⟨d, u, a, hit, hd, own, act⟩ := ref
  exact ⟨d, u, a, hit, bm hd, fun c hc => bm (own c hc),
    fun j hj => st (act j hj)⟩

/-- If a helper participates in any one-helper signal gate, one of its real
    gates is selected. Its output copy and any copy touched by the second
    parent are excluded, and at most one global variable is activated. -/
theorem cover_singles (b : Board n) (l : Program) (hs : List Nat) :
    ∃ (s : List (Fin n)) (bad : List Nat), s.Nodup ∧ s.length ≤ hs.length ∧
      bad.length ≤ 2 * hs.length ∧
      ∀ h ∈ hs, ∀ c t a, SingleHit b l h c t a → Reference b l h s bad := by
  induction hs with
  | nil => exact ⟨[], [], by simp⟩
  | cons h rest ih =>
    obtain ⟨s, bad, nd, lim, hbad, prev⟩ := ih
    by_cases used : ∃ d u a, SingleHit b l h d u a
    · obtain ⟨d, u, a, hit⟩ := used
      obtain ⟨t, st, nt, tl, act⟩ := activate s nd (b.index a)
      let more := d :: ((b.touch a).toList ++ bad)
      have bm : bad ⊆ more := fun _ hm =>
        List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hm))
      have mob : more.length ≤ 2 * (h :: rest).length := by
        have one : (b.touch a).toList.length ≤ 1 := by cases b.touch a <;> simp
        simp only [more, List.length_cons, List.length_append]
        omega
      refine ⟨t, more, nt, by simp only [List.length_cons]; omega, mob, ?_⟩
      intro j hj c y f occ
      rcases List.mem_cons.mp hj with rfl | ht
      · exact ⟨d, u, a, hit, List.mem_cons_self, fun _ he =>
          List.mem_cons_of_mem _ (List.mem_append.mpr
            (Or.inl (Option.mem_toList.mpr he))), act⟩
      · exact (prev j ht c y f occ).grow st bm
    · refine ⟨s, bad, nd, by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega, ?_⟩
      intro j hj c t a occ
      rcases List.mem_cons.mp hj with rfl | ht
      · exact False.elim (used ⟨c, t, a, occ⟩)
      · exact prev j ht c t a occ

structure Clean (b : Board n) (l : Program) (s : List (Fin n)) (c : Nat) : Prop where
  range : c < copies n
  pair : ∀ h ∈ helpers b l, ∀ j ∈ helpers b l, ¬ PairHit b l h j c
  one : ∀ h ∈ helpers b l, ∀ t a, SingleHit b l h c t a →
    ∃ d u v, SingleHit b l h d u v ∧ d ≠ c ∧ b.touch v ≠ some c ∧ Allowed s (b.index v)

private theorem exists_outside {m : Nat} (bad : List Nat) (lt : bad.length < m) :
    ∃ c, c < m ∧ c ∉ bad := by
  by_cases h : ∃ c, c < m ∧ c ∉ bad
  · exact h
  · have sub : List.range m ⊆ bad := by
      intro c hc
      by_cases he : c ∈ bad
      · exact he
      · exact False.elim (h ⟨c, List.mem_range.mp hc, he⟩)
    have a := List.nodup_range.length_le_of_subset sub
    rw [List.length_range] at a
    omega

/-- The allocation is existential, with genuine reference gates from l.
    The support of the selected truth assignment has no repeated inputs. -/
theorem allocation (small : PairLimit b l) (lim : (helpers b l).length ≤ n) :
    ∃ (s : List (Fin n)) (c : Nat),
      s.Nodup ∧ s.length ≤ (helpers b l).length ∧ Clean b l s c := by
  obtain ⟨p, hp, pairs⟩ := cover_pairs small (helpers b l)
  obtain ⟨s, q, nd, ls, hq, singles⟩ := cover_singles b l (helpers b l)
  have prod := Nat.mul_le_mul lim (Nat.add_le_add_right lim 1)
  have lt : (p ++ q).length < copies n := by
    rw [List.length_append, copies]
    omega
  obtain ⟨c, range, good⟩ := exists_outside (p ++ q) lt
  have free : c ∉ q := fun h => good (List.mem_append.mpr (Or.inr h))
  refine ⟨s, c, nd, ls, range, ?_, ?_⟩
  · intro h hh j hj occ
    exact good (List.mem_append.mpr (Or.inl (pairs h hh j hj c occ)))
  · intro h hh t a hit
    obtain ⟨d, u, v, ref, hd, own, act⟩ := singles h hh c t a hit
    exact ⟨d, u, v, ref, fun eq => free (eq ▸ hd), fun eq => free (own c eq), act⟩

end Excess
