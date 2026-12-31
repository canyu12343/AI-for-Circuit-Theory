import ExOddList

/-!
A single certificate on the small-width original transfers to an exact
optimum theorem for the dense padded family. No new separation or graph
hypothesis is required for the much larger target list.
-/

namespace Excess.Pad

variable {n w a k : Nat} {b : Board n} {E : Table n} {s : List (Fin n)}

private def liftedRank (w : Nat) (rank : Nat → Nat) (x : Nat) :=
  if x < 2^w then rank x else x

private theorem keep_old {xs more : List Nat} {rank : Nat → Nat} {x y : Nat}
    (fit : ∀ t ∈ xs, t < 2^w) (sub : xs ⊆ more) (hx : x ∈ xs)
    (hy : Earlier xs rank x y) : Earlier more (liftedRank w rank) x y := by
  rcases hy with root | ⟨mem, lt⟩
  · exact Or.inl root
  · exact Or.inr ⟨sub mem, by simpa [liftedRank, fit x hx, fit y mem] using lt⟩

private theorem keep_new {more : List Nat} {rank : Nat → Nat}
    (sub : extra w a ⊆ more) {x y : Nat}
    (hx : x ∈ extra w a) (hy : y ∈ extra w a) (lt : y < x) :
    Earlier more (liftedRank w rank) x y := by
  have px := (extra_padding w a).large hx
  have py := (extra_padding w a).large hy
  have big := modulus_big w
  exact Or.inr ⟨sub hy, by simp [liftedRank, show ¬ x < 2^w by omega,
    show ¬ y < 2^w by omega, lt]⟩

private theorem new_step {more : List Nat} {rank : Nat → Nat} {x : Nat}
    (sub : extra w a ⊆ more) (hx : x ∈ extra w a) :
    ∃ u v, Earlier more (liftedRank w rank) x u ∧
      Earlier more (liftedRank w rank) x v ∧ Mix x u v := by
  obtain ⟨i, lt, rfl⟩ := mem_extra.mp hx
  by_cases eq : i = 0
  · subst i
    exact ⟨1, 1, Or.inl rfl, Or.inl rfl, first w⟩
  have pos : 0 < i := by omega
  obtain ⟨j, hj, mix⟩ := previous (w := w) pos
  have jmem : multiple w j ∈ extra w a := mem_extra.mpr ⟨j, Nat.lt_trans hj lt, rfl⟩
  have head : multiple w 0 ∈ extra w a := mem_extra.mpr ⟨0, Nat.lt_trans pos lt, rfl⟩
  exact ⟨_, _, keep_new sub hx jmem (multiple_strict hj),
    keep_new sub hx head (multiple_strict pos), mix⟩

theorem grow_recipe (h : Recipe b w s) (a : Nat) :
    Recipe (extend b (extra w a)) (capacity w a) s := by
  obtain ⟨q, rank, planned, fit⟩ := h
  let more := (b.targets ++ extra w a) ++ s.map q
  have old : b.targets ++ s.map q ⊆ more := by
    intro x hx
    simp only [more, List.mem_append] at *
    grind
  have new : extra w a ⊆ more := fun _ hx =>
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))
  have split : ∀ x ∈ more, x ∈ b.targets ++ s.map q ∨ x ∈ extra w a := by
    intro x hx
    simp only [more, List.mem_append] at *
    grind
  refine ⟨q, liftedRank w rank, ?_, ?_⟩
  · intro x hx
    rcases split x hx with base | add
    · obtain ⟨odd, y, z, hy, hz, mix⟩ := planned x base
      exact ⟨odd, y, z, keep_old fit old base hy, keep_old fit old base hz, mix⟩
    · exact ⟨(extra_padding w a).odd x add, new_step new add⟩
  · intro x hx
    rcases split x hx with base | add
    · have wc : w ≤ capacity w a := by unfold capacity period; omega
      exact Nat.lt_of_lt_of_le (fit x base)
        (Nat.pow_le_pow_right (by decide : 0 < 2) wc)
    · exact extra_fits add

/-- With no prescribed graph order or width restriction in the lower
    bound, the original minimum support is still the exact excess. -/
theorem optimum (cert : Certified b E) (small : Small b w)
    (minimum : ∀ s : List (Fin n), s.Nodup → b.accepts s → k ≤ s.length)
    (witness : ∃ s : List (Fin n), s.Nodup ∧ b.accepts s ∧ s.length = k ∧ Recipe b w s)
    (u v : Nat) (hu : 0 < u) (_hv : 0 < v) :
    let a := exponent w u v
    let B := extend b (extra w a)
    let count := B.targets.length
    count = b.targets.length + 2^a ∧
    v * capacity w a ≤ (v + u) * Nat.log2 count ∧
    (∃ l, Legal l ∧ Covers B l ∧ Fits l (capacity w a) ∧ l.length = count + k) ∧
    (∀ l, Legal l → Covers B l → count + k ≤ l.length) := by
  intro a B count
  have card : count = b.targets.length + 2^a := by
    simp [count, B, extend, extra_length]
  have size : 2^a ≤ count := by rw [card]; omega
  obtain ⟨s, nd, _, eq, recipe⟩ := witness
  obtain ⟨l, legal, all, fit, len⟩ := (grow_recipe recipe a).realize
  refine ⟨card, width_bound (ceil_bound w u v hu) count size, ⟨l, legal, all, fit, ?_⟩, ?_⟩
  · exact len.trans (congrArg (fun r => count + r) eq)
  intro p ok done
  by_cases low : p.length ≤ count + n
  · obtain ⟨t, nt, good, _, lim⟩ :=
      padded_extract cert small (extra_padding w a) ok done low
    exact Nat.le_trans (Nat.add_le_add_left (minimum t nt good) count) lim
  · have sub : s ⊆ List.finRange n := fun i _ => List.mem_finRange i
    have cap := nd.length_le_of_subset sub
    rw [List.length_finRange] at cap
    omega

end Excess.Pad
