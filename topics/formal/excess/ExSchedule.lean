import ExBase

/-!
Upper certificates are local ranks on requested words and one additional
label per paid input. A rank proof is checked on each word separately.
No implementation, global schedule or optimal solution is assumed.
-/

namespace Excess

variable {n : Nat} {b : Board n} {s : List (Fin n)} {w : Nat}

def Fits (l : Program) (w : Nat) : Prop := ∀ x ∈ labels l, x < 2^w

def Earlier (xs : List Nat) (rank : Nat → Nat) (x a : Nat) : Prop :=
  a = 1 ∨ a ∈ xs ∧ rank a < rank x

def Ranked (xs : List Nat) (rank : Nat → Nat) : Prop :=
  ∀ x ∈ xs, x % 2 = 1 ∧
    ∃ a f, Earlier xs rank x a ∧ Earlier xs rank x f ∧ Mix x a f

private theorem top (xs : List Nat) (rank : Nat → Nat) :
    xs = [] ∨ ∃ x t, xs.Perm (x :: t) ∧ ∀ y ∈ t, rank y ≤ rank x := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x t ih =>
    right
    rcases ih with ht | ⟨y, ys, perm, big⟩
    · exact ⟨x, t, .refl _, by simp [ht]⟩
    rcases Nat.le_total (rank y) (rank x) with le | le
    · refine ⟨x, t, .refl _, ?_⟩
      intro z hz
      rcases List.mem_cons.mp (perm.subset hz) with rfl | hy
      · exact le
      · exact Nat.le_trans (big z hy) le
    · refine ⟨y, x :: ys, (perm.cons x).trans (.swap _ _ _), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hy
      · exact le
      · exact big z hy

private theorem drop_top {xs t : List Nat} {z x a : Nat} {rank : Nat → Nat}
    (perm : xs.Perm (z :: t)) (le : rank x ≤ rank z) (p : Earlier xs rank x a) :
    Earlier t rank x a := by
  rcases p with h | ⟨h, lt⟩
  · exact Or.inl h
  rcases List.mem_cons.mp (perm.subset h) with rfl | ha
  · omega
  · exact Or.inr ⟨ha, lt⟩

private theorem already {t : List Nat} {l : Program} {x a : Nat} {rank : Nat → Nat}
    (prev : (labels l).Perm t) (h : Earlier t rank x a) : a ∈ 1 :: labels l :=
  List.mem_cons.mpr (h.imp_right fun hy => prev.symm.subset hy.1)

/-- This ordering argument works even when the input list contains
    repeated labels. There is exactly one gate per list entry. -/
theorem schedule (xs : List Nat) (rank : Nat → Nat) (ok : Ranked xs rank) :
    ∃ l : Program, Legal l ∧ (labels l).Perm xs := by
  rcases top xs rank with rfl | ⟨z, t, perm, le⟩
  · exact ⟨[], .nil, .refl _⟩
  have ranked : Ranked t rank := by
    intro x hx
    obtain ⟨odd, a, f, ha, hf, e⟩ := ok _ (perm.symm.subset (List.mem_cons_of_mem z hx))
    exact ⟨odd, a, f, drop_top perm (le x hx) ha, drop_top perm (le x hx) hf, e⟩
  have lt : t.length < xs.length := by rw [perm.length_eq]; simp
  obtain ⟨l, legal, prev⟩ := schedule t rank ranked
  obtain ⟨odd, a, f, ha, hf, e⟩ := ok z (perm.symm.subset List.mem_cons_self)
  refine ⟨⟨z, a, f⟩ :: l, .step legal ?_ ?_ odd e, (prev.cons z).trans perm.symm⟩
  · exact already prev (drop_top perm (Nat.le_refl _) ha)
  · exact already prev (drop_top perm (Nat.le_refl _) hf)
termination_by xs.length

def Recipe (b : Board n) (w : Nat) (s : List (Fin n)) : Prop :=
  ∃ (extra : Fin n → Nat) (rank : Nat → Nat),
    Ranked (b.targets ++ s.map extra) rank ∧
      ∀ x ∈ b.targets ++ s.map extra, x < 2^w

theorem Recipe.realize (h : Recipe b w s) :
    ∃ l, Legal l ∧ Covers b l ∧ Fits l w ∧ l.length = b.targets.length + s.length := by
  obtain ⟨extra, rank, good, fit⟩ := h
  obtain ⟨l, ok, perm⟩ := schedule _ rank good
  refine ⟨l, ok, fun _ hx => perm.symm.subset (List.mem_append.mpr (Or.inl hx)),
    fun x hx => fit x (perm.subset hx), ?_⟩
  simpa [labels] using perm.length_eq

end Excess
