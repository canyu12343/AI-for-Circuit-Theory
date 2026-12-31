import ExSchedule

/-!
Buildability may be proved by a tree of derivations. Taking minimum
derivation ranks gives a single shared graph on exactly the prescribed
labels, without paying separately for repeated subtrees.
-/

namespace Excess.Construction

inductive Derive (xs : List Nat) : Nat → Nat → Prop
  | root : Derive xs 1 0
  | step {z a f i j} : z ∈ xs → z % 2 = 1 → Mix z a f →
      Derive xs a i → Derive xs f j → Derive xs z (i+j+1)

def Can (xs : List Nat) (x : Nat) : Prop := ∃ d, Derive xs x d

variable {xs ys : List Nat} {x a f i j : Nat}

theorem Can.root (xs : List Nat) : Can xs 1 := ⟨0, .root⟩

theorem Can.mix (mx : x ∈ xs) (odd : x % 2 = 1) (e : Mix x a f)
    (ha : Can xs a) (hf : Can xs f) : Can xs x := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hf
  exact ⟨i+j+1, .step mx odd e hi hj⟩

theorem Can.extend (sub : xs ⊆ ys) (p : Can xs x) : Can ys x := by
  obtain ⟨i, hi⟩ := p
  induction hi with
  | root => exact .root _
  | step h odd eq _ _ ia ib => exact Can.mix (sub h) odd eq ia ib

private theorem least (P : Nat → Prop) (h : ∃ d, P d) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i, hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : ∃ j, j < i ∧ P j
    · obtain ⟨j, lt, hj⟩ := a
      exact ih j lt hj
    · exact ⟨i, hi, fun j hj => Nat.le_of_not_gt fun gt => a ⟨j, gt, hj⟩⟩

private noncomputable def height (xs : List Nat) (x : Nat) : Nat := by
  classical
  exact if h : Can xs x then (least (Derive xs x) h).choose else 0

private theorem minimum (h : Can xs x) :
    Derive xs x (height xs x) ∧ ∀ j, Derive xs x j → height xs x ≤ j := by
  rw [height, dite_eq_left h]
  exact (least (Derive xs x) h).choose_spec

private theorem before (h : Derive xs a i) (lt : i < height xs x) :
    Earlier xs (height xs) x a := by
  have le := (minimum (x := a) ⟨i, h⟩).2 i h
  cases h with
  | root => exact Or.inl rfl
  | step hm _ _ _ _ => exact Or.inr ⟨hm, Nat.lt_of_le_of_lt le lt⟩

theorem rank_of_can (paid : 1 ∉ xs) (all : ∀ x ∈ xs, Can xs x) :
    ∃ rank, Ranked xs rank := by
  refine ⟨height xs, ?_⟩
  intro x mx
  have h : Derive xs x (height xs x) := (minimum (all x mx)).1
  generalize e : height xs x = d at h
  cases h with
  | root => exact False.elim (paid mx)
  | step _ odd eq left right =>
    exact ⟨odd, _, _, before left (by omega), before right (by omega), eq⟩

end Excess.Construction
