import ExSlide

/-!
A uniform finite test for signed relations, preserving distinctness even
when a coefficient is itself a difference of two signed powers of two.
-/

namespace Excess.Short

variable {w j : Nat} {f : Nat → Nat} {ts : List Term}

def Faithful (f : Nat → Nat) (ts : List Term) : Prop :=
  ∀ t ∈ ts, ∀ u ∈ ts, t.shift ≠ u.shift → f t.shift ≠ f u.shift

def Below (f : Nat → Nat) (ts : List Term) (m : Nat) : Prop :=
  ∀ t ∈ ts, f t.shift < m

def limit (w : Nat) := 6 * (w+3)

private theorem preserve (h : Faithful f ts) (gap : Gap f j w ts) :
    Faithful (slide f j) ts := by
  intro a ha b hb ne
  have neq := h a ha b hb ne
  have ga := gap a ha
  have gb := gap b hb
  unfold slide
  split <;> split <;> omega

private theorem decrease {m : Nat} (h : Below f ts (m+1)) (mj : j ≤ m)
    (gap : Gap f j w ts) : Below (slide f j) ts m := by
  intro t ht
  have cap := h t ht
  have g := gap t ht
  unfold slide
  split <;> omega

private theorem bounded (ts : List Term) : ∃ m, Below id ts m := by
  induction ts with
  | nil => exact ⟨0, by simp [Below]⟩
  | cons t ts ih =>
    obtain ⟨m, caps⟩ := ih
    refine ⟨m + t.shift + 1, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · simp only [id_eq]; omega
    · have := caps a hm
      omega

private theorem shrink (len : ts.length ≤ 6) (small : Small w ts) (m : Nat)
    (caps : Below f ts m) (safe : Faithful f ts) (zero : total f ts = 0) :
    ∃ g, Below g ts (limit w) ∧ Faithful g ts ∧ total g ts = 0 := by
  induction m generalizing f with
  | zero =>
    exact ⟨f, fun t ht => False.elim (Nat.not_lt_zero _ (caps t ht)), safe, zero⟩
  | succ m ih =>
    by_cases lo : m+1 ≤ limit w
    · exact ⟨f, fun t ht => Nat.lt_of_lt_of_le (caps t ht) lo, safe, zero⟩
    · obtain ⟨j, cap, gap⟩ := find_gap f w len
      have le : j ≤ m := by unfold limit at lo; omega
      exact ih (decrease caps le gap) (preserve safe gap) (slide_zero len small gap zero)

/-- This lemma is independent of the MCM model. Values may be signed,
    zero, or repeated. Only the number of occurrences and their magnitude
    are constrained. No bound is assumed on the old shifts. -/
theorem compress (len : ts.length ≤ 6) (small : Small w ts) (zero : total id ts = 0) :
    ∃ g, Below g ts (limit w) ∧ Faithful g ts ∧ total g ts = 0 := by
  obtain ⟨m, cap⟩ := bounded ts
  exact shrink len small m cap (fun _ _ _ _ h => h) zero

end Excess.Short
