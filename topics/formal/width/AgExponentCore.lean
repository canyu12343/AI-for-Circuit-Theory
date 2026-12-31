import URJoint
import AgExponentFamily

/-!
# A03 Core Semantics & Exact Right-Shift Upper Bound (`w ≥ 23`, odd)

Connects directly to the verified `Safe.UR.optimum` baseline (`URJoint.lean`)
with NO modification to any baseline file and NO `Mathlib` import.

Contents:
1. Exact right-shift predicates (`ExactRightSum`, `ExactRightDiff`) and
   `Safe.Shift` bridge lemmas.
2. Target minimax formula `expBound w := max (2 * w - 2) (5 * w / 2 - 11)`.
3. Exact parity identities:
   - `ur_right_eq_odd`: for odd `w ≥ 23`, `max (2*w) (w-4+3*((w-4)/2)) = expBound w = 5*w/2 - 11`.
   - `ur_right_eq_even`: for even `w ≥ 22`, `max (2*w) (w-4+3*((w-4)/2)) = expBound w + 1`.
4. **Unconditional upper bound for ALL odd `w ≥ 23`**:
   `odd_right_upper`: every feasible target set `T` admits a global minimum-gate
   circuit with ALL exact right shifts `≤ expBound w = 5 * w / 2 - 11` (and
   preserving `Safe.UR.optimum`'s left-shift cap `2*w + w/2 - 3`, storage peak
   `≤ Peak.limit w`, and `Fits (3*w - 7)`).
5. `even_right_upper_plus_one`: records the `Safe.UR` upper bound `expBound w + 1`
   for even `w ≥ 22` (the single-step gap closed by `even_upper.md`).
6. Re-exports `odd_pos_family`, `odd_neg_family`, `even_pos_family`,
   `even_neg_family` from `AgExponentFamily`.
-/
namespace Safe.Exp

open Gap

/-- Target formula from `exponents/README.md`: `max (2w - 2) (⌊5w/2⌋ - 11)`. -/
def expBound (w : Nat) : Nat := max (2 * w - 2) (5 * w / 2 - 11)

/-- For odd `w ≥ 23`, the existing `Safe.UR` cap already matches `expBound w`. -/
theorem ur_right_eq_odd {w : Nat} (hw : 23 ≤ w) (hodd : w % 2 = 1) :
    max (2 * w) (w - 4 + 3 * ((w - 4) / 2)) = expBound w ∧ expBound w = 5 * w / 2 - 11 := by
  unfold expBound
  omega

/-- For even `w ≥ 22`, the existing `Safe.UR` cap is `expBound w + 1 = 5w/2 - 10`
(the single-step gap closed by `even_upper.md`). -/
theorem ur_right_eq_even {w : Nat} (hw : 22 ≤ w) (heven : w % 2 = 0) :
    max (2 * w) (w - 4 + 3 * ((w - 4) / 2)) = expBound w + 1 ∧ expBound w = 5 * w / 2 - 11 := by
  unfold expBound
  omega

/-- Separate predicates for same-sign sum and opposite-sign difference right shifts. -/
def ExactRightSum (q : Nat) (a b z : Int) : Prop :=
  1 ≤ q ∧ 2 ^ q * z = a + b

def ExactRightDiff (q : Nat) (a b z : Int) : Prop :=
  1 ≤ q ∧ (2 ^ q * z = a - b ∨ 2 ^ q * z = b - a)

theorem shift_of_right_sum {q : Nat} {a b z : Int} (h : ExactRightSum q a b z)
    {R : Nat} (hq : q ≤ R) : Safe.Shift (· ≤ R) z a b :=
  ⟨q, h.1, hq, Or.inl h.2⟩

theorem shift_of_right_diff {q : Nat} {a b z : Int} (h : ExactRightDiff q a b z)
    {R : Nat} (hq : q ≤ R) : Safe.Shift (· ≤ R) z a b :=
  ⟨q, h.1, hq, h.2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)⟩

/-- Unconditional upper bound for ALL odd `w ≥ 23`: every target set feasible
with at most two auxiliaries admits a global minimum-gate circuit with
left-shift cap `2*w + w/2 - 3`, exact right-shift cap `expBound w = 5*w/2 - 11`,
storage peak `≤ Peak.limit w`, and `Fits (3*w - 7)`. -/
theorem odd_right_upper (w : Nat) (T : List Int)
    (hw : 23 ≤ w) (hodd : w % 2 = 1) (nd : T.Nodup) (no1 : 1 ∉ T)
    (fit : Fits w T) (incumbent : ∃ l, Circuit l ∧ Outputs T l ∧ l.length ≤ T.length + 2) :
    ∃ l, Safe.Capped (2 * w + w / 2 - 3) (· ≤ expBound w) l ∧ Outputs T l ∧
      (∀ x ∈ l, x ≤ Peak.limit w) ∧ Fits (3 * w - 7) l ∧
      ∀ m, Circuit m → Outputs T m → l.length ≤ m.length := by
  have heq := (ur_right_eq_odd hw hodd).1
  obtain ⟨l, cap, out, pk, ft, best⟩ :=
    Safe.UR.optimum w T (by omega) nd no1 fit incumbent
  rw [heq] at cap
  exact ⟨l, cap, out, pk, ft, best⟩

/-- Records the exact `Safe.UR` upper bound for even `w ≥ 22` showing the
single-step gap `expBound w + 1` (awaiting formalization of `even_upper.md`). -/
theorem even_right_upper_plus_one (w : Nat) (T : List Int)
    (hw : 22 ≤ w) (heven : w % 2 = 0) (nd : T.Nodup) (no1 : 1 ∉ T)
    (fit : Fits w T) (incumbent : ∃ l, Circuit l ∧ Outputs T l ∧ l.length ≤ T.length + 2) :
    ∃ l, Safe.Capped (2 * w + w / 2 - 3) (· ≤ expBound w + 1) l ∧ Outputs T l ∧
      (∀ x ∈ l, x ≤ Peak.limit w) ∧ Fits (3 * w - 7) l ∧
      ∀ m, Circuit m → Outputs T m → l.length ≤ m.length := by
  have heq := (ur_right_eq_even hw heven).1
  obtain ⟨l, cap, out, pk, ft, best⟩ :=
    Safe.UR.optimum w T (by omega) nd no1 fit incumbent
  rw [heq] at cap
  exact ⟨l, cap, out, pk, ft, best⟩

#print axioms ur_right_eq_odd
#print axioms ur_right_eq_even
#print axioms shift_of_right_sum
#print axioms shift_of_right_diff
#print axioms odd_right_upper
#print axioms even_right_upper_plus_one
#print axioms odd_pos_family
#print axioms odd_neg_family
#print axioms even_pos_family
#print axioms even_neg_family

end Safe.Exp
