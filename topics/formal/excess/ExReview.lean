import ExBuild
import ExGrow
import ExNative
import ExTiled

/-!
# MCM excess, the verified common reduction core

Scope. The scalar model is a finite ordered program with one free root 1.
Every paid result is a positive odd integer. A step uses two earlier
operands, possibly the same, shifts one left by a natural amount, adds
or subtracts in either direction, and removes a power of two exactly.
The program is stored latest first. There is no fanout, depth or shift
limit on the lower-bound competitor. The upper width is on stored labels.

Theorems in this entry are conditional on Instance below. The hypotheses
are static layout and edge-position checks, one-edge membership in the
verified wire palette, three bounded integer separation tests, and a local
description of the public-word and monotone-circuit wiring. There is no
hypothesis ruling out a proposed gate count or requiring the existence of
an optimal graph. The acceptance predicate must agree with the designated
output of the topologically numbered monotone circuit in every copy.

Formal deductions include the following.
* A short rational identity can be checked using integer translates below
  6(w+3), also for a signed determinant with repeated terms.
* A pair of arbitrary helper labels, including a repeated pair, generates
  full signals in at most two copies. A single helper has a usable reference
  with at most one global input direction. These claims are consequences
  of the separation tests, not premises of the main theorem.
* For an actual ordered program, auxiliary occurrences are counted and a
  support without duplicates is extracted. A first unmarked signal in an
  untouched copy contradicts the two-edge incidence calculation.
* True inputs reach a true output before feedback. Feedback then permits a
  full traversal. Minimum derivation ranks schedule all requested labels
  at once without duplicating shared labels.
* Adding the prescribed odd multiples preserves the exact excess, even
  for programs with unbounded shifts. The width ratio is an integer
  inequality with a floor logarithm.

Remaining paper obligations. This file does not construct Instance from
an encoded source circuit. The two integer constructions must supply their
own declared table entries, assignment of roles to words, three bounded
arithmetic tests, public-prefix derivations and local gate equalities.
The separated exponent and Laurent-polynomial proof for sparse words
and the counting and seed argument for small words remain paper arguments.
Their polynomial generation bounds, CSD digit counts, complexity-class
claims and literature comparisons are outside the formal statement.
-/

namespace Excess.Review

open Construction

variable {n w k : Nat} {b : Board n} {E : Table n} {D : Wiring n}

structure Instance (b : Board n) (E : Table n) (D : Wiring n) (w : Nat) : Prop where
  layout : Layout b
  positions : Positions b E
  tiles : Palette.Tiled b E
  arithmetic : Short.Tests b E w
  wiring : Wired b w D

theorem Instance.certified (h : Instance b E D w) : Certified b E :=
  h.tiles.certify h.layout h.positions h.arithmetic

def Minimum (b : Board n) (k : Nat) : Prop :=
  (∃ s : List (Fin n), s.Nodup ∧ b.accepts s ∧ s.length = k) ∧
  (∀ s : List (Fin n), s.Nodup → b.accepts s → k ≤ s.length)

def Exact (b : Board n) (w k : Nat) : Prop :=
  (∃ l, NativeLegal l ∧ Covers b l ∧ Fits l w ∧ l.length = b.targets.length + k) ∧
  (∀ l, NativeLegal l → Covers b l → b.targets.length + k ≤ l.length)

/-- Existential extraction for every actual program within the stated
    size range. The independent auxiliary bound uses all non-target
    occurrences including repetitions. -/
theorem extract (h : Instance b E D w) {l : Program} (ok : NativeLegal l)
    (all : Covers b l) (lim : l.length ≤ b.targets.length + n) :
    ∃ s : List (Fin n), s.Nodup ∧ b.accepts s ∧
      s.length ≤ (helpers b l).length ∧ b.targets.length + s.length ≤ l.length :=
  h.certified.extract ((native_iff l).mp ok) all lim

theorem threshold (h : Instance b E D w) (k : Nat) :
    ((∃ l, NativeLegal l ∧ Covers b l ∧ l.length ≤ b.targets.length + k) ↔
      Attain b k) ∧
    ((∃ l, NativeLegal l ∧ Covers b l ∧ Fits l w ∧ l.length ≤ b.targets.length + k) ↔
      Attain b k) := by
  have equiv := h.certified.threshold (k := k) (w := w) h.wiring.allTrue
    (fun _ _ yes => h.wiring.recipe h.layout yes)
  simpa only [Feasible, FeasibleAt, native_iff] using equiv

private theorem minimum_exists (all : b.accepts (List.finRange n)) :
    ∃ k, k ≤ n ∧ Minimum b k := by
  suffices choose : ∀ d, (∃ s : List (Fin n), s.Nodup ∧ b.accepts s ∧ s.length = d) →
      ∃ k, k ≤ d ∧ Minimum b k from
    choose n ⟨List.finRange n, List.nodup_finRange n, all, List.length_finRange⟩
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ready
    by_cases smaller : ∃ s : List (Fin n), s.Nodup ∧ b.accepts s ∧ s.length < d
    · obtain ⟨s, nd, good, lt⟩ := smaller
      obtain ⟨k, le, best⟩ := ih s.length lt ⟨s, nd, good, rfl⟩
      exact ⟨k, by omega, best⟩
    · exact ⟨d, Nat.le_refl _, ready, fun s nd good =>
        Nat.le_of_not_gt fun lt => smaller ⟨s, nd, good, lt⟩⟩

theorem exact_excess (h : Instance b E D w) (m : Minimum b k) : Exact b w k := by
  obtain ⟨s, nd, good, eq⟩ := m.1
  have o := h.certified.optimum (w := w) m.2
    ⟨s, nd, good, eq, h.wiring.recipe h.layout good⟩
  simpa only [Exact, native_iff] using o

/-- This is the combined exact statement, with no separate upper-graph
    premise. The parameter u/v is the chosen positive rational epsilon. -/
theorem reduction (h : Instance b E D w) (u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    let a := Pad.exponent w u v
    let B := Pad.extend b (Pad.extra w a)
    let cap := Pad.capacity w a
    ∃ k, k ≤ n ∧ Minimum b k ∧ Exact b w k ∧
      B.targets.length = b.targets.length + 2^a ∧
      v * cap ≤ (v + u) * B.targets.length.log2 ∧ Exact B cap k := by
  intro a B cap
  obtain ⟨k, le, m⟩ := minimum_exists h.wiring.allTrue
  obtain ⟨s, nd, good, eq⟩ := m.1
  have o := Pad.optimum h.certified h.arithmetic.small m.2
    ⟨s, nd, good, eq, h.wiring.recipe h.layout good⟩ u v hu hv
  refine ⟨k, le, m, exact_excess h m, o.1, o.2.1, ?_⟩
  simpa only [B, cap, a, Exact, native_iff] using o.2.2

#print axioms Excess.hardware_iff
#print axioms Excess.Short.compress
#print axioms Excess.Short.Tests.separation
#print axioms Excess.Palette.wire_ok
#print axioms Excess.Palette.Tiled.triangles
#print axioms Excess.pair_limit
#print axioms Excess.reference_shield
#print axioms Excess.allocation
#print axioms Excess.first_missing
#print axioms Excess.Construction.Wired.recipe
#print axioms Excess.Pad.rotation_lift
#print axioms Excess.Pad.optimum
#print axioms Excess.Review.extract
#print axioms Excess.Review.threshold
#print axioms Excess.Review.exact_excess
#print axioms Excess.Review.reduction

end Excess.Review
