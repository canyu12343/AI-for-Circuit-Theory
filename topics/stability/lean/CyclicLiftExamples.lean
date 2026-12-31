import CyclicLift
import CyclicMonomial

/-!
Sanity checks for rescaling and coefficientwise support.
A negative modulus and arbitrary cancelling off-grade terms are included.
The last two examples also show why nonvanishing of both anchors matters.
-/

namespace RootThree.Cyclic.LiftExamples
open Poly

def m (s : Int) : Mon := ⟨1,s⟩
def neg (s : Int) : Mon := ⟨-1,s⟩

def anchor (x : Rat) : Poly := [1, ⟨x,1⟩, ⟨0,5⟩, ⟨-x,1⟩]

theorem anchor_eq (x : Rat) : Poly.Equal (anchor x) [1] := by
  intro i
  simp only [anchor, coeff, test, Mon.test]
  grind only

theorem anchor_nonzero (x : Rat) : ¬ Poly.Equal (anchor x) [] := by
  intro z
  exact (show coeff [1] 0 ≠ coeff [] 0 by
    simp [coeff, test, Mon.test, atExp] <;> grind only) ((anchor_eq x 0).symm.trans (z 0))

theorem anchor_supported (x : Rat) : SupportedOn (-6) (anchor x) := by
  have t : SupportedOn (-6) [1] := by
    rw [supported_iff_part]
    intro i
    rfl
  exact t.congr (fun i => (anchor_eq x i).symm)

def o (x y : Rat) : Poly :=
  mid (m 2) (m (-4)) (anchor x) (product [neg 2] (anchor y))

theorem o_eq (x y : Rat) : Poly.Equal (o x y) [m (-4), neg 4] := by
  have e : Poly.Equal (o x y) (mid (m 2) (m (-4)) [1] (product [neg 2] [1])) := by
    simp only [eq_iff, o, mid, seq_product, seq_append, (eq_iff _ _).mp (anchor_eq x),
      (eq_iff _ _).mp (anchor_eq y)]
  intro i
  rw [e]
  simp only [mid, product, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, coeff, test, Mon.test, Mon.mul_s, Mon.mul_r,
    Mon.one_s, Mon.one_r, m, neg]
  grind only

theorem out_eq (x y : Rat) :
    Poly.Equal (last (m 8) (m (-8)) (o x y)) [m (-12), neg 12] := by
  rw [eq_iff, last, seq_product, (eq_iff _ _).mp (o_eq x y), ← seq_product, ← eq_iff]
  intro i
  simp only [product, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, coeff, test, Mon.test, Mon.mul_s, Mon.mul_r,
    Mon.one_s, Mon.one_r, m, neg]
  grind only

theorem negative_lift (x y : Rat) :
    (¬ Poly.Equal (last (m 8) (m (-8)) (o x y)) []) ∧
    (∀ i : Int, (-6) ∣ i → coeff (o x y) i = 0) := by
  constructor
  · intro z
    exact (show coeff [m (-12), neg 12] 12 ≠ coeff [] 12 by
      simp [coeff, test, Mon.test, atExp, m, neg] <;> grind only)
      ((out_eq x y 12).symm.trans (z 12))
  · have p : SupportedOn (-6) [m (-12), neg 12] := by
      rw [supported_iff_part]
      intro i
      rfl
    exact exit_missing_rationals_lift (q := -6) (u := neg 2)
      (f := m 2) (g := m (-4)) (h := m 8) (k := m (-8))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (anchor_nonzero x) (anchor_nonzero y) (anchor_supported x) (anchor_supported y)
      (p.congr (fun i => (out_eq x y i).symm))

def leftZero : Poly := mid (m 1) (neg 1) [] (product [m 1] [1])
def rightZero : Poly := mid (m 1) (neg 1) [1] (product [m 1] [])

/-- A=0, B=1, U=f=X, g=−X, h=X⁻², k=X⁻⁴.
The output is X⁻³−X³, yet the intermediate has a nonzero term at 3. -/
theorem cannot_drop_left :
    SupportedOn 3 (last (m (-2)) (m (-4)) leftZero) ∧ coeff leftZero 3 ≠ 0 := by
  have e : Poly.Equal (last (m (-2)) (m (-4)) leftZero) [m (-3), neg 3] := by
    intro i
    simp only [last, leftZero, mid, product, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, coeff, test, Mon.test,
      Mon.mul_s, Mon.mul_r, Mon.one_s, Mon.one_r, m, neg]
    grind only
  have t : SupportedOn 3 [m (-3), neg 3] := by
    rw [supported_iff_part]
    intro i
    rfl
  refine ⟨t.congr (fun i => (e i).symm), ?_⟩
  simp [leftZero, mid, product, coeff, test, Mon.test, atExp, m, neg] <;> grind only

/-- A=1, B=0, U=f=X, g=−X, h=X⁴, k=X².
The output is 1−X⁶, yet the intermediate has a nonzero term at 0. -/
theorem cannot_drop_right :
    SupportedOn 3 (last (m 4) (m 2) rightZero) ∧ coeff rightZero 0 ≠ 0 := by
  have e : Poly.Equal (last (m 4) (m 2) rightZero) [1, neg 6] := by
    intro i
    simp only [last, rightZero, mid, product, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, coeff, test, Mon.test,
      Mon.mul_s, Mon.mul_r, Mon.one_s, Mon.one_r, m, neg]
    grind only
  have t : SupportedOn 3 [1, neg 6] := by
    rw [supported_iff_part]
    intro i
    rfl
  refine ⟨t.congr (fun i => (e i).symm), ?_⟩
  simp [rightZero, mid, product, coeff, test, Mon.test, atExp, m, neg] <;> grind only

end RootThree.Cyclic.LiftExamples

#print axioms RootThree.Cyclic.LiftExamples.negative_lift
#print axioms RootThree.Cyclic.LiftExamples.cannot_drop_left
#print axioms RootThree.Cyclic.LiftExamples.cannot_drop_right
