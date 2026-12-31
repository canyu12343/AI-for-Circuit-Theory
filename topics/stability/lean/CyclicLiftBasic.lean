import CyclicGrades

/-!
Coefficientwise grading for an arbitrary (possibly negative) integer modulus.
Restriction to the subgroup tℤ divides exponents only after extracting that
subgroup. In particular, it never rounds an off-subgroup exponent.
-/

namespace RootThree.Cyclic
open Poly

/-- Support is measured after combining terms of equal degree. -/
def SupportedOn (q : Int) (p : Poly) : Prop :=
  ∀ i : Int, coeff p i ≠ 0 → q ∣ i

/-- Grade z for modulus q, with z represented by its canonical residue. -/
def residuePart (q z : Int) (p : Poly) : Poly :=
  p.filter (fun m => decide (m.s % q = z % q))

theorem coeff_residuePart (q z : Int) (p : Poly) (i : Int) :
    coeff (residuePart q z p) i = if i%q = z%q then coeff p i else 0 := by
  simpa only [residuePart, decide_eq_true_eq] using
    coeff_select p (fun s => decide (s%q = z%q)) i

theorem supported_iff_mod (q : Int) (p : Poly) :
    SupportedOn q p ↔ ∀ i : Int, coeff p i ≠ 0 → i%q = 0 := by
  simp only [SupportedOn, Int.dvd_iff_emod_eq_zero]

theorem supported_iff_off (q : Int) (p : Poly) :
    SupportedOn q p ↔ ∀ i : Int, i%q ≠ 0 → coeff p i = 0 := by
  rw [supported_iff_mod]
  constructor
  · intro h i hi
    exact Classical.byContradiction (fun z => hi (h i z))
  · intro h i hi
    exact Classical.byContradiction (fun z => hi (h i z))

theorem SupportedOn.congr {q : Int} {p r : Poly} (hp : SupportedOn q p)
    (e : Poly.Equal p r) : SupportedOn q r := by
  intro i hi
  exact hp i (fun z => hi ((e i).symm.trans z))

theorem supported_iff_part (q : Int) (p : Poly) :
    SupportedOn q p ↔ Poly.Equal (residuePart q 0 p) p := by
  constructor
  · intro h i
    rw [coeff_residuePart, Int.zero_emod]
    split
    · rfl
    · rename_i a
      exact (Classical.byContradiction (fun b => a (Int.emod_eq_zero_of_dvd (h i b)))).symm
  · intro h i hi
    have e := h i
    rw [coeff_residuePart, Int.zero_emod] at e
    split at e
    · exact Int.dvd_of_emod_eq_zero (by assumption)
    · exact False.elim (hi e.symm)

theorem supported_iff_homogeneous (p : Poly) :
    SupportedOn 3 p ↔ Homogeneous p := by
  rw [supported_iff_part]
  rfl

theorem missing_iff_part (q : Int) (p : Poly) :
    (∀ i, q ∣ i → coeff p i = 0) ↔ Poly.Equal (residuePart q 0 p) [] := by
  constructor
  · intro h i
    rw [coeff_residuePart, Int.zero_emod]
    split
    · exact h _ (Int.dvd_of_emod_eq_zero (by assumption))
    · rfl
  · intro h i hi
    have e := h i
    rw [coeff_residuePart, Int.zero_emod, ite_eq_left (Int.emod_eq_zero_of_dvd hi)] at e
    exact e

namespace Lift

def shrink (t : Int) (m : Mon) : Mon := ⟨m.r, m.s/t⟩

def restrict (t : Int) (p : Poly) : Poly :=
  (p.filter (fun m => decide (t ∣ m.s))).map (shrink t)

def sample (t : Int) (v : Seq) : Seq := fun i => v (t*i)

variable {t q : Int} {p : Poly}

theorem restrict_coeff (nt : t ≠ 0) (p : Poly) (i : Int) :
    coeff (restrict t p) i = coeff p (t*i) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    by_cases d : t ∣ m.s
    · have x : m.s/t = i ↔ m.s = t*i :=
        ⟨fun e => by rw [← e, Int.mul_ediv_cancel' d], Int.ediv_eq_of_eq_mul_right nt⟩
      unfold restrict at *
      rw [List.filter_cons_of_pos (p := fun n : Mon => decide (t ∣ n.s)) (a := m)
        (decide_eq_true d), List.map_cons]
      simp only [coeff, test, Mon.test, atExp, shrink, x] at ih ⊢
      rw [ih]
    · have x : m.s ≠ t*i := fun h => d ⟨i,h⟩
      unfold restrict at *
      rw [List.filter_cons_of_neg (p := fun n : Mon => decide (t ∣ n.s)) (a := m)
        (fun e => d (of_decide_eq_true e))]
      simp only [coeff, test, Mon.test, atExp, x, ite_false, Rat.mul_zero, Rat.zero_add] at ih ⊢
      exact ih

theorem restrict_seq (nt : t ≠ 0) (p : Poly) :
    seq (restrict t p) = sample t (seq p) := by
  funext i
  rw [seq, restrict_coeff nt, Int.mul_neg]
  rfl

theorem restrict_homogeneous (nt : t ≠ 0) (e : q = t*3)
    (hp : SupportedOn q p) : Homogeneous (restrict t p) := by
  rw [← supported_iff_homogeneous]
  intro i hi
  rw [restrict_coeff nt] at hi
  have d := hp _ hi
  rw [e] at d
  exact Int.dvd_of_mul_dvd_mul_left nt d

theorem restrict_nonzero (nt : t ≠ 0) (d : t ∣ q) (hp : SupportedOn q p)
    (np : ¬ Poly.Equal p []) : ¬ Poly.Equal (restrict t p) [] := by
  intro h
  apply np
  intro i
  by_cases z : coeff p i = 0
  · exact z
  obtain ⟨j, rfl⟩ := Int.dvd_trans d (hp i z)
  rw [← restrict_coeff nt]
  exact h j

theorem sample_sum (t : Int) (v w : Seq) :
    sample t (sum v w) = sum (sample t v) (sample t w) := rfl

theorem sample_act {m : Mon} (d : t ∣ m.s) (v : Seq) :
    sample t (m.act v) = (shrink t m).act (sample t v) := by
  funext i
  simp only [sample, Mon.act, shrink, Int.mul_add, Int.mul_ediv_cancel' d]

/-- Restriction intertwines the exact first three gates with the smaller
exponents. This is true even if a and b have other nonzero grades. -/
theorem mid_seq {f g u : Mon} (nt : t ≠ 0)
    (tf : t ∣ f.s) (tg : t ∣ g.s) (tu : t ∣ u.s) (a b : Poly) :
    seq (mid (shrink t f) (shrink t g) (restrict t a)
      (product [shrink t u] (restrict t b))) =
    seq (restrict t (mid f g a (product [u] b))) := by
  simp only [mid, restrict_seq nt, seq_product, seq_append, op_cons,
    op_nil, act_one, sum_zero, sample_sum, sample_act tf, sample_act tg, sample_act tu]

theorem last_seq {h k : Mon} (nt : t ≠ 0) (th : t ∣ h.s) (tk : t ∣ k.s)
    (o : Poly) :
    seq (last (shrink t h) (shrink t k) (restrict t o)) =
    seq (restrict t (last h k o)) := by
  simp only [last, restrict_seq nt, seq_product, op_cons, op_nil, act_one,
    sum_zero, sample_sum, sample_act th, sample_act tk]

theorem missing_of_restrict (nt : t ≠ 0) (e : q = t*3)
    (h : Poly.Equal (part (restrict t p) 0) []) :
    ∀ i, q ∣ i → coeff p i = 0 := by
  intro i hi
  obtain ⟨j, rfl⟩ := hi
  have a := h (3*j)
  rw [coeff_part, ite_eq_left (Int.emod_eq_zero_of_dvd (Int.dvd_mul_right 3 j)),
    restrict_coeff nt] at a
  rw [e, Int.mul_assoc]
  exact a

end Lift
end RootThree.Cyclic
