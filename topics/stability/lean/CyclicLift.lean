import CyclicLiftBasic
import RatThirdExit

/-!
Three grades inside an arbitrary integer lift. If the residue of u has
order three, then q = 3t and the five monomials act on tℤ. Sampling
there gives the original three-grade endpoint exactly.
-/

namespace RootThree.Cyclic
open Poly

namespace Lift

variable {t q x y : Int}

/-- The scale has the sign of the modulus. No positivity assumption is used. -/
theorem order_three_scale (nq : q ≠ 0) (nx : x%q ≠ 0) (dx : q ∣ 3*x) :
    ∃ t : Int, t ≠ 0 ∧ q = t*3 ∧ t ∣ x ∧ (x/t)%3 ≠ 0 := by
  have dq : 3 ∣ q := by
    obtain ⟨m,e⟩ := dx
    have h : q*m%3 = 0 := by rw [← e]; omega
    rw [Int.mul_emod] at h
    by_cases s : q%3 = 0
    · exact Int.dvd_of_emod_eq_zero s
    have dm : m%3 = 0 := by
      rcases (show q%3 = 1 ∨ q%3 = 2 by omega) with a|a <;> rw [a] at h <;> omega
    obtain ⟨v,hv⟩ := Int.dvd_of_emod_eq_zero dm
    apply False.elim
    apply nx
    apply Int.emod_eq_zero_of_dvd
    refine ⟨v, Int.eq_of_mul_eq_mul_left (a := 3) (by decide) ?_⟩
    rw [e,hv,Int.mul_left_comm q]
  obtain ⟨t,et⟩ := dq
  have qt : q = t*3 := et.trans (Int.mul_comm _ _)
  have nt : t ≠ 0 := by omega
  have dt : t ∣ x := by
    rw [et] at dx
    exact Int.dvd_of_mul_dvd_mul_left (by decide) dx
  refine ⟨t,nt,qt,dt,?_⟩
  intro d
  apply nx
  apply Int.emod_eq_zero_of_dvd
  have h := Int.mul_dvd_mul_left t (Int.dvd_of_emod_eq_zero d)
  rw [← qt, Int.mul_ediv_cancel' dt] at h
  exact h

theorem divide_grade (nt : t ≠ 0) (qt : q = t*3)
    (ty : t ∣ y) (e : x%q = y%q) : t ∣ x ∧ (x/t)%3 = (y/t)%3 := by
  have d : q ∣ x-y :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  have tq : t ∣ q := ⟨3,qt⟩
  have tx : t ∣ x := by
    simpa only [Int.sub_add_cancel] using Int.dvd_add (Int.dvd_trans tq d) ty
  refine ⟨tx, Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr ?_⟩
  apply Int.emod_eq_zero_of_dvd
  apply Int.dvd_of_mul_dvd_mul_left nt
  rw [← qt, Int.mul_sub, Int.mul_ediv_cancel' tx, Int.mul_ediv_cancel' ty]
  exact d

end Lift

open Lift

variable {q : Int} {f g h k u : Mon} {a b : Poly}

/-- Endpoint with arbitrary signed modulus and arbitrary nonzero rational
monomial coefficients. The two anchors are nonzero Laurent polynomials.
Only their supports after cancellation must consist of multiples of q.
No nonvanishing hypothesis is needed for the final exit. -/
theorem exit_missing_rationals_lift
    (nq : q ≠ 0) (nu : u.s%q ≠ 0) (ord : q ∣ 3*u.s)
    (df : f.s%q = u.s%q) (dg : g.s%q = u.s%q)
    (dh : h.s%q = u.s%q) (dk : k.s%q = (-u.s)%q)
    (nf : f.r ≠ 0) (ng : g.r ≠ 0) (nh : h.r ≠ 0) (nk : k.r ≠ 0) (hu : u.r ≠ 0)
    (na : ¬ Poly.Equal a []) (nb : ¬ Poly.Equal b [])
    (xa : SupportedOn q a) (yb : SupportedOn q b)
    (out : SupportedOn q (product [1,h,k] (product [1,g]
      (product [1,f] (a ++ product [u] b))))) :
    ∀ i : Int, q ∣ i →
      coeff (product [1,g] (product [1,f] (a ++ product [u] b))) i = 0 := by
  obtain ⟨t,nt,qt,tu,eu⟩ := order_three_scale nq nu ord
  obtain ⟨tf,ef⟩ := divide_grade nt qt tu df
  obtain ⟨tg,eg⟩ := divide_grade nt qt tu dg
  obtain ⟨th,eh⟩ := divide_grade nt qt tu dh
  obtain ⟨tk,ek⟩ := divide_grade nt qt (Int.dvd_neg.mpr tu) dk
  rw [Int.neg_ediv_of_dvd tu] at ek
  have d : Grades (shrink t f) (shrink t g) (shrink t h) (shrink t k) := by
    simp only [Grades, shrink]
    exact ⟨by omega, by omega, by omega, by omega⟩
  have tq : t ∣ q := ⟨3,qt⟩
  let o := mid f g a (product [u] b)
  let r := mid (shrink t f) (shrink t g) (restrict t a)
    (product [shrink t u] (restrict t b))
  have em : seq r = seq (restrict t o) := mid_seq nt tf tg tu a b
  have et : seq (last (shrink t h) (shrink t k) r) =
      seq (restrict t (last h k o)) := by
    rw [← last_seq nt th tk o, last, last, seq_product, seq_product, em]
  have pre : Homogeneous (last (shrink t h) (shrink t k) r) := by
    rw [hom_iff, et, ← hom_iff]
    exact restrict_homogeneous nt qt out
  have miss : Poly.Equal (part r 0) [] :=
    exit_missing_rationals (f := shrink t f) (g := shrink t g)
      (h := shrink t h) (k := shrink t k) (u := shrink t u) nf ng nh nk d ef.symm
      (restrict_homogeneous nt qt xa) (restrict_homogeneous nt qt yb) hu
      (restrict_nonzero nt tq xa na) (restrict_nonzero nt tq yb nb) pre
  apply missing_of_restrict (p := o) nt qt
  intro i
  have h₀ := miss i
  rw [coeff_part, (eq_iff _ _).mpr em] at h₀
  rw [coeff_part]
  exact h₀

/-- Identical endpoint using only residues in the hypotheses and conclusion.
The tests on a, b, and the last polynomial use their actual coefficients. -/
theorem exit_missing_rationals_mod
    (nq : q ≠ 0) (nu : u.s%q ≠ 0) (ord : (3*u.s)%q = 0)
    (df : f.s%q = u.s%q) (dg : g.s%q = u.s%q)
    (dh : h.s%q = u.s%q) (dk : k.s%q = (-u.s)%q)
    (nf : f.r ≠ 0) (ng : g.r ≠ 0) (nh : h.r ≠ 0) (nk : k.r ≠ 0) (hu : u.r ≠ 0)
    (na : ¬ Poly.Equal a []) (nb : ¬ Poly.Equal b [])
    (xa : ∀ i, coeff a i ≠ 0 → i%q = 0)
    (yb : ∀ i, coeff b i ≠ 0 → i%q = 0)
    (out : ∀ i, coeff (product [1,h,k] (product [1,g]
      (product [1,f] (a ++ product [u] b)))) i ≠ 0 → i%q = 0) :
    ∀ i : Int, i%q = 0 →
      coeff (product [1,g] (product [1,f] (a ++ product [u] b))) i = 0 := by
  intro i hi
  exact exit_missing_rationals_lift nq nu (Int.dvd_of_emod_eq_zero ord)
    df dg dh dk nf ng nh nk hu na nb
    ((supported_iff_mod q a).mpr xa) ((supported_iff_mod q b).mpr yb)
    ((supported_iff_mod q _).mpr out) i (Int.dvd_of_emod_eq_zero hi)

/-- Form with a filtered output, analogous to exit_missing_rationals. -/
theorem exit_missing_rationals_filter
    (nq : q ≠ 0) (nu : u.s%q ≠ 0) (ord : q ∣ 3*u.s)
    (df : f.s%q = u.s%q) (dg : g.s%q = u.s%q)
    (dh : h.s%q = u.s%q) (dk : k.s%q = (-u.s)%q)
    (nf : f.r ≠ 0) (ng : g.r ≠ 0) (nh : h.r ≠ 0) (nk : k.r ≠ 0) (hu : u.r ≠ 0)
    (na : ¬ Poly.Equal a []) (nb : ¬ Poly.Equal b [])
    (xa : SupportedOn q a) (yb : SupportedOn q b)
    (out : SupportedOn q (last h k (mid f g a (product [u] b)))) :
    Poly.Equal ((mid f g a (product [u] b)).filter (fun m => decide (m.s%q = 0))) [] := by
  have h₀ := exit_missing_rationals_lift nq nu ord df dg dh dk
    nf ng nh nk hu na nb xa yb out
  intro i
  rw [coeff_select _ (fun j => decide (j%q = 0))]
  split
  · exact h₀ i (Int.dvd_of_emod_eq_zero (of_decide_eq_true (by assumption)))
  · rfl

end RootThree.Cyclic

#print axioms RootThree.Cyclic.exit_missing_rationals_lift
#print axioms RootThree.Cyclic.exit_missing_rationals_mod
#print axioms RootThree.Cyclic.exit_missing_rationals_filter
