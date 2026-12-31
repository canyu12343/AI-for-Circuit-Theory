import CyclicFaithful

/-!
Cancellation for two exits sharing a nonzero component.
Nonzero is interpreted coefficientwise, even for lists with repeated exponents.
-/

namespace RootThree.Cyclic
open Poly

variable {c d : Poly} {h k : Mon}

/-- Equality of singleton Laurent polynomials determines the monomial
when the first coefficient is nonzero. -/
theorem singleton_monomial_unique (nh : h.r ≠ 0)
    (e : Poly.Equal [h] [k]) : h = k := by
  have eq := e h.s
  simp only [coeff, test, Mon.test, atExp, Rat.add_zero, ite_true, Rat.mul_one] at eq
  have es : k.s = h.s := by
    by_cases a : k.s = h.s
    · exact a
    · rw [ite_eq_right a, Rat.mul_zero] at eq
      exact False.elim (nh eq)
  rw [ite_eq_left es, Rat.mul_one] at eq
  cases h
  cases k
  exact Mon.mk.injEq .. |>.mpr ⟨eq, es.symm⟩

/-- Two monomial multipliers agreeing on a single nonzero component agree
as monomials. The second coefficient need not be assumed nonzero. -/
theorem monomial_mul_unique (nc : ¬ Poly.Equal c []) (nh : h.r ≠ 0)
    (e : Poly.Equal (product [h] c) (product [k] c)) : h = k :=
  singleton_monomial_unique nh (cancel_product e nc)

/-- The stabilizer of a nonzero Laurent polynomial is trivial.
Even the coefficient of h is forced to be nonzero. -/
theorem monomial_mul_fixed (nc : ¬ Poly.Equal c [])
    (e : Poly.Equal (product [h] c) c) : h = 1 := by
  have one : Poly.Equal (product [1] c) c := by
    rw [eq_iff, seq_product, op_single, act_one]
  exact (monomial_mul_unique (h := 1) (k := h) nc (by decide)
    (fun i => (one i).trans (e i).symm)).symm

/-- Form with a common explicit right side, useful for two exits. -/
theorem monomial_exit_unique (nc : ¬ Poly.Equal c []) (nh : h.r ≠ 0)
    (eh : Poly.Equal (product [h] c) d)
    (ek : Poly.Equal (product [k] c) d) : h = k :=
  monomial_mul_unique nc nh (fun i => (eh i).trans (ek i).symm)

/-- Equivalent form for a list obtained by multiplying all terms by h. -/
theorem monomial_map_fixed (nc : ¬ Poly.Equal c [])
    (e : Poly.Equal (c.map (fun m => h*m)) c) : h = 1 := by
  rw [← single_product] at e
  exact monomial_mul_fixed nc e

/-- If the same two components c and d are balanced at two exits, the
relative multiplier is fixed. Cross multiplication needs no division. -/
theorem monomial_relative_unique {f g : Mon} (nc : ¬ Poly.Equal c [])
    (nf : f.r ≠ 0) (nk : k.r ≠ 0)
    (e : Poly.Equal (product [f] c) (product [g] d))
    (e' : Poly.Equal (product [h] c) (product [k] d)) :
    f*k = h*g := by
  apply monomial_mul_unique nc (prod_ne nf nk)
  simp only [eq_iff, seq_product, op_single] at e e' ⊢
  rw [Mon.mul_comm f k, Mon.mul_comm h g, Mon.act_mul, Mon.act_mul, e, e',
    ← Mon.act_mul, ← Mon.act_mul, Mon.mul_comm k g]

/-- Same conclusion when the two exits are given by vanishing sums. -/
theorem monomial_relative_cancel {f g : Mon} (nc : ¬ Poly.Equal c [])
    (nf : f.r ≠ 0) (nk : k.r ≠ 0)
    (e : Poly.Equal (product [f] c ++ product [g] d) [])
    (e' : Poly.Equal (product [h] c ++ product [k] d) []) :
    f*k = h*g := by
  simp only [eq_iff, seq_append, seq_product, op_single, seq_nil] at e e'
  have a := congrArg k.act e
  have b := congrArg g.act e'
  rw [act_sum, act_zero, ← Mon.act_mul, ← Mon.act_mul,
      Mon.mul_comm k g, Mon.mul_comm k f] at a
  rw [act_sum, act_zero, ← Mon.act_mul, ← Mon.act_mul, Mon.mul_comm g h] at b
  apply monomial_mul_unique nc (prod_ne nf nk)
  simp only [eq_iff, seq_product, op_single]
  exact equal_from_sum a b

end RootThree.Cyclic

#print axioms RootThree.Cyclic.monomial_mul_unique
#print axioms RootThree.Cyclic.monomial_mul_fixed
#print axioms RootThree.Cyclic.monomial_exit_unique
#print axioms RootThree.Cyclic.monomial_map_fixed
#print axioms RootThree.Cyclic.monomial_relative_unique
#print axioms RootThree.Cyclic.monomial_relative_cancel
