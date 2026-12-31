import RootConclusion

/-!
Order-three cyclic algebra, in the variable t = Z^(1/3).
A Mon with fields r and s denotes r·t^s. Hence the three grades modulo
integer Z-exponents are precisely the three residue classes of s modulo 3.
-/

namespace RootThree

def Grades (f g h k : Mon) : Prop :=
  f.s % 3 ≠ 0 ∧ g.s % 3 = f.s % 3 ∧
  h.s % 3 = f.s % 3 ∧ k.s % 3 = (-f.s) % 3

theorem sum_zero {f g : Mon} (e : f.s = g.s ∧ f.r + g.r = 0) :
    Poly.Equal [f,g] [] := by
  intro i
  simp only [Poly.coeff, Poly.test, Mon.test, e.1]
  have := e.2
  grind only

/-- Section 5, with an explicit coefficientwise Laurent polynomial equation.
The coefficients are allowed to be arbitrary rational units at 3. -/
theorem order_three_units {f g h k : Mon}
    (hf : UnitThree f.r) (hg : UnitThree g.r)
    (hh : UnitThree h.r) (hk : UnitThree k.r)
    (grade : Grades f g h k)
    (P : Poly.Equal (Poly.product (R1 f g h k) (R1 f g h k))
      (Poly.product (R0 f g h k) (R2 f g h k))) :
    Poly.Equal [f,g] [] ∨ h*k=1 := by
  obtain ⟨a,b,c,_⟩ := grade
  have p : Identity f g h k := P
  exact (p.vanishes.rigidity hf hg hh hk a (by omega) (by omega)).imp sum_zero id

/-- The exact signed-dyadic statement. R₀, R₁, R₂ are the explicit four-term
lists in RootForms.lean. The left conclusion is f+g=0, the right is hk=1. -/
theorem order_three {f g h k : Mon}
    (hf : SignedPower f.r) (hg : SignedPower g.r)
    (hh : SignedPower h.r) (hk : SignedPower k.r)
    (grade : Grades f g h k) (P : Identity f g h k) :
    Poly.Equal [f,g] [] ∨ h*k=1 :=
  order_three_units hf.unit hg.unit hh.unit hk.unit grade P

end RootThree

#print axioms RootThree.order_three
#print axioms RootThree.order_three_units
