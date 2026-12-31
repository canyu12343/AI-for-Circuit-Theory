import RatThirdFinal
import CyclicRigidity

/-!
The same endpoint holds without restrictions on the rational coefficients,
other than nonvanishing of the monomials.
-/

namespace RootThree.Cyclic
open Poly Unrestricted

variable {f g h k u : Mon} {a b : Poly}

theorem classify_nonzero (p : Identity f g h k)
    (nf : f.r≠0) (ng : g.r≠0) (nh : h.r≠0) (nk : k.r≠0)
    (d : Grades f g h k) :
    h*k=1 ∨ ((f.s=g.s ∧ f.r+g.r=0) ∧ (k=f*f ∨ h*(f*f)=1)) := by
  obtain ⟨x,y,z,_⟩ := d
  have ns : f.s≠0 := by omega
  have sq : PowerOfNeg f (f*f) := by
    refine ⟨2,by rw [Mon.mul_s];omega,?_⟩
    rw [Mon.mul_r,show (2:Int)=1+1 by omega,Rat.zpow_add_one (neg_nonzero nf),Rat.zpow_one]
    grind only
  have v := p.vanishes
  rcases Unrestricted.rigidity v nf ng nh nk x (by omega) (by omega) with e|inv
  · obtain ⟨ph,pk⟩ := Unrestricted.powers v nf ng nh nk x
    rcases opposite_collision v nf e with s|s|s
    · exact .inl (opposite_exponents ph pk nf ns s)
    · exact .inr ⟨e,.inl (same_power ns pk sq s)⟩
    · exact .inr ⟨e,.inr (opposite_exponents ph sq nf ns s)⟩
  · exact .inl inv

theorem exit_missing_rationals
    (nf : f.r≠0) (ng : g.r≠0) (nh : h.r≠0) (nk : k.r≠0)
    (d : Grades f g h k) (du : u.s%3=f.s%3)
    (xa : Homogeneous a) (yb : Homogeneous b)
    (hu : u.r ≠ 0) (na : ¬Poly.Equal a []) (nb : ¬Poly.Equal b [])
    (t : Homogeneous (product [1,h,k] (product [1,g]
      (product [1,f] (a ++ product [u] b))))) :
    Poly.Equal (part (product [1,g] (product [1,f] (a ++ product [u] b))) 0) [] := by
  have x := (hom_iff _).mp xa
  have y : Pure f.s (seq (product [u] b)) := by
    rw [seq_product,op_single]
    exact ((hom_iff _).mp yb).mono u (by omega)
  rw [eq_iff,seq_nil] at na
  have nv := shifted_nonzero hu nb
  by_cases z : seq (mid f g a (product [u] b))=zero
  · exact zero_part_of_zero z 0
  have p := exit_identity d x y t z
  rcases classify_nonzero p nf ng nh nk d with inv|⟨e,sq|sq⟩
  · have v := d.2.2.1
    have w := d.1
    exact inverse_missing inv t (by omega)
  · have eq := missing_forces_zero d x y t na nv (.inr (missing_r2 e sq))
    exact False.elim (last_nonzero d z eq)
  · have eq := missing_forces_zero d x y t na nv (.inl (missing_r0 e sq))
    exact False.elim (last_nonzero d z eq)

end RootThree.Cyclic

#print axioms RootThree.Cyclic.classify_nonzero
#print axioms RootThree.Cyclic.exit_missing_rationals
