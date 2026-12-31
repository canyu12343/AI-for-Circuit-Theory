import QfLast

/-!
Factor a repeated-parent gate out of a three-term output. The resulting
last gate also has a repeated parent. Its noncentral components are free
once the central input is known, by Edge.repeated. This proof works for
arbitrary supports, including the three-position case.
-/

namespace Breakpoint.Project
open RootThree
noncomputable section

variable {q d : Int} {P H J T : Poly} {a b c e f g : Mon} {l : List Rat}

/-- Remove the common two-term factor and keep the three terms of P. -/
def normSource (P : Poly) (c e f g : Mon) : Poly :=
  scaleP f (scaleP c P ++ scaleP e P) ++ scaleP g P

theorem norm_factor (birth : Edge P P H a b) (next : Edge H H J c e)
    (exit : Edge J H T f g) :
    Edge (normSource P c e f g) (normSource P c e f g) T a b := by
  refine ⟨birth.ca,birth.cb,?_,exit.nz⟩
  intro i
  simp only [exit.coeff, next.coeff, birth.coeff, normSource, pcoeff_append,
    pcoeff_scale, Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm]
  grind only

/-- One prescribed component of the three-term source costs at most two
gates. Neither intermediate sum is required to be nonzero. -/
theorem norm_source_buy (hc : SignedPower c.r) (he : SignedPower e.r)
    (hf : SignedPower f.r) (hg : SignedPower g.r)
    (run : RationalRun l) (known : Shows l q d P) (i : Int) :
    ∃ m, Add l m 2 ∧ Know m (comp q d (normSource P c e f g) i) := by
  simp only [normSource, comp_add, comp_scale]
  obtain ⟨m,u,v⟩ := Know.buy run ((known (i-f.s-c.s)).scale hc)
    ((known (i-f.s-e.s)).scale he)
  obtain ⟨r,s,t⟩ := Know.buy u.run (v.scale hf) (((known (i-g.s)).mono u.sub).scale hg)
  exact ⟨r,u.chain s,t⟩

/-- The three-gate compression. No hypothesis on the origin of P, the
number of positions, or the overlap pattern is needed. -/
theorem norm_compress (n : q ≠ 0)
    (birth : Edge P P H a b) (next : Edge H H J c e) (exit : Edge J H T f g)
    (simple : Simple q T) (run : RationalRun l) (known : Shows l q d P) :
    ∃ m, Add l m 3 ∧ Shows m q d T := by
  have last := norm_factor birth next exit
  obtain ⟨i,hi⟩ := exit.nz
  obtain ⟨m,s,k⟩ := norm_source_buy (c := c) (e := e) (f := f) (g := g)
    next.ca next.cb exit.ca exit.cb run known (i-a.s)
  have all := last.repeated simple (i := i) ⟨i,rfl,hi⟩ k n
  obtain ⟨p,u,v⟩ := last.simple s.run all all n simple
  exact ⟨p,s.chain u,v⟩

end
end Breakpoint.Project

#print axioms Breakpoint.Project.norm_factor
#print axioms Breakpoint.Project.norm_source_buy
#print axioms Breakpoint.Project.norm_compress
