import RatThirdPairs

/-!
A quadratic in g with coefficients in the two-dimensional span of 1,x.
If the linear coefficient is nonzero, g is either scalar or scalar times x.
This follows by inspecting the residues b and b+r, r the exponent of x.
-/

namespace RootThree.Unrestricted

def Quadratic (g : Mon) (v w : Seq) (A B C D E F : Rat) : Prop :=
  ∀ i, A*v i + B*w i + C*g.act v i + D*g.act w i +
    E*g.act (g.act v) i + F*g.act (g.act w) i = 0

def Possible (q A B C D E F : Rat) : Prop :=
  (∃ z : Rat, A+C*z+E*z*z=0 ∧ B+D*z+F*z*z=0) ∨
  (∃ z : Rat, A+D*z*q+E*z*z*q=0 ∧ B+C*z+F*z*z*q=0)

namespace Quadratic

variable {f g x : Mon} {v : Seq} {A B C D E F q : Rat}

theorem locate (p : Quadratic g v (x.act v) A B C D E F)
    (cf : Chart f v) (nx : x.r≠0) (ng : g.r≠0)
    (away : ¬f.s ∣ x.s) (half : f.s ∣ x.s+x.s)
    (linear : C≠0 ∨ D≠0) : f.s ∣ g.s ∨ f.s ∣ g.s-x.s := by
  by_cases e : f.s ∣ g.s
  · exact .inl e
  by_cases t : f.s ∣ g.s-x.s
  · exact .inr t
  have add : ¬ f.s ∣ g.s+x.s := by
    intro m
    apply t
    rw [show g.s-x.s=g.s+x.s-(x.s+x.s) by omega]
    exact Int.dvd_sub m half
  have n₁ := cf.off _ e
  have n₂ := cf.off _ t
  have n₃ := cf.off _ add
  have m₁ := cf.off (-g.s) (fun s => e (Int.dvd_neg.mp s))
  have m₂ := cf.off (-(g.s-x.s)) (fun s => t (Int.dvd_neg.mp s))
  have m₃ := cf.off (-(g.s+x.s)) (fun s => add (Int.dvd_neg.mp s))
  rcases linear with c|d
  · have z := p (-g.s)
    simp only [Mon.act] at z
    rw [m₁,show -g.s+x.s= -(g.s-x.s) by omega,m₂,
        show -g.s+g.s=0 by omega,cf.origin,Int.zero_add,Int.zero_add,
        cf.off _ away,n₁,n₃] at z
    exact False.elim (prod_ne c ng (by grind only))
  · have z := p (-(g.s+x.s))
    simp only [Mon.act] at z
    have neg := cf.off (-x.s) (fun s => away (Int.dvd_neg.mp s))
    rw [m₃,show -(g.s+x.s)+x.s= -g.s by omega,m₁,
        show -(g.s+x.s)+g.s= -x.s by omega,neg,
        show -x.s+x.s=0 by omega,cf.origin,
        show -x.s+g.s=g.s-x.s by omega,n₂, show g.s-x.s+x.s=g.s by omega,n₁] at z
    exact False.elim (prod_ne (prod_ne d ng) nx (by grind only))

theorem possible (p : Quadratic g v (x.act v) A B C D E F)
    (cf : Chart f v) (nx : x.r≠0) (ng : g.r≠0) (away : ¬f.s ∣ x.s)
    (sq : Along f 1 (x*x) q) (linear : C≠0 ∨ D≠0) :
    Possible q A B C D E F := by
  have half : f.s ∣ x.s+x.s := by
    obtain ⟨m,em,_⟩ := sq
    exact ⟨m,by simpa only [Mon.mul_s,Mon.one_s,Int.zero_add] using em⟩
  rcases p.locate cf nx ng away half linear with t|t
  · obtain ⟨z,hz⟩ := Along.scalar cf.nf (y:=g) t
    have gv := hz.as_scalar cf
    have gw : g.act (x.act v) = Mon.scale z (x.act v) := by
      rw [act_comm,gv,Mon.act_scale]
    refine .inl ⟨z,?_⟩
    apply cf.independent nx away (x:=x)
    intro i
    have s := p i
    simp only [gv,gw,Mon.act_scale] at s
    simp only [Mon.scale] at s
    grind only
  · obtain ⟨z,hz⟩ := Along.aligned cf.nf nx (y:=g) t
    have gv := hz.acts cf
    have xx := sq.as_scalar cf
    rw [Mon.act_mul] at xx
    have gw : g.act (x.act v) = Mon.scale z (Mon.scale q v) := by
      rw [act_comm,gv,Mon.act_scale,xx]
    refine .inr ⟨z,?_⟩
    apply cf.independent nx away (x:=x)
    intro i
    have s := p i
    simp only [gv,gw,Mon.act_scale] at s
    simp only [Mon.scale] at s
    grind only

end Quadratic

/-- Evaluate the signed 18-term equation on the positive chart f=1. -/
theorem positive_expansion {f g h k : Mon} {v : Seq} (p : Vanishes f g h k)
    (cf : Chart f v) (i : Int) :
    (v i + h.act (h.act v) i - h.act (k.act v) i + h.act v i
       - k.act (k.act v) i - k.act v i) +
    (g.act v i - g.act (h.act (h.act v)) i - g.act (h.act (k.act v)) i +
       g.act (h.act v) i - g.act (k.act (k.act v)) i + g.act (k.act v) i) +
    (g.act (g.act v) i - g.act (g.act (h.act (h.act v))) i -
       g.act (g.act (h.act (k.act v))) i - g.act (g.act (h.act v)) i +
       g.act (g.act (k.act (k.act v))) i + g.act (g.act (k.act v)) i)=0 := by
  have z := p.sample v (fun _ => 1) i
  simp only [expanded,Mon.act_mul,cf.mono,Rat.one_mul] at z
  grind only

end RootThree.Unrestricted
