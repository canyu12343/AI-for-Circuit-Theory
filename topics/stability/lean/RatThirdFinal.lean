import RatThirdReject

/-!
Use the degree-two moment identity after the exceptional cases have been
eliminated, now for arbitrary nonzero rational coefficients.
-/

namespace RootThree.Unrestricted

variable {f g h k : Mon}

theorem shift_power (p : PowerOfNeg f h) {v : Seq} (nf : f.r≠0)
    (s : Shift f.s (-f.r) v) : Shift h.s h.r v := by
  obtain ⟨m,em,hm⟩ := p
  intro n
  rw [em,hm]
  exact s.iter (neg_nonzero nf) m n

theorem opposite_exponents (p : PowerOfNeg f h) (q : PowerOfNeg f k)
    (nf : f.r≠0) (a : f.s≠0) (e : h.s+k.s=0) : h*k=1 := by
  obtain ⟨m,em,pm⟩ := p
  obtain ⟨n,en,pn⟩ := q
  have z : m+n = 0 := by
    apply Int.eq_of_mul_eq_mul_left a
    rw [Int.mul_add, ← em, ← en, e, Int.mul_zero]
  show Mon.mk (h.r*k.r) (h.s+k.s) = Mon.mk 1 0
  rw [e,pm,pn,← Rat.zpow_add (neg_nonzero nf),z,Rat.zpow_zero]

/-- Whenever a power of g is a scalar modulo 1+f it is a rational root
of unity. We use this for the first and second powers. -/
theorem ratio_sign {w m : Int} (p : PowerOfNeg f h) (q : PowerOfNeg g h)
    (nf : f.r≠0) (ng : g.r≠0) (a : f.s≠0) (c : h.s≠0)
    (e : g.s*w = f.s*m) :
    (-g.r)^w * (-f.r)^(-m) = 1 ∨ (-g.r)^w * (-f.r)^(-m) = -1 := by
  obtain ⟨l,el,pl⟩ := p
  obtain ⟨n,en,pn⟩ := q
  have hn : n ≠ 0 := by intro z; rw [z, Int.mul_zero] at en; contradiction
  have eln : l*w=m*n := by
    apply Int.eq_of_mul_eq_mul_left a
    calc
      _ = h.s*w := by rw [← Int.mul_assoc, ← el]
      _ = g.s*w*n := by rw [en]; grind only
      _ = _ := by rw [e, Int.mul_assoc]
  have df := neg_nonzero nf
  have dg := neg_nonzero ng
  have ny := pow_ne dg w
  have nz := pow_ne df (-m)
  apply rational_torsion (prod_ne ny nz) hn
  rw [zpow_prod ny nz, ← pow_mul dg, ← pow_mul df, Int.mul_comm w n,
    pow_mul dg n w, ← pn, pl, ← pow_mul df l w, eln, Int.neg_mul]
  exact pow_cancel df _

theorem normal {v : Seq} (M : Moment f g h k v) (cf : Chart (flip f) v)
    (p : PowerOfNeg f h) (q : PowerOfNeg g h)
    (nf : f.r≠0) (ng : g.r≠0) (a : f.s≠0) (c : h.s≠0) (s : h.s+k.s≠0) :
    Normal f g h k := by
  have move : ∀ (i m : Int), v (i+f.s*m)=(-f.r)^(-m)*v i :=
    fun i m => cf.step.moved cf.nf m i
  have z := M 0
  rw [cf.origin,Int.zero_add,Rat.mul_one] at z
  have nw := W_ne (c := (h.s:Rat)) (by simpa using c) (k.s:Rat)
  have alt := AminusBplusC f.s h.s k.s
  by_cases div : f.s ∣ g.s
  · obtain ⟨m,em⟩ := div
    have i₁ := move 0 m
    have i₂ := move g.s m
    rw [Int.zero_add,← em,cf.origin,Rat.mul_one] at i₁
    rw [← em,i₁] at i₂
    rw [i₂,i₁] at z
    have sign := ratio_sign (w:=1) (m:=m) p q nf ng a c (by rw [Int.mul_one,em])
    rw [Rat.zpow_one,Rat.neg_mul] at sign
    have sq : g.r*g.r*((-f.r)^(-m)*(-f.r)^(-m))=1 := by
      rw [show g.r*g.r*((-f.r)^(-m)*(-f.r)^(-m)) =
        (g.r*(-f.r)^(-m))*(g.r*(-f.r)^(-m)) by grind only]
      grind only
    rw [sq,Rat.mul_one] at z
    have j : g.r*(-f.r)^(-m)=1 := by grind only
    refine ⟨⟨m,em,scalar_one (neg_nonzero nf) j⟩,?_⟩
    have := AplusBplusC f.s h.s k.s
    grind only
  have neg : ¬f.s ∣ -g.s := fun t => div (Int.dvd_neg.mp t)
  have b₀ : B f.s h.s k.s = 0 := by
    have t := M (-g.s)
    rw [show -g.s+g.s=0 by omega,Int.zero_add,cf.off _ neg,cf.off _ div,cf.origin] at t
    have e : B f.s h.s k.s * g.r=0 := by grind only
    exact (Rat.mul_eq_zero.mp e).resolve_right ng
  rw [b₀,Rat.zero_mul,Rat.add_zero] at z
  have ac : A f.s h.s k.s + C f.s h.s k.s ≠ 0 := by grind only
  have div₂ : f.s ∣ g.s+g.s := by
    by_cases e : f.s ∣ g.s+g.s
    · exact e
    have e' : ¬ f.s ∣ -(g.s+g.s) := fun t => e (Int.dvd_neg.mp t)
    have t := M (-(g.s+g.s))
    rw [cf.off _ e',show -(g.s+g.s)+g.s+g.s=0 by omega,cf.origin,b₀] at t
    rw [cf.off _ e] at z
    have eq : A f.s h.s k.s * (g.r*g.r)=0 := by grind only
    have a₀ := (Rat.mul_eq_zero.mp eq).resolve_right (prod_ne ng ng)
    exact False.elim (ac (by grind only))
  obtain ⟨m,em⟩ := div₂
  have i₂ := move 0 m
  rw [Int.zero_add,← em,cf.origin,Rat.mul_one] at i₂
  rw [i₂] at z
  have sign := ratio_sign (w:=2) (m:=m) p q nf ng a c (by rw [show g.s*2=g.s+g.s by omega,em])
  have g₂ : (-g.r)^(2:Int)=g.r*g.r := by
    rw [show (2:Int)=1+1 by omega,Rat.zpow_add_one (neg_nonzero ng),Rat.zpow_one]
    grind only
  rw [g₂] at sign
  have e : A f.s h.s k.s=C f.s h.s k.s := by
    rcases sign with t|t <;> rw [t] at z <;> grind only
  unfold A C at e
  have q₀ : (f.s:Rat)*((h.s:Rat)+(k.s:Rat))=0 := by grind only
  have ne : (f.s:Rat) ≠ 0 := by simpa using a
  have t := (Rat.mul_eq_zero.mp q₀).resolve_left ne
  exact False.elim (s (Rat.intCast_eq_zero_iff.mp (by rw [Rat.intCast_add,t])))

theorem rigidity (P : Vanishes f g h k)
    (nf : f.r≠0) (ng : g.r≠0) (nh : h.r≠0) (nk : k.r≠0)
    (a : f.s%3≠0) (b : g.s%3≠0) (c : h.s≠0) :
    (f.s=g.s ∧ f.r+g.r=0) ∨ h*k=1 := by
  have na : f.s≠0 := by omega
  have nb : g.s≠0 := by omega
  obtain ⟨ph,pk⟩ := powers P nf ng nh nk a
  obtain ⟨qh,qk⟩ := powers P.swap ng nf nh nk b
  by_cases s : h.s+k.s=0
  · exact .inr (opposite_exponents ph pk nf na s)
  have cf := negative_chart (f:=f) nf na
  have cg := negative_chart (f:=g) ng nb
  have sf : Shift f.s (-f.r) (base f) := cf.step
  have sg : Shift g.s (-g.r) (base g) := cg.step
  have m := P.moment sf (shift_power ph nf sf) (shift_power pk nf sf)
  have n := P.swap.moment sg (shift_power qh ng sg) (shift_power qk ng sg)
  have left := normal m cf ph qh nf ng na c s
  have right := normal n cg qh ph ng nf nb c s
  exact .inl (left.symm_force right na c)

end RootThree.Unrestricted

namespace RootThree

/-- No valuation condition at any prime. Coefficients are arbitrary nonzero
rationals, and the full grade congruences can be weakened to the three
displayed hypotheses on the exponents. -/
theorem order_three_rationals {f g h k : Mon}
    (nf : f.r ≠ 0) (ng : g.r ≠ 0) (nh : h.r ≠ 0) (nk : k.r ≠ 0)
    (a : f.s%3≠0) (b : g.s%3≠0) (c : h.s≠0) (p : Identity f g h k) :
    Poly.Equal [f,g] [] ∨ h*k=1 :=
  (Unrestricted.rigidity p.vanishes nf ng nh nk a b c).imp sum_zero id

theorem order_three_nonzero {f g h k : Mon}
    (nf : f.r ≠ 0) (ng : g.r ≠ 0) (nh : h.r ≠ 0) (nk : k.r ≠ 0)
    (d : Grades f g h k) (p : Identity f g h k) :
    Poly.Equal [f,g] [] ∨ h*k=1 := by
  obtain ⟨a,b,c,_⟩ := d
  exact order_three_rationals nf ng nh nk a (by omega) (by omega) p

end RootThree

#print axioms RootThree.order_three_rationals
#print axioms RootThree.order_three_nonzero
