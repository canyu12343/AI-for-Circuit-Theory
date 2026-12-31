import RootMoment

namespace RootThree

def Normal (f g h k : Mon) : Prop :=
  (∃ m : Int, g.s = f.s*m ∧ g.r = (-f.r)^m) ∧
  W h.s k.s = 6 * (f.s : Rat) * ((h.s : Rat) - (k.s : Rat))

theorem base_at {f : Mon} {m t : Int} (hf : UnitThree f.r) (ha : f.s ≠ 0)
    (e : t = f.s*m) : base f t = (-f.r)^(-m) := by
  have r := (base_shift hf ha).moved hf.neg.ne m 0
  rw [Int.zero_add, base_zero, Rat.mul_one, ← e] at r
  exact r

theorem Moment.multiple {f g h k : Mon} (q : Moment f g h k (base f))
    (ph : PowerOfNeg f h) (qh : PowerOfNeg g h)
    (hf : UnitThree f.r) (hg : UnitThree g.r)
    (ha : f.s ≠ 0) (hc : h.s ≠ 0) (d : f.s ∣ g.s) :
    Normal f g h k := by
  obtain ⟨m,em⟩ := d
  have z₁ := base_at hf ha em
  have z₂ := (base_shift hf ha).moved hf.neg.ne m g.s
  rw [← em, z₁] at z₂
  have e := q 0
  rw [base_zero, Int.zero_add, z₁, z₂, Rat.mul_one] at e
  have sign := ph.torsion qh hf hg ha hc (m := m) (w := 1)
    (by rw [Int.mul_one,em])
  rw [Rat.zpow_one, Rat.neg_mul] at sign
  have nw := W_ne (c := (h.s:Rat)) (by simpa using hc) (k.s:Rat)
  have j : g.r * (-f.r)^(-m) = 1 := by
    rcases sign with s|s
    · have t := AminusBplusC f.s h.s k.s
      have u : g.r*g.r*((-f.r)^(-m)*(-f.r)^(-m)) = 1 := by
        rw [show g.r*g.r*((-f.r)^(-m)*(-f.r)^(-m)) =
             (g.r*(-f.r)^(-m))*(g.r*(-f.r)^(-m)) by grind only]
        grind only
      grind only
    · grind only
  have z : g.r*g.r*((-f.r)^(-m)*(-f.r)^(-m)) = 1 := by
    rw [show g.r*g.r*((-f.r)^(-m)*(-f.r)^(-m)) =
         (g.r*(-f.r)^(-m))*(g.r*(-f.r)^(-m)) by grind only, j, Rat.one_mul]
  refine ⟨⟨m,em,scalar_one hf.neg.ne j⟩,?_⟩
  have t := AplusBplusC f.s h.s k.s
  grind only

theorem Moment.not_multiple {f g h k : Mon} (q : Moment f g h k (base f))
    (ph : PowerOfNeg f h) (qh : PowerOfNeg g h)
    (hf : UnitThree f.r) (hg : UnitThree g.r)
    (ha : f.s ≠ 0) (hc : h.s ≠ 0) (d : ¬ f.s ∣ g.s) :
    h.s + k.s = 0 := by
  have neg : ¬ f.s ∣ -g.s := fun p => d (Int.dvd_neg.mp p)
  have b₀ : B f.s h.s k.s = 0 := by
    have t := q (-g.s)
    rw [show -g.s+g.s=0 by omega, Int.zero_add, base_off neg, base_off d, base_zero] at t
    have e : B f.s h.s k.s * g.r = 0 := by grind only
    exact (Rat.mul_eq_zero.mp e).resolve_right hg.ne
  have nw := W_ne (c := (h.s:Rat)) (by simpa using hc) (k.s:Rat)
  have ac : A f.s h.s k.s + C f.s h.s k.s ≠ 0 := by
    have := AminusBplusC f.s h.s k.s
    grind only
  have r := q 0
  rw [base_zero, Int.zero_add, Rat.mul_one, b₀, Rat.zero_mul, Rat.add_zero] at r
  have dv : f.s ∣ g.s+g.s := by
    by_cases s : f.s ∣ g.s+g.s
    · exact s
    have sn : ¬ f.s ∣ -(g.s+g.s) := fun t => s (Int.dvd_neg.mp t)
    have t := q (-(g.s+g.s))
    rw [base_off sn, show -(g.s+g.s)+g.s+g.s=0 by omega, base_zero, b₀] at t
    rw [base_off s] at r
    have eq : A f.s h.s k.s * (g.r*g.r) = 0 := by grind only
    have a₀ := (Rat.mul_eq_zero.mp eq).resolve_right (prod_ne hg.ne hg.ne)
    exact False.elim (ac (by grind only))
  obtain ⟨m,em⟩ := dv
  rw [base_at hf ha em] at r
  have sign := ph.torsion qh hf hg ha hc (m := m) (w := 2)
    (by rw [show g.s * 2=g.s+g.s by omega, em])
  have g₂ : (-g.r)^(2:Int) = g.r*g.r := by
    rw [show (2:Int)=1+1 by omega, Rat.zpow_add_one hg.neg.ne, Rat.zpow_one]
    grind only
  rw [g₂] at sign
  have e : A f.s h.s k.s = C f.s h.s k.s := by
    rcases sign with s|s <;> rw [s] at r <;> grind only
  unfold A C at e
  have z : (f.s:Rat) * ((h.s:Rat)+(k.s:Rat)) = 0 := by grind only
  have ne : (f.s:Rat) ≠ 0 := by simpa using ha
  have t := (Rat.mul_eq_zero.mp z).resolve_left ne
  exact Rat.intCast_eq_zero_iff.mp (by rw [Rat.intCast_add,t])

theorem Normal.symm_force {f g h k : Mon} (p : Normal f g h k) (q : Normal g f h k)
    (ha : f.s ≠ 0) (hc : h.s ≠ 0) : f.s = g.s ∧ f.r + g.r = 0 := by
  obtain ⟨⟨m,em,pm⟩,left⟩ := p
  have right := q.2
  have nw := W_ne (c := (h.s:Rat)) (by simpa using hc) (k.s:Rat)
  have d : (h.s:Rat)-(k.s:Rat) ≠ 0 := by
    intro e
    exact nw (by rw [left,e,Rat.mul_zero])
  have z : ((f.s:Rat)-(g.s:Rat))*((h.s:Rat)-(k.s:Rat)) = 0 := by grind only
  have e := (Rat.mul_eq_zero.mp z).resolve_right d
  have eq : f.s = g.s := Rat.intCast_inj.mp (by grind only)
  have t : m = 1 := Int.eq_of_mul_eq_mul_left ha (by rw [← em, Int.mul_one,eq])
  rw [t,Rat.zpow_one] at pm
  exact ⟨eq,by grind only⟩

/-- The actual arithmetic needed by the proof is weaker than the grade
    constraints: a,b are prime to 3, c is nonzero, and all four coefficients
    are rational units at 3. No bound on any exponent occurs. -/
theorem Vanishes.rigidity {f g h k : Mon} (p : Vanishes f g h k)
    (hf : UnitThree f.r) (hg : UnitThree g.r)
    (hh : UnitThree h.r) (hk : UnitThree k.r)
    (ha : f.s % 3 ≠ 0) (hb : g.s % 3 ≠ 0) (hc : h.s ≠ 0) :
    (f.s = g.s ∧ f.r + g.r = 0) ∨ h*k = 1 := by
  have na : f.s ≠ 0 := by omega
  have nb : g.s ≠ 0 := by omega
  obtain ⟨ph,pk⟩ := p.powers hf hg hh hk ha
  obtain ⟨qh,qk⟩ := p.swap.powers hg hf hh hk hb
  have fs := base_shift hf na
  have gs := base_shift hg nb
  have x := p.moment fs (ph.shift hf fs) (pk.shift hf fs)
  have y := p.swap.moment gs (qh.shift hg gs) (qk.shift hg gs)
  by_cases sd : h.s+k.s=0
  · exact .inr (ph.inverse pk hf na sd)
  have d : f.s ∣ g.s := by
    by_cases e : f.s ∣ g.s
    · exact e
    exact False.elim (sd (x.not_multiple ph qh hf hg na hc e))
  have e : g.s ∣ f.s := by
    by_cases t : g.s ∣ f.s
    · exact t
    exact False.elim (sd (y.not_multiple qh ph hg hf nb hc t))
  have u := x.multiple ph qh hf hg na hc d
  have v := y.multiple qh ph hg hf nb hc e
  exact .inl (u.symm_force v na hc)

end RootThree
