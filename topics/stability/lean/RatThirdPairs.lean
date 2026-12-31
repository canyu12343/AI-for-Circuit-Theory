import RatThirdChart

/-!
The cubic norm has four nonzero terms. If the h and k exponents do not both
vanish modulo a, the only other possible residue is the element of order two.
No assumption about valuations of the rational coefficients is made.
-/

namespace RootThree.Unrestricted

theorem disc_swap {h k : Mon} {v : Seq} (z : ∀ n, disc h k v n = 0) (n : Int) :
    disc k h v n = 0 := by
  have t := z n
  unfold disc at t ⊢
  rw [act_comm k h v]
  grind only

theorem disc_vanish {f g h k : Mon} (p : Vanishes f g h k)
    (nf : f.r ≠ 0) (ng : g.r ≠ 0) (a : f.s%3≠0) (n : Int) :
    disc h k (base f) n=0 := by
  have s := general_base nf (f:=f) (by omega)
  exact cancel_cycl a (neg_nonzero nf) (neg_nonzero ng) (s.discShift h k) (p.residue s) n

theorem half_class {f h k : Mon} (ha : f.s%3≠0) (nh : h.r ≠ 0)
    (d : ∀ n, disc h k (base f) n=0) (away : ¬f.s ∣ h.s) :
    f.s ∣ h.s+h.s ∧ (f.s ∣ k.s ∨ f.s ∣ k.s-h.s) := by
  have h₃ : ¬ f.s ∣ h.s+h.s+h.s := by
    intro e
    apply away
    apply strip_three ha
    rwa [show 3*h.s=h.s+h.s+h.s by omega]
  have z : f.s ∣ k.s ∨ f.s ∣ h.s+k.s := by
    by_cases q : f.s ∣ k.s
    · exact .inl q
    by_cases r : f.s ∣ h.s+k.s
    · exact .inr r
    have k₃ : ¬ f.s ∣ k.s+k.s+k.s := by
      intro e
      apply q
      apply strip_three ha
      rwa [show 3*k.s=k.s+k.s+k.s by omega]
    have e := cubic d 0
    rw [base_zero, Int.zero_add, Int.zero_add, base_off h₃, base_off k₃, base_off r] at e
    exfalso
    grind only
  have t : f.s ∣ k.s-h.s ∨ f.s ∣ k.s-h.s-h.s := by
    by_cases q : f.s ∣ k.s-h.s
    · exact .inl q
    by_cases r : f.s ∣ k.s-h.s-h.s
    · exact .inr r
    let n := -(h.s+h.s+h.s)
    have q₃ : ¬f.s ∣ n+k.s+k.s+k.s := by
      intro e
      apply q
      apply strip_three ha
      rwa [show 3*(k.s-h.s)=n+k.s+k.s+k.s by unfold n; omega]
    have nh₃ : ¬f.s ∣ n := fun e => h₃ (Int.dvd_neg.mp e)
    have u : ¬f.s ∣ n+h.s+k.s := by
      rw [show n+h.s+k.s=k.s-h.s-h.s by unfold n; omega]
      exact r
    have e := cubic d n
    rw [base_off nh₃,show n+h.s+h.s+h.s=0 by unfold n; omega, base_zero,
      base_off q₃,base_off u] at e
    have nz := prod_ne (prod_ne nh nh) nh
    exfalso
    grind only
  rcases z with g|g <;> rcases t with r|r
  · exact False.elim (away (by rw [show h.s=k.s-(k.s-h.s) by omega]; exact Int.dvd_sub g r))
  · exact ⟨by rw [show h.s+h.s=k.s-(k.s-h.s-h.s) by omega]; exact Int.dvd_sub g r, .inl g⟩
  · exact ⟨by rw [show h.s+h.s=h.s+k.s-(k.s-h.s) by omega]; exact Int.dvd_sub g r, .inr r⟩
  · apply False.elim
    apply away
    apply strip_three ha
    rw [show 3*h.s=h.s+k.s-(k.s-h.s-h.s) by omega]
    exact Int.dvd_sub g r

def third : Rat := (3:Rat)⁻¹

theorem third_mul : 3*third=1 := Rat.mul_inv_cancel 3 (by grind only)

theorem regular {f h k : Mon} {v : Seq} (cf : Chart (flip f) v)
    (d : ∀ n, disc h k v n=0) (hc : f.s ∣ h.s) (kd : f.s ∣ k.s) :
    PowerOfNeg f h ∧ PowerOfNeg f k := by
  obtain ⟨x,hx⟩ := Along.scalar cf.nf (y:=h) hc
  obtain ⟨y,hy⟩ := Along.scalar cf.nf (y:=k) kd
  have z := d 0
  simp only [disc, hx.as_scalar cf, hy.as_scalar cf, Mon.act_scale] at z
  simp only [Mon.scale,cf.origin,Rat.mul_one] at z
  have e := norm_definite (x:=x) (y:=y) (by grind only)
  rw [e.1] at hx
  rw [e.2] at hy
  exact ⟨hx.power,hy.power⟩

theorem half_scalar {f h k : Mon} {v : Seq} (cf : Chart (flip f) v)
    (nf : f.r ≠ 0) (nh : h.r ≠ 0) (d : ∀ n, disc h k v n=0)
    (away : ¬f.s ∣ h.s) (half : f.s ∣ h.s+h.s) (kd : f.s ∣ k.s) :
    Along f 1 (h*h) 3 ∧ (Along f 1 k 1 ∨ Along f 1 k (-1)) := by
  obtain ⟨q,hq⟩ := Along.scalar cf.nf (y:=h*h) half
  obtain ⟨s,hs⟩ := Along.scalar cf.nf (y:=k) kd
  have hh := hq.as_scalar cf
  rw [Mon.act_mul] at hh
  have e : 1+q+s*s-s=0 ∧ -1-s=0 := by
    apply cf.independent nh away (x:=h)
    intro i
    have w := d i
    simp only [disc,hh,hs.as_scalar cf,Mon.act_scale] at w
    simp only [Mon.scale] at w
    grind only
  have eq : s = -1 := by have := e.2; grind only
  have qs : -q=3 := by have := e.1; grind only
  have q' := Along.square_turned hq nf away
  rw [qs] at q'
  rw [eq] at hs
  have y := hs.turned nf
  rw [Rat.neg_neg] at y
  exact ⟨q', y.symm⟩

theorem half_pair {f h k : Mon} {v : Seq} (cf : Chart (flip f) v)
    (nf : f.r≠0) (nh : h.r≠0) (d : ∀ n, disc h k v n=0)
    (away : ¬f.s ∣ h.s) (half : f.s ∣ h.s+h.s) (kd : f.s ∣ k.s-h.s) :
    Along f 1 (h*h) third ∧ (Along f h k 1 ∨ Along f h k (-1)) := by
  obtain ⟨q,hq⟩ := Along.scalar cf.nf (y:=h*h) half
  obtain ⟨s,hs⟩ := Along.aligned cf.nf nh (x:=h) (y:=k) kd
  have hh := hq.as_scalar cf
  rw [Mon.act_mul] at hh
  have kh : k.act (h.act v) = Mon.scale s (Mon.scale q v) := by
    rw [act_comm,hs.acts cf,Mon.act_scale,hh]
  have e : 1+q+s*s*q-s*q=0 ∧ -1-s=0 := by
    apply cf.independent nh away (x:=h)
    intro i
    have w := d i
    simp only [disc,hh,hs.acts cf,Mon.act_scale,kh] at w
    simp only [Mon.scale] at w
    grind only
  have eq : s = -1 := by have := e.2; grind only
  have qs : -q=third := by have := e.1; have := third_mul; grind only
  have q' := Along.square_turned hq nf away
  rw [qs] at q'
  rw [eq] at hs
  have y := hs.turned nf
  rw [Rat.neg_neg] at y
  exact ⟨q',y.symm⟩

end RootThree.Unrestricted
