import RootFour

/-!
The residues of h and k are scalars. Positive definiteness makes each one
equal to 1, hence h and k are actual integral powers of −f (and of −g).
-/

namespace RootThree

def PowerOfNeg (f h : Mon) : Prop :=
  ∃ m : Int, h.s = f.s*m ∧ h.r = (-f.r)^m

theorem PowerOfNeg.shift {f h : Mon} {v : Seq} (p : PowerOfNeg f h)
    (hf : UnitThree f.r) (s : Shift f.s (-f.r) v) : Shift h.s h.r v := by
  obtain ⟨m,em,hm⟩ := p
  intro n
  rw [em,hm]
  exact s.iter hf.neg.ne m n

theorem scalar_act {f h : Mon} {v : Seq} {m : Int} (hf : UnitThree f.r)
    (s : Shift f.s (-f.r) v) (em : h.s = f.s*m) :
    h.act v = Mon.scale (h.r * (-f.r)^(-m)) v := by
  funext n
  simp only [Mon.act, Mon.scale, em, s.moved hf.neg.ne, Rat.mul_assoc]

theorem scalar_one {x y : Rat} {m : Int} (hy : y ≠ 0)
    (p : x * y^(-m) = 1) : x = y^m := by
  have e := pow_cancel hy m
  calc
    x = x * (y^m * y^(-m)) := by rw [e, Rat.mul_one]
    _ = (x * y^(-m)) * y^m := by grind only
    _ = _ := by rw [p, Rat.one_mul]

theorem Vanishes.powers {f g h k : Mon} (P : Vanishes f g h k)
    (hf : UnitThree f.r) (hg : UnitThree g.r) (hh : UnitThree h.r)
    (hk : UnitThree k.r) (ha : f.s % 3 ≠ 0) :
    PowerOfNeg f h ∧ PowerOfNeg f k := by
  have fs := base_shift hf (by omega)
  have z := P.disc_zero hf hg ha fs
  obtain ⟨⟨m,em⟩,⟨n,en⟩⟩ := four_terms hf hh hk ha z
  have eh := scalar_act (h := h) hf fs em
  have ek := scalar_act (h := k) hf fs en
  have r := z 0
  simp only [disc, eh, ek, Mon.act_scale] at r
  simp only [Mon.scale, base_zero, Rat.mul_one] at r
  rw [Rat.mul_comm (k.r * (-f.r)^(-n)) (h.r * (-f.r)^(-m))] at r
  have d := norm_definite r
  exact ⟨⟨m,em,scalar_one hf.neg.ne d.1⟩,⟨n,en,scalar_one hf.neg.ne d.2⟩⟩

theorem zpow_prod {x y : Rat} (hx : x ≠ 0) (hy : y ≠ 0) (n : Int) :
    (x*y)^n = x^n * y^n := by
  have hz := prod_ne hx hy
  induction n using iterInt with
  | zero => simp only [Rat.zpow_zero, Rat.one_mul]
  | up i ih =>
    rw [Rat.zpow_add_one hz, Rat.zpow_add_one hx, Rat.zpow_add_one hy, ih]
    grind only
  | down i ih =>
    rw [Rat.zpow_sub_one hz, Rat.zpow_sub_one hx, Rat.zpow_sub_one hy, Rat.inv_mul_rev, ih]
    grind only

theorem pow_positive_unique {x : Rat} (hx : 0 < x) (n : Nat) (hn : n ≠ 0)
    (h : x^n = 1) : x = 1 := by
  have big : 1 < x → ∀ i : Nat, 1 < x^(i+1) := by
    intro h₁ i
    induction i with
    | zero => simpa only [Nat.zero_add, Rat.pow_one] using h₁
    | succ k ih =>
      have t := Rat.mul_lt_mul_of_pos_right ih hx
      rw [Rat.pow_succ x (k+1)]
      grind only
  have small : x < 1 → ∀ i : Nat, x^(i+1) < 1 := by
    intro h₁ i
    induction i with
    | zero => simpa only [Nat.zero_add, Rat.pow_one] using h₁
    | succ k ih =>
      have t := Rat.mul_lt_mul_of_pos_right ih hx
      rw [Rat.pow_succ x (k+1)]
      grind only
  cases n with
  | zero => contradiction
  | succ i =>
    rcases (Rat.le_total (a := x) (b := 1)) with a|a
    · by_cases e : x = 1
      · exact e
      have t := small (Rat.lt_of_le_of_ne a e) i
      grind only
    · by_cases e : 1 = x
      · exact e.symm
      have t := big (Rat.lt_of_le_of_ne a e) i
      grind only

theorem rational_torsion {x : Rat} {n : Int} (hx : x ≠ 0) (hn : n ≠ 0)
    (p : x^n = 1) : x = 1 ∨ x = -1 := by
  have z : x^(n.natAbs) = 1 := by
    rw [← Rat.zpow_natCast]
    rcases Int.natAbs_eq n with q|q
    · rw [← q, p]
    · have t := pow_cancel hx n
      rw [p,Rat.one_mul] at t
      rw [show (↑n.natAbs : Int) = -n by omega, t]
  have pos := Rat.lt_of_le_of_ne (square_nonnegative x) (Ne.symm (prod_ne hx hx))
  have aff : (x*x)^(n.natAbs) = 1 := by
    rw [← Rat.zpow_natCast, zpow_prod hx hx, Rat.zpow_natCast, z, Rat.one_mul]
  have e := pow_positive_unique pos n.natAbs (by omega) aff
  have t : (x-1)*(x+1) = 0 := by grind only
  have := Rat.mul_eq_zero.mp t
  grind only

/-- If w·b=m·a, the image of (−g)^w at f=−1 is a rational root of unity. -/
theorem PowerOfNeg.torsion {f g h : Mon} {m w : Int}
    (p : PowerOfNeg f h) (q : PowerOfNeg g h)
    (hf : UnitThree f.r) (hg : UnitThree g.r)
    (ha : f.s ≠ 0) (hc : h.s ≠ 0)
    (e : g.s * w = f.s * m) :
    (-g.r)^w * (-f.r)^(-m) = 1 ∨ (-g.r)^w * (-f.r)^(-m) = -1 := by
  obtain ⟨l,el,pl⟩ := p
  obtain ⟨n,en,pn⟩ := q
  have hn : n ≠ 0 := by intro z; rw [z, Int.mul_zero] at en; contradiction
  have eln : l * w = m * n := by
    apply Int.eq_of_mul_eq_mul_left ha
    calc
      _ = h.s*w := by rw [← Int.mul_assoc, ← el]
      _ = g.s*w*n := by rw [en]; grind only
      _ = _ := by rw [e, Int.mul_assoc]
  have ny := pow_ne hg.neg.ne w
  have nz := pow_ne hf.neg.ne (-m)
  apply rational_torsion (prod_ne ny nz) hn
  rw [zpow_prod ny nz, ← pow_mul hg.neg.ne, ← pow_mul hf.neg.ne, Int.mul_comm w n,
    pow_mul hg.neg.ne n w, ← pn, pl, ← pow_mul hf.neg.ne l w, eln, Int.neg_mul]
  exact pow_cancel hf.neg.ne _

theorem PowerOfNeg.inverse {f h k : Mon}
    (p : PowerOfNeg f h) (q : PowerOfNeg f k) (hf : UnitThree f.r)
    (ha : f.s ≠ 0) (e : h.s + k.s = 0) : h*k = 1 := by
  obtain ⟨m,em,pm⟩ := p
  obtain ⟨n,en,pn⟩ := q
  have z : m+n = 0 := by
    apply Int.eq_of_mul_eq_mul_left ha
    rw [Int.mul_add, ← em, ← en, e, Int.mul_zero]
  show Mon.mk (h.r*k.r) (h.s+k.s) = Mon.mk 1 0
  rw [e,pm,pn,← Rat.zpow_add hf.neg.ne,z,Rat.zpow_zero]

end RootThree
