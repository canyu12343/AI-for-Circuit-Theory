import RootForms

/-!
A coefficient functional on the quotient by 1+f: its translates convert
congruence modulo that binomial into explicit identities over Rat. No choice
of an algebraic root or ambient extension field is necessary.
-/

namespace RootThree

def Shift (a : Int) (y : Rat) (v : Seq) : Prop :=
  ∀ n : Int, y * v (n+a) = v n

namespace Shift

theorem iter {a : Int} {y : Rat} {v : Seq} (p : Shift a y v)
    (hy : y ≠ 0) (m n : Int) : y^m * v (n+a*m) = v n := by
  induction m using iterInt with
  | zero => simp only [Rat.zpow_zero, Int.mul_zero, Int.add_zero, Rat.one_mul]
  | up k ih =>
    rw [Rat.zpow_add_one hy, show n+a*(k+1)=n+a*k+a by grind only,
      Rat.mul_assoc, p, ih]
  | down k ih =>
    rw [Rat.zpow_sub_one hy, show n+a*(k-1)=n+a*k-a by grind only]
    have e := p (n+a*k-a)
    rw [show n+a*k-a+a=n+a*k by omega] at e
    rw [← e, Rat.mul_assoc, ← Rat.mul_assoc y⁻¹, Rat.inv_mul_cancel y hy,
      Rat.one_mul, ih]

theorem moved {a : Int} {y : Rat} {v : Seq} (p : Shift a y v)
    (hy : y ≠ 0) (m n : Int) : v (n+a*m) = y^(-m) * v n := by
  have it := p.iter hy m n
  calc
    v (n+a*m) = 1 * v (n+a*m) := (Rat.one_mul _).symm
    _ = y ^ (-m) * (y^m * v (n+a*m)) := by
      rw [← Rat.mul_assoc, Rat.mul_comm (y^(-m)), pow_cancel hy, Rat.one_mul]
    _ = _ := by rw [it]

theorem step {a : Int} {y : Rat} {v : Seq} (p : Shift a y v)
    (hy : y ≠ 0) (n : Int) : v (n+a) = y⁻¹ * v n := by
  have h := p.moved hy 1 n
  rw [Int.mul_one, Rat.zpow_neg, Rat.zpow_one] at h
  exact h

theorem mono {a : Int} {y : Rat} {v : Seq} (p : Shift a y v)
    (m : Mon) : Shift a y (m.act v) := by
  intro n
  simp only [Mon.act, show n+a+m.s=n+m.s+a by omega]
  rw [← Rat.mul_assoc, Rat.mul_comm y, Rat.mul_assoc, p]

theorem act {f : Mon} {v : Seq} (p : Shift f.s f.r v) : f.act v = v :=
  funext p

theorem negAct {f : Mon} {v : Seq} (p : Shift f.s (-f.r) v) :
    f.act v = Mon.scale (-1) v := by
  funext n
  have := p n
  simp only [Mon.act, Mon.scale]
  grind only

end Shift

def base (f : Mon) (n : Int) : Rat :=
  if f.s ∣ n then (-f.r)^(-(n/f.s)) else 0

theorem base_zero (f : Mon) : base f 0 = 1 := by
  simp [base]

theorem base_off {f : Mon} {n : Int} (h : ¬f.s ∣ n) : base f n = 0 :=
  ite_eq_right h

theorem base_unit {f : Mon} {n : Int} (h : UnitThree f.r) (hn : f.s ∣ n) :
    UnitThree (base f n) := by
  unfold base
  rw [ite_eq_left hn]
  exact h.neg.pow _

theorem base_shift {f : Mon} (hf : UnitThree f.r) (ha : f.s ≠ 0) :
    Shift f.s (-f.r) (base f) := by
  intro n
  by_cases t : f.s ∣ n
  · have p := Int.dvd_add t (Int.dvd_refl f.s)
    unfold base
    rw [ite_eq_left t, ite_eq_left p, Int.add_ediv_of_dvd_right (Int.dvd_refl f.s), Int.ediv_self ha]
    calc
      _ = (-f.r)^(1:Int) * (-f.r)^(-(n/f.s+1)) := by rw [Rat.zpow_one]
      _ = _ := by rw [← Rat.zpow_add hf.neg.ne, show 1 + -(n/f.s+1) = -(n/f.s) by omega]
  · have p : ¬ f.s ∣ n+f.s := by
      intro d
      have := Int.dvd_sub d (Int.dvd_refl f.s)
      rw [Int.add_sub_cancel] at this
      contradiction
    rw [base_off p, base_off t, Rat.mul_zero]

theorem cycle_three {w : Seq} (p : ∀ i : Int, w i + w (i+1) + w (i+2) = 0)
    {a : Int} (ha : a % 3 ≠ 0) : w 0 + w a + w (a+a) = 0 := by
  have period : Shift 3 1 w := by
    intro n
    have t := p (n+1)
    rw [show n+1+1=n+2 by omega, show n+1+2=n+3 by omega] at t
    have s := p n
    grind only
  have pw : ∀ t : Int, (1 : Rat)^t = 1 := by
    have h : (1:Rat) ≠ 0 := by grind only
    intro t
    induction t using iterInt with
    | zero => rw [Rat.zpow_zero]
    | up i ih => rw [Rat.zpow_add_one h,ih,Rat.mul_one]
    | down i ih => rw [Rat.zpow_sub_one h,ih,Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1), Rat.mul_one]
  have red : ∀ i : Int, w i = w (i % 3) := by
    intro i
    have t := period.iter (by grind only) (i/3) (i%3)
    rw [pw, Rat.one_mul, show i%3 + 3*(i/3) = i by omega] at t
    exact t
  have t := p 0
  rw [red a, red (a+a)]
  rcases show a % 3 = 1 ∨ a % 3 = 2 by omega with q|q
  · rw [q, show (a+a)%3 = 2 by omega]
    exact t
  · rw [q, show (a+a)%3 = 1 by omega]
    grind only

/-- Φ(g)=1−g+g² is injective on the quotient by 1+f. -/
theorem cancel_cycl {a b : Int} {y z : Rat} {v : Seq}
    (ha : a % 3 ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (s : Shift a y v)
    (h : ∀ n : Int, v n + z * v (n+b) + z*z * v (n+b+b) = 0)
    (n : Int) : v n = 0 := by
  let w : Seq := fun j => z^j * v (n+b*j)
  have step : ∀ j : Int, w j + w (j+1) + w (j+2) = 0 := by
    intro j
    unfold w
    rw [show n+b*(j+1)=n+b*j+b by grind only, show n+b*(j+2)=n+b*j+b+b by grind only,
        show j+2=j+1+1 by omega, Rat.zpow_add_one hz (j+1), Rat.zpow_add_one hz j]
    have e := congrArg (z^j * ·) (h (n+b*j))
    grind only
  have t := cycle_three step ha
  unfold w at t
  rw [Rat.zpow_zero, Int.mul_zero, Int.add_zero, Rat.one_mul,
      Int.mul_comm b a, s.moved hy b n, Rat.zpow_add hz a a, Int.mul_comm b (a+a),
      show n+(a+a)*b=n+a*b+a*b by grind only, s.moved hy b (n+a*b), s.moved hy b n] at t
  have p : (1 + z^a * y^(-b) + (z^a * y^(-b))*(z^a * y^(-b))) * v n = 0 := by
    grind only
  exact (Rat.mul_eq_zero.mp p).resolve_left (cycl_nonzero _)

end RootThree
