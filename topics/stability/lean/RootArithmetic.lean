import Init

/-!
Arithmetic for the order-three argument. In fact any rational coefficient
which is a unit at 3 can play the role of a signed integral power of two.
-/

namespace RootThree

theorem square_nonnegative (x : Rat) : 0 ≤ x * x := by
  rcases (Rat.le_total (a := 0) (b := x)) with h|h
  · exact Rat.mul_nonneg h h
  have nh : 0 ≤ -x := by grind only
  have := Rat.mul_nonneg nh nh
  grind only

theorem cycl_nonzero (x : Rat) : 1 + x + x*x ≠ 0 := by
  have := square_nonnegative (1 + 2*x)
  grind only

theorem norm_definite {x y : Rat}
    (h : 1 + x*x + y*y - x - y - x*y = 0) : x = 1 ∧ y = 1 := by
  have n := square_nonnegative (2*x-y-1)
  have m := square_nonnegative (y-1)
  have h₁ : (2*x-y-1)*(2*x-y-1) = 0 := by grind only
  have h₂ : (y-1)*(y-1) = 0 := by grind only
  have := Rat.mul_eq_zero.mp h₁
  have := Rat.mul_eq_zero.mp h₂
  grind only

theorem prod_ne {x y : Rat} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 :=
  fun h => (Rat.mul_eq_zero.mp h).elim hx hy

theorem pow_ne {q : Rat} (hq : q ≠ 0) (n : Int) : q ^ n ≠ 0 := by
  have h : q ^ n * q ^ (-n) = 1 := by
    rw [← Rat.zpow_add hq, Int.add_right_neg, Rat.zpow_zero]
  grind only

theorem iterInt {P : Int → Prop} (zero : P 0)
    (up : ∀ n, P n → P (n + 1)) (down : ∀ n, P n → P (n - 1))
    (n : Int) : P n := by
  have pos : ∀ m : Nat, P (↑m) := by
    intro m
    induction m with
    | zero => exact zero
    | succ k ih => exact up k ih
  have neg : ∀ m : Nat, P (-↑m) := by
    intro m
    induction m with
    | zero => exact zero
    | succ k ih =>
      rw [show -(↑(k+1 : Nat) : Int) = -(↑k : Int) - 1 by omega]
      exact down _ ih
  rcases n with m|m
  · exact pos m
  · exact neg (m + 1)

theorem pow_mul {q : Rat} (hq : q ≠ 0) (n m : Int) :
    q ^ (n * m) = (q ^ n) ^ m := by
  have hn := pow_ne hq n
  induction m using iterInt with
  | zero => simp
  | up k ih =>
    rw [Int.mul_add, Int.mul_one, Rat.zpow_add hq, ih, Rat.zpow_add_one hn]
  | down k ih =>
    rw [Int.mul_sub, Int.mul_one, Int.sub_eq_add_neg, Rat.zpow_add hq, ih,
      Rat.zpow_neg, Rat.zpow_sub_one hn]

theorem pow_cancel {q : Rat} (hq : q ≠ 0) (n : Int) :
    q ^ n * q ^ (-n) = 1 := by
  rw [← Rat.zpow_add hq, Int.add_right_neg, Rat.zpow_zero]

theorem mod_prod {a b : Int} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    (a * b) % 3 ≠ 0 := by
  rw [Int.mul_emod]
  rcases show a % 3 = 1 ∨ a % 3 = 2 by omega with p|p <;>
    rcases show b % 3 = 1 ∨ b % 3 = 2 by omega with q|q <;>
    rw [p, q] <;> decide

theorem strip_three {a b : Int} (ha : a % 3 ≠ 0) (d : a ∣ 3*b) : a ∣ b := by
  obtain ⟨m, hm⟩ := d
  have h₀ : m % 3 = 0 := by
    by_cases h : m % 3 = 0
    · exact h
    have := mod_prod ha h
    omega
  refine ⟨m / 3, ?_⟩
  have e : m = 3*(m/3) := by omega
  have r : 3*b = 3*(a*(m/3)) := by
    calc
      3*b = a*m := hm
      _ = a*(3*(m/3)) := congrArg (a * ·) e
      _ = _ := by grind only
  omega

def UnitThree (x : Rat) : Prop :=
  ∃ m n : Int, m % 3 ≠ 0 ∧ n % 3 ≠ 0 ∧ x * (n : Rat) = (m : Rat)

namespace UnitThree

theorem ne {x : Rat} (h : UnitThree x) : x ≠ 0 := by
  obtain ⟨m,n,hm,_,p⟩ := h
  have nm : (m:Rat) ≠ 0 := fun q => hm (by have := Rat.intCast_eq_zero_iff.mp q; omega)
  grind only

theorem one : UnitThree 1 :=
  ⟨1,1,by decide,by decide,by grind only⟩

theorem two : UnitThree 2 :=
  ⟨2,1,by decide,by decide,by grind only⟩

theorem neg {x : Rat} (h : UnitThree x) : UnitThree (-x) := by
  obtain ⟨m,n,hm,hn,p⟩ := h
  refine ⟨-m,n,by omega,hn,?_⟩
  rw [Rat.intCast_neg]
  grind only

theorem mul {x y : Rat} (hx : UnitThree x) (hy : UnitThree y) : UnitThree (x*y) := by
  obtain ⟨m,n,hm,hn,p⟩ := hx
  obtain ⟨u,v,hu,hv,q⟩ := hy
  refine ⟨m*u,n*v,mod_prod hm hu,mod_prod hn hv,?_⟩
  rw [Rat.intCast_mul, Rat.intCast_mul, ← p, ← q]
  grind only

theorem inv {x : Rat} (hx : UnitThree x) : UnitThree (x⁻¹) := by
  have e := Rat.inv_mul_cancel x hx.ne
  obtain ⟨m,n,hm,hn,p⟩ := hx
  refine ⟨n,m,hn,hm,?_⟩
  rw [← p, ← Rat.mul_assoc, e, Rat.one_mul]

theorem pow {x : Rat} (h : UnitThree x) (n : Int) : UnitThree (x ^ n) := by
  induction n using iterInt with
  | zero => rw [Rat.zpow_zero]; exact one
  | up k ih => rw [Rat.zpow_add_one h.ne]; exact ih.mul h
  | down k ih => rw [Rat.zpow_sub_one h.ne]; exact ih.mul h.inv

theorem notTriple {x y : Rat} (hx : UnitThree x) (hy : UnitThree y) :
    x ≠ 3*y := by
  obtain ⟨m,n,hm,hn,p⟩ := hx
  obtain ⟨u,v,hu,hv,q⟩ := hy
  intro h
  have eq : (↑(m*v) : Rat) = ↑(3*u*n) := by
    simp only [Rat.intCast_mul, Rat.intCast_ofNat]
    rw [← p, ← q, h]
    grind only
  have e := Rat.intCast_inj.mp eq
  have w := mod_prod hm hv
  rw [e, Int.mul_assoc] at w
  omega

end UnitThree

def SignedPower (x : Rat) : Prop := ∃ n : Int, x = 2^n ∨ x = -(2^n)

theorem SignedPower.unit {x : Rat} (h : SignedPower x) : UnitThree x := by
  obtain ⟨n,rfl|rfl⟩ := h
  · exact UnitThree.two.pow n
  · exact (UnitThree.two.pow n).neg

end RootThree
