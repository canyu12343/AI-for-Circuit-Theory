import Std

/-!
A divisibility bound for a family of integer coefficients.  The extra
fixed exponent 2g allows a proof by first-order expansions over Nat,
without a primality assumption on the radix or any factorization.
-/
namespace FanIn.Separation

variable {g A v : Nat}

theorem linear_power {x d t : Nat} (h : x = 1 + d*t) (n : Nat) :
    ∃ u, x^n = 1 + d*t*(n+d*u) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u+t*(n+d*u), ?_⟩
    rw [Nat.pow_succ, hu, h]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    ac_rfl

private theorem stride {x : Nat} (h : x = 1+v) (div : g*g ∣ v) :
    ∃ u, x^g = 1 + v*g*(1 + g*u) := by
  obtain ⟨t, ht⟩ := div
  obtain ⟨u, hu⟩ := linear_power (d := g*g) (t := t) (show x = 1 + g*g*t by rw [← ht, h]) g
  rw [← ht] at hu
  exact ⟨u, by rw [hu, Nat.mul_assoc v g, Nat.mul_add g 1, Nat.mul_one,
    ← Nat.mul_assoc g g]⟩

theorem stepped (h : A = 1+v) (div : g*g ∣ v) (k : Nat) :
    ∃ u, A^(g^k) = 1+g^k*(v*(1+g*u)) := by
  induction k with
  | zero => exact ⟨0, by simp [h]⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    have dv := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd div (1+g*u)) (g^k)
    obtain ⟨w, hw⟩ := stride hu dv
    refine ⟨u+w+g*u*w, ?_⟩
    rw [Nat.pow_succ, Nat.pow_mul, hw]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    ac_rfl

private theorem lifted {t n d : Nat} (low : A^d = 1 + n*t) (b : Nat) :
    ∃ u, A^(d*n*b) = 1+n*n*u := by
  obtain ⟨u, hu⟩ := linear_power low n
  have p : A^(d*n) = 1+n*n*(t*(1+u)) := by
    rw [Nat.pow_mul, hu]
    simp only [Nat.mul_add, Nat.mul_one]
    ac_rfl
  obtain ⟨w, hw⟩ := linear_power p b
  exact ⟨t*(1+u)*(b+n*n*w), by rw [Nat.pow_mul, hw, Nat.mul_assoc (n*n)]⟩

private theorem undo {d n u : Nat} (hn : 0 < n)
    (a : ∃ t, A^n = 1+n*(v*(1+g*t)))
    (b : (A^n)^d = 1+n*n*u)
    (cop : ∀ t, n.Coprime (1+g*t)) : n ∣ v*d := by
  obtain ⟨t, ht⟩ := a
  obtain ⟨w, hw⟩ := linear_power ht d
  rw [hw] at b
  have eq := Nat.add_left_cancel b
  rw [Nat.mul_assoc n, Nat.mul_assoc n n] at eq
  have step := Nat.eq_of_mul_eq_mul_left hn eq
  have dv : n ∣ (1+g*t)*(v*d)+(n*(v*(1+g*t)*w)) := by
    refine ⟨u, ?_⟩
    rw [← step, Nat.mul_add (v*(1+g*t))]
    ac_rfl
  apply (cop t).dvd_of_dvd_mul_left
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr dv

/-- If A^b = 1+v and g² divides v, equality of A^d and 1 modulo
g^k forces the same modulus to divide the ordinary product v*d. -/
theorem gap_product {b d k : Nat} (hg : 0 < g) (hb : A^b = 1+v)
    (div : g*g ∣ v) (low : ∃ t, A^d = 1+g^k*t) : g^k ∣ v*d := by
  obtain ⟨t, ht⟩ := low
  obtain ⟨u, hu⟩ := lifted ht b
  have eq : ((A^b)^(g^k))^d = 1 + g^k * g^k * u := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← hu]
    congr 1
    ac_rfl
  refine undo (Nat.pow_pos hg) (stepped hb div k) eq ?_
  intro z
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_iff_gcd_eq_one, Nat.add_comm, Nat.gcd_mul_left_add_right, Nat.gcd_one_right]

end FanIn.Separation
