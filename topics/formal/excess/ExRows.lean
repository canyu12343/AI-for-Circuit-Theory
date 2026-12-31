import ExDyadic

/-!
An ordinary three-term gate and a four-term identity obtained by
substitution. A pair of helper labels is eliminated with three two-by-two
minors. No assumption that helper values are linearly independent is used.
-/

namespace Excess

theorem dyadic_pow (i : Nat) : Dyadic (2^i) := ⟨i, 0, Or.inl (by simp)⟩
theorem dyadic_one : Dyadic 1 := by simpa using dyadic_pow 0

private theorem shifted_mix {z a b r : Nat} {p q : Rat} (hp : Dyadic p) (hq : Dyadic q)
    (e : (z : Rat) * 2^r = p * a + q * b) : Mix z a b := by
  have h := (dyadic_pow r).inv
  have k := Rat.inv_mul_cancel (2^r) (dyadic_pow r).ne_zero
  refine ⟨(2^r)⁻¹ * p, (2^r)⁻¹ * q, h.mul hp, h.mul hq, ?_⟩
  calc
    (z : Rat) = (2^r)⁻¹ * (z * 2^r) := by grind
    _ = _ := by rw [e]; grind

/-- All three usual normalized gate orientations map into Mix. Reversing
    the order of the parents is handled by Mix.flip. -/
theorem normalized_mix {z a b p r : Nat}
    (e : z * 2^r = 2^p * a + b ∨ z * 2^r + b = 2^p * a ∨
        z * 2^r + 2^p * a = b) : Mix z a b := by
  rcases e with e | e | e
  · apply shifted_mix (r := r) (dyadic_pow p) dyadic_one
    rw [Rat.one_mul]
    exact_mod_cast e
  · apply shifted_mix (r := r) (dyadic_pow p) dyadic_one.neg
    have k : (z : Rat) * 2^r + b = 2^p * a := by exact_mod_cast e
    grind
  · apply shifted_mix (r := r) (dyadic_pow p).neg dyadic_one
    have k : (z : Rat) * 2^r + 2^p * a = b := by exact_mod_cast e
    grind

def Four (z t a f : Nat) : Prop :=
  ∃ p q r : Rat, Dyadic p ∧ Dyadic q ∧ Dyadic r ∧
    (z : Rat) = p * t + q * a + r * f

theorem reference_identity {z h f t a : Nat} (x : Mix z h f) (y : Mix t h a) :
    Four z t a f := by
  obtain ⟨p, q, hp, hq, ez⟩ := x
  obtain ⟨u, v, hu, hv, et⟩ := y
  have d := hp.mul hu.inv
  refine ⟨p * u⁻¹, -(p * u⁻¹ * v), q, d, (d.mul hv).neg, hq, ?_⟩
  have hi := Rat.inv_mul_cancel u hu.ne_zero
  rw [ez, et]
  grind

/-- An expanded six-occurrence identity. Each coefficient, before
    regrouping, is a signed power of two. -/
def Six (x y z : Nat) : Prop :=
  ∃ p q r s t u : Rat, Dyadic p ∧ Dyadic q ∧ Dyadic r ∧
    Dyadic s ∧ Dyadic t ∧ Dyadic u ∧ p ≠ q ∧ r ≠ s ∧ t ≠ u ∧
    (p - q) * x + (r - s) * y + (t - u) * z = 0

private theorem minor_nonzero {h j x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (ne : x ≠ y) {p q r s : Rat} (hp : Dyadic p) (hr : Dyadic r)
    (e : (x : Rat) = p * h + q * j) (f : (y : Rat) = r * h + s * j) :
    p * s ≠ q * r := by
  intro bad
  apply ne
  apply odd_scaled hx hy hr hp
  rw [e, f]
  grind

theorem pair_identity {h j x y z : Nat} (hx : x % 2 = 1)
    (hy : y % 2 = 1) (hz : z % 2 = 1) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : Mix x h j) (b : Mix y h j) (c : Mix z h j) : Six x y z := by
  obtain ⟨p, q, hp, hq, ex⟩ := a
  obtain ⟨r, s, hr, hs, ey⟩ := b
  obtain ⟨t, u, ht, hu, ez⟩ := c
  refine ⟨r * u, s * t, t * q, u * p, p * s, q * r,
    hr.mul hu, hs.mul ht, ht.mul hq, hu.mul hp, hp.mul hs, hq.mul hr,
    minor_nonzero hy hz yz hr ht ey ez,
    minor_nonzero hz hx (Ne.symm xz) ht hp ez ex,
    minor_nonzero hx hy xy hp hr ex ey, ?_⟩
  rw [ex, ey, ez]
  grind

end Excess
