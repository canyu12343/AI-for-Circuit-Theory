import ExBase

/-! Elementary dyadic arithmetic, including uniqueness on positive odd labels. -/

namespace Excess

variable {a b : Rat}

theorem power_pos (m : Nat) : (0 : Rat) < 2^m := by
  exact_mod_cast Nat.pow_pos (by decide : 0 < 2) (n := m)

theorem Dyadic.ne_zero (h : Dyadic a) : a ≠ 0 := by
  obtain ⟨i, j, hi⟩ := h
  have pos := power_pos i
  grind

theorem Dyadic.neg (h : Dyadic a) : Dyadic (-a) := by
  obtain ⟨i, j, hi⟩ := h
  exact ⟨i, j, by grind⟩

theorem Dyadic.mul (h : Dyadic a) (k : Dyadic b) : Dyadic (a * b) := by
  obtain ⟨i, j, hi⟩ := h
  obtain ⟨r, s, hr⟩ := k
  refine ⟨i + r, j + s, ?_⟩
  have eq : a * b * 2^(j+s) = (a * 2^j) * (b * 2^s) := by grind
  rw [eq]
  rcases hi with ha | ha <;> rcases hr with hb | hb <;> rw [ha, hb] <;> grind

theorem Dyadic.inv (h : Dyadic a) : Dyadic a⁻¹ := by
  have nz := Rat.inv_mul_cancel a h.ne_zero
  obtain ⟨i, j, hi⟩ := h
  refine ⟨j, i, ?_⟩
  have eq : a⁻¹ * (a * 2^j) = 2^j := by grind
  rcases hi with ha | ha <;> rw [ha] at eq <;> grind

private theorem odd_shift_le {x y i j : Nat} (hy : y % 2 = 1) (le : j ≤ i)
    (e : x * 2^i = y * 2^j) : x = y := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm j r, Nat.pow_add, ← Nat.mul_assoc] at e
  have a := Nat.mul_right_cancel (Nat.pow_pos (by decide : 0 < 2)) e
  cases r with
  | zero => simpa using a
  | succ r =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at a
    omega

/-- The only dyadic proportionality between two positive odd natural
    labels is equality. -/
theorem odd_ratio {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (ha : Dyadic a) (eq : (x : Rat) = a * y) : x = y := by
  obtain ⟨i, j, hi⟩ := ha
  have e : (x : Rat) * 2^j = (y : Rat) * (a * 2^j) := by rw [eq]; grind
  rcases hi with hi | hi
  · rw [hi] at e
    have e' : x * 2^j = y * 2^i := by exact_mod_cast e
    rcases Nat.le_total i j with h | h
    · exact odd_shift_le hy h e'
    · exact (odd_shift_le hx h e'.symm).symm
  · rw [hi] at e
    have px := Rat.mul_pos (Rat.natCast_pos.mpr (show 0 < x by omega)) (power_pos j)
    have py := Rat.mul_pos (Rat.natCast_pos.mpr (show 0 < y by omega)) (power_pos i)
    grind

theorem odd_scaled {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (ha : Dyadic a) (hb : Dyadic b) (e : a * x = b * y) : x = y := by
  apply odd_ratio hx hy (ha.inv.mul hb)
  have k := Rat.inv_mul_cancel a ha.ne_zero
  calc
    (x : Rat) = a⁻¹ * (a * x) := by grind
    _ = (a⁻¹ * b) * y := by rw [e]; grind

end Excess
