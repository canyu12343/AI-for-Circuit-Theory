import Std

/-!
# A03 Exact Right-Shift Witness Families (Pure `Std`)

Formalizes the exact algebraic identities, range bounds (`1 < t < 2^w`),
and exact right-shift exponents for both sign channels (`η = ±1`) of:
1. Odd-width family (`proof.md` §2 & §6): `w = 2*r + 5`, `r ≥ 10`, exact right shift `5*r + 1`.
2. Even-width family (`even_lower.md` §2): `w = 2*r + 4`, `r ≥ 10`, exact right shift `5*r - 1`.

These prove that the witnessed 33-gate (odd) and 31-gate (even) constructions
satisfy all range bounds and hit exact right-shift exponent `⌊5w/2⌋ - 11`.
They do NOT by themselves prove that every shortest graph is forced (the
3-block closure, CRT orbit certificate, and dual-reference transfer remain
separate items in A03).

No `Mathlib` import is used. Everything runs on Lean 4.36.0 `Std` only.
-/
namespace Safe.Exp

private theorem two_pow_ge_1024 {r : Nat} (hr : 10 ≤ r) : (1024 : Int) ≤ (2 : Int) ^ r := by
  have h : 1024 ≤ 2 ^ r := by
    calc 1024 = 2 ^ 10 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  exact Int.ofNat_le.mpr h

private theorem odd_alg_pos (D : Int) (hD : 1024 ≤ D) :
    let P := D * D
    let a := 13 * (P - D + 1)
    let B := 26 * P - 2 * D + 3
    let C := 24 * P + D + 3
    let x := 26 * P - 26 * D - 3
    let y := 29 * P - 2 * D + 3
    let J := P * x + y
    let H := D * J - C
    J = 2 * P * a - 2 * D + 3 ∧
    H = 2 * D * P * a - B ∧
    H + J = 2 * (D * P * P) * 13 ∧
    H + B = 2 * D * P * a ∧
    1 < (13 : Int) ∧ (13 : Int) < 32 * P ∧
    0 < x ∧ x < 32 * P ∧
    0 < y ∧ y < 32 * P ∧
    0 < B ∧ B < 32 * P ∧
    0 < C ∧ C < 32 * P ∧
    0 < a ∧ a < 32 * P := by
  dsimp only
  have hP_ge : 1024 * D ≤ D * D := Int.mul_le_mul_of_nonneg_right hD (by omega)
  have h26 : (2 : Int) * 13 = 26 := rfl
  have hJ : D * D * (26 * (D * D) - 26 * D - 3) + (29 * (D * D) - 2 * D + 3) =
      2 * (D * D) * (13 * (D * D - D + 1)) - 2 * D + 3 := by
    have hL : D * D * (26 * (D * D) - 26 * D - 3) =
        26 * (D * D * (D * D)) - 26 * (D * D * D) - 3 * (D * D) := by
      rw [Int.mul_sub, Int.mul_sub]
      congr 1; congr 1
      · ac_rfl
      · ac_rfl
      · ac_rfl
    have hR : 2 * (D * D) * (13 * (D * D - D + 1)) =
        26 * (D * D * (D * D)) - 26 * (D * D * D) + 26 * (D * D) := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_sub]
      congr 1; congr 1
      · calc 2 * (D * D) * (13 * (D * D)) = (2 * 13) * (D * D * (D * D)) := by ac_rfl
          _ = 26 * (D * D * (D * D)) := by rw [h26]
      · calc 2 * (D * D) * (13 * D) = (2 * 13) * (D * D * D) := by ac_rfl
          _ = 26 * (D * D * D) := by rw [h26]
      · calc 2 * (D * D) * 13 = (2 * 13) * (D * D) := by ac_rfl
          _ = 26 * (D * D) := by rw [h26]
    rw [hL, hR]; omega
  have hDJ : D * (2 * (D * D) * (13 * (D * D - D + 1)) - 2 * D + 3) =
      2 * D * (D * D) * (13 * (D * D - D + 1)) - 2 * (D * D) + 3 * D := by
    rw [Int.mul_add, Int.mul_sub]
    congr 1; congr 1
    · ac_rfl
    · ac_rfl
    · ac_rfl
  have hH : D * (D * D * (26 * (D * D) - 26 * D - 3) + (29 * (D * D) - 2 * D + 3)) -
        (24 * (D * D) + D + 3) =
      2 * D * (D * D) * (13 * (D * D - D + 1)) - (26 * (D * D) - 2 * D + 3) := by
    rw [hJ, hDJ]; omega
  have hsum : (2 * D * (D * D) * (13 * (D * D - D + 1)) - (26 * (D * D) - 2 * D + 3)) +
        (2 * (D * D) * (13 * (D * D - D + 1)) - 2 * D + 3) =
      2 * (D * (D * D) * (D * D)) * 13 := by
    have h1 : 2 * D * (D * D) * (13 * (D * D - D + 1)) =
        26 * (D * (D * D) * (D * D)) - 26 * (D * D * (D * D)) + 26 * (D * D * D) := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_sub]
      congr 1; congr 1
      · calc 2 * D * (D * D) * (13 * (D * D)) = (2 * 13) * (D * (D * D) * (D * D)) := by ac_rfl
          _ = 26 * (D * (D * D) * (D * D)) := by rw [h26]
      · calc 2 * D * (D * D) * (13 * D) = (2 * 13) * (D * D * (D * D)) := by ac_rfl
          _ = 26 * (D * D * (D * D)) := by rw [h26]
      · calc 2 * D * (D * D) * 13 = (2 * 13) * (D * D * D) := by ac_rfl
          _ = 26 * (D * D * D) := by rw [h26]
    have h2 : 2 * (D * D) * (13 * (D * D - D + 1)) =
        26 * (D * D * (D * D)) - 26 * (D * D * D) + 26 * (D * D) := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_sub]
      congr 1; congr 1
      · calc 2 * (D * D) * (13 * (D * D)) = (2 * 13) * (D * D * (D * D)) := by ac_rfl
          _ = 26 * (D * D * (D * D)) := by rw [h26]
      · calc 2 * (D * D) * (13 * D) = (2 * 13) * (D * D * D) := by ac_rfl
          _ = 26 * (D * D * D) := by rw [h26]
      · calc 2 * (D * D) * 13 = (2 * 13) * (D * D) := by ac_rfl
          _ = 26 * (D * D) := by rw [h26]
    have h3 : 2 * (D * (D * D) * (D * D)) * 13 = 26 * (D * (D * D) * (D * D)) := by
      calc 2 * (D * (D * D) * (D * D)) * 13 = (2 * 13) * (D * (D * D) * (D * D)) := by ac_rfl
        _ = 26 * (D * (D * D) * (D * D)) := by rw [h26]
    rw [h1, h2, h3]; omega
  refine ⟨hJ, hH, by rw [hH, hJ]; exact hsum, by rw [hH]; omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem odd_alg_neg (D : Int) (hD : 1024 ≤ D) :
    let P := D * D
    let a := 13 * (P + D + 1)
    let B := 26 * P + 2 * D + 3
    let C := 24 * P - D + 3
    let x := 26 * P + 26 * D - 3
    let y := 29 * P + 2 * D + 3
    let J := P * x + y
    let H := D * J + C
    J = 2 * P * a + 2 * D + 3 ∧
    H = 2 * D * P * a + B ∧
    H - J = 2 * (D * P * P) * 13 ∧
    H - B = 2 * D * P * a ∧
    1 < (13 : Int) ∧ (13 : Int) < 32 * P ∧
    0 < x ∧ x < 32 * P ∧
    0 < y ∧ y < 32 * P ∧
    0 < B ∧ B < 32 * P ∧
    0 < C ∧ C < 32 * P ∧
    0 < a ∧ a < 32 * P := by
  dsimp only
  have hP_ge : 1024 * D ≤ D * D := Int.mul_le_mul_of_nonneg_right hD (by omega)
  have h26 : (2 : Int) * 13 = 26 := rfl
  have hJ : D * D * (26 * (D * D) + 26 * D - 3) + (29 * (D * D) + 2 * D + 3) =
      2 * (D * D) * (13 * (D * D + D + 1)) + 2 * D + 3 := by
    have hL : D * D * (26 * (D * D) + 26 * D - 3) =
        26 * (D * D * (D * D)) + 26 * (D * D * D) - 3 * (D * D) := by
      rw [Int.mul_sub, Int.mul_add]
      congr 1; congr 1
      · ac_rfl
      · ac_rfl
      · ac_rfl
    have hR : 2 * (D * D) * (13 * (D * D + D + 1)) =
        26 * (D * D * (D * D)) + 26 * (D * D * D) + 26 * (D * D) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_add]
      congr 1; congr 1
      · calc 2 * (D * D) * (13 * (D * D)) = (2 * 13) * (D * D * (D * D)) := by ac_rfl
          _ = 26 * (D * D * (D * D)) := by rw [h26]
      · calc 2 * (D * D) * (13 * D) = (2 * 13) * (D * D * D) := by ac_rfl
          _ = 26 * (D * D * D) := by rw [h26]
      · calc 2 * (D * D) * 13 = (2 * 13) * (D * D) := by ac_rfl
          _ = 26 * (D * D) := by rw [h26]
    rw [hL, hR]; omega
  have hDJ : D * (2 * (D * D) * (13 * (D * D + D + 1)) + 2 * D + 3) =
      2 * D * (D * D) * (13 * (D * D + D + 1)) + 2 * (D * D) + 3 * D := by
    rw [Int.mul_add, Int.mul_add]
    congr 1; congr 1
    · ac_rfl
    · ac_rfl
    · ac_rfl
  have hH : D * (D * D * (26 * (D * D) + 26 * D - 3) + (29 * (D * D) + 2 * D + 3)) +
        (24 * (D * D) - D + 3) =
      2 * D * (D * D) * (13 * (D * D + D + 1)) + (26 * (D * D) + 2 * D + 3) := by
    rw [hJ, hDJ]; omega
  have hdiff : (2 * D * (D * D) * (13 * (D * D + D + 1)) + (26 * (D * D) + 2 * D + 3)) -
        (2 * (D * D) * (13 * (D * D + D + 1)) + 2 * D + 3) =
      2 * (D * (D * D) * (D * D)) * 13 := by
    have h1 : 2 * D * (D * D) * (13 * (D * D + D + 1)) =
        26 * (D * (D * D) * (D * D)) + 26 * (D * D * (D * D)) + 26 * (D * D * D) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_add]
      congr 1; congr 1
      · calc 2 * D * (D * D) * (13 * (D * D)) = (2 * 13) * (D * (D * D) * (D * D)) := by ac_rfl
          _ = 26 * (D * (D * D) * (D * D)) := by rw [h26]
      · calc 2 * D * (D * D) * (13 * D) = (2 * 13) * (D * D * (D * D)) := by ac_rfl
          _ = 26 * (D * D * (D * D)) := by rw [h26]
      · calc 2 * D * (D * D) * 13 = (2 * 13) * (D * D * D) := by ac_rfl
          _ = 26 * (D * D * D) := by rw [h26]
    have h2 : 2 * (D * D) * (13 * (D * D + D + 1)) =
        26 * (D * D * (D * D)) + 26 * (D * D * D) + 26 * (D * D) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_add]
      congr 1; congr 1
      · calc 2 * (D * D) * (13 * (D * D)) = (2 * 13) * (D * D * (D * D)) := by ac_rfl
          _ = 26 * (D * D * (D * D)) := by rw [h26]
      · calc 2 * (D * D) * (13 * D) = (2 * 13) * (D * D * D) := by ac_rfl
          _ = 26 * (D * D * D) := by rw [h26]
      · calc 2 * (D * D) * 13 = (2 * 13) * (D * D) := by ac_rfl
          _ = 26 * (D * D) := by rw [h26]
    have h3 : 2 * (D * (D * D) * (D * D)) * 13 = 26 * (D * (D * D) * (D * D)) := by
      calc 2 * (D * (D * D) * (D * D)) * 13 = (2 * 13) * (D * (D * D) * (D * D)) := by ac_rfl
        _ = 26 * (D * (D * D) * (D * D)) := by rw [h26]
    rw [h1, h2, h3]; omega
  refine ⟨hJ, hH, by rw [hH, hJ]; exact hdiff, by rw [hH]; omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem even_alg_pos (D Q : Int) (hD : 1024 ≤ D) (h2Q : 2 * Q = D * D) :
    let P := D * D
    let a := 13 * (P - D + 1)
    let B := 13 * Q - D + 3
    let C := 11 * Q + 2 * D + 3
    let J := Q * a - D + 3
    let H := D * J - C
    H = D * Q * a - B ∧
    H + J = D * Q * P * 13 ∧
    H + B = D * Q * a ∧
    1 < (13 : Int) ∧ (13 : Int) < 16 * P ∧
    0 < B ∧ B < 16 * P ∧
    0 < C ∧ C < 16 * P ∧
    0 < a ∧ a < 16 * P := by
  dsimp only
  have hP_ge : 1024 * D ≤ D * D := Int.mul_le_mul_of_nonneg_right hD (by omega)
  have hDJ : D * (Q * (13 * (D * D - D + 1)) - D + 3) =
      D * Q * (13 * (D * D - D + 1)) - D * D + 3 * D := by
    rw [Int.mul_add, Int.mul_sub]
    congr 1; congr 1
    · ac_rfl
    · ac_rfl
  have hH : D * (Q * (13 * (D * D - D + 1)) - D + 3) - (11 * Q + 2 * D + 3) =
      D * Q * (13 * (D * D - D + 1)) - (13 * Q - D + 3) := by
    rw [hDJ]; omega
  have hsum : (D * Q * (13 * (D * D - D + 1)) - (13 * Q - D + 3)) +
        (Q * (13 * (D * D - D + 1)) - D + 3) =
      D * Q * (D * D) * 13 := by
    have h1 : D * Q * (13 * (D * D - D + 1)) =
        13 * (D * Q * (D * D)) - 13 * (D * Q * D) + 13 * (D * Q) := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_sub]
      congr 1; congr 1 <;> ac_rfl
      · ac_rfl
    have h2 : Q * (13 * (D * D - D + 1)) =
        13 * (D * Q * D) - 13 * (D * Q) + 13 * Q := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_sub]
      congr 1; congr 1 <;> ac_rfl
      · ac_rfl
    have h3 : D * Q * (D * D) * 13 = 13 * (D * Q * (D * D)) := by ac_rfl
    rw [h1, h2, h3]; omega
  refine ⟨hH, by rw [hH]; exact hsum, by rw [hH]; omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem even_alg_neg (D Q : Int) (hD : 1024 ≤ D) (h2Q : 2 * Q = D * D) :
    let P := D * D
    let a := 13 * (P + D + 1)
    let B := 13 * Q + D + 3
    let C := 11 * Q - 2 * D + 3
    let J := Q * a + D + 3
    let H := D * J + C
    H = D * Q * a + B ∧
    H - J = D * Q * P * 13 ∧
    H - B = D * Q * a ∧
    1 < (13 : Int) ∧ (13 : Int) < 16 * P ∧
    0 < B ∧ B < 16 * P ∧
    0 < C ∧ C < 16 * P ∧
    0 < a ∧ a < 16 * P := by
  dsimp only
  have hP_ge : 1024 * D ≤ D * D := Int.mul_le_mul_of_nonneg_right hD (by omega)
  have hDJ : D * (Q * (13 * (D * D + D + 1)) + D + 3) =
      D * Q * (13 * (D * D + D + 1)) + D * D + 3 * D := by
    rw [Int.mul_add, Int.mul_add]
    congr 1; congr 1
    · ac_rfl
    · ac_rfl
  have hH : D * (Q * (13 * (D * D + D + 1)) + D + 3) + (11 * Q - 2 * D + 3) =
      D * Q * (13 * (D * D + D + 1)) + (13 * Q + D + 3) := by
    rw [hDJ]; omega
  have hdiff : (D * Q * (13 * (D * D + D + 1)) + (13 * Q + D + 3)) -
        (Q * (13 * (D * D + D + 1)) + D + 3) =
      D * Q * (D * D) * 13 := by
    have h1 : D * Q * (13 * (D * D + D + 1)) =
        13 * (D * Q * (D * D)) + 13 * (D * Q * D) + 13 * (D * Q) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_add]
      congr 1; congr 1 <;> ac_rfl
      · ac_rfl
    have h2 : Q * (13 * (D * D + D + 1)) =
        13 * (D * Q * D) + 13 * (D * Q) + 13 * Q := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_add]
      congr 1; congr 1 <;> ac_rfl
      · ac_rfl
    have h3 : D * Q * (D * D) * 13 = 13 * (D * Q * (D * D)) := by ac_rfl
    rw [h1, h2, h3]; omega
  refine ⟨hH, by rw [hH]; exact hdiff, by rw [hH]; omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem pow5_odd (r : Nat) :
    (2 : Int) ^ (5 * r + 1) =
    2 * ((2 : Int) ^ r * ((2 : Int) ^ r * (2 : Int) ^ r) * ((2 : Int) ^ r * (2 : Int) ^ r)) := by
  have h1 : (2 : Int) ^ (5 * r + 1) = 2 * (2 : Int) ^ (5 * r) := by
    rw [Int.pow_succ]; omega
  have h2 : (2 : Int) ^ (5 * r) =
      (2 : Int) ^ r * ((2 : Int) ^ r * (2 : Int) ^ r) * ((2 : Int) ^ r * (2 : Int) ^ r) := by
    have e : r + (r + r) + (r + r) = 5 * r := by omega
    rw [← e, Int.pow_add, Int.pow_add, Int.pow_add]
  rw [h1, h2]

private theorem pow5_even {r : Nat} (hr : 1 ≤ r) :
    (2 : Int) ^ (5 * r - 1) =
    (2 : Int) ^ r * ((2 : Int) ^ r * (2 : Int) ^ r / 2) * ((2 : Int) ^ r * (2 : Int) ^ r) ∧
    2 * ((2 : Int) ^ r * (2 : Int) ^ r / 2) = (2 : Int) ^ r * (2 : Int) ^ r := by
  have h2Q : 2 * ((2 : Int) ^ r * (2 : Int) ^ r / 2) = (2 : Int) ^ r * (2 : Int) ^ r := by
    have h1 : (2 : Int) ^ r * (2 : Int) ^ r = 2 * (2 : Int) ^ (2 * r - 1) := by
      have e : (2 * r - 1) + 1 = r + r := by omega
      rw [← Int.pow_add, ← e, Int.pow_succ]; omega
    rw [h1]; omega
  refine ⟨?_, h2Q⟩
  have h5 : 2 * (2 : Int) ^ (5 * r - 1) =
      (2 : Int) ^ r * ((2 : Int) ^ r * (2 : Int) ^ r) * ((2 : Int) ^ r * (2 : Int) ^ r) := by
    have e1 : (5 * r - 1) + 1 = 5 * r := by omega
    have e2 : r + (r + r) + (r + r) = 5 * r := by omega
    calc 2 * (2 : Int) ^ (5 * r - 1)
        = (2 : Int) ^ ((5 * r - 1) + 1) := by rw [Int.pow_succ]; omega
      _ = (2 : Int) ^ (r + (r + r) + (r + r)) := by rw [e1, e2]
      _ = (2 : Int) ^ r * ((2 : Int) ^ r * (2 : Int) ^ r) * ((2 : Int) ^ r * (2 : Int) ^ r) := by
          rw [Int.pow_add, Int.pow_add, Int.pow_add]
  have hR : 2 * ((2 : Int) ^ r * ((2 : Int) ^ r * (2 : Int) ^ r / 2) * ((2 : Int) ^ r * (2 : Int) ^ r)) =
      (2 : Int) ^ r * ((2 : Int) ^ r * (2 : Int) ^ r) * ((2 : Int) ^ r * (2 : Int) ^ r) := by
    calc 2 * ((2 : Int) ^ r * ((2 : Int) ^ r * (2 : Int) ^ r / 2) * ((2 : Int) ^ r * (2 : Int) ^ r))
        = (2 : Int) ^ r * (2 * ((2 : Int) ^ r * (2 : Int) ^ r / 2)) * ((2 : Int) ^ r * (2 : Int) ^ r) := by ac_rfl
      _ = _ := by rw [h2Q]
  omega

/-- Public odd-width family theorem (`w = 2*r + 5`, `r ≥ 10`), same-sign (`proof.md` §2). -/
theorem odd_pos_family {r : Nat} (hr : 10 ≤ r) :
    let D : Int := (2 : Int) ^ r
    let P := D * D
    let a := 13 * (P - D + 1)
    let B := 26 * P - 2 * D + 3
    let C := 24 * P + D + 3
    let x := 26 * P - 26 * D - 3
    let y := 29 * P - 2 * D + 3
    let J := P * x + y
    let H := D * J - C
    J = 2 * P * a - 2 * D + 3 ∧
    H = 2 * D * P * a - B ∧
    H + J = (2 : Int) ^ (5 * r + 1) * 13 ∧
    H + B = 2 * D * P * a ∧
    1 < (13 : Int) ∧ (13 : Int) < 32 * P ∧
    0 < x ∧ x < 32 * P ∧
    0 < y ∧ y < 32 * P ∧
    0 < B ∧ B < 32 * P ∧
    0 < C ∧ C < 32 * P ∧
    0 < a ∧ a < 32 * P := by
  have h := odd_alg_pos ((2 : Int) ^ r) (two_pow_ge_1024 hr)
  dsimp only at h ⊢
  rw [← pow5_odd r] at h
  exact h

/-- Public odd-width family theorem (`w = 2*r + 5`, `r ≥ 10`), opposite-sign (`proof.md` §6). -/
theorem odd_neg_family {r : Nat} (hr : 10 ≤ r) :
    let D : Int := (2 : Int) ^ r
    let P := D * D
    let a := 13 * (P + D + 1)
    let B := 26 * P + 2 * D + 3
    let C := 24 * P - D + 3
    let x := 26 * P + 26 * D - 3
    let y := 29 * P + 2 * D + 3
    let J := P * x + y
    let H := D * J + C
    J = 2 * P * a + 2 * D + 3 ∧
    H = 2 * D * P * a + B ∧
    H - J = (2 : Int) ^ (5 * r + 1) * 13 ∧
    H - B = 2 * D * P * a ∧
    1 < (13 : Int) ∧ (13 : Int) < 32 * P ∧
    0 < x ∧ x < 32 * P ∧
    0 < y ∧ y < 32 * P ∧
    0 < B ∧ B < 32 * P ∧
    0 < C ∧ C < 32 * P ∧
    0 < a ∧ a < 32 * P := by
  have h := odd_alg_neg ((2 : Int) ^ r) (two_pow_ge_1024 hr)
  dsimp only at h ⊢
  rw [← pow5_odd r] at h
  exact h

/-- Public even-width family theorem (`w = 2*r + 4`, `r ≥ 10`), same-sign (`even_lower.md` §2). -/
theorem even_pos_family {r : Nat} (hr : 10 ≤ r) :
    let D : Int := (2 : Int) ^ r
    let P := D * D
    let Q := P / 2
    let a := 13 * (P - D + 1)
    let B := 13 * Q - D + 3
    let C := 11 * Q + 2 * D + 3
    let J := Q * a - D + 3
    let H := D * J - C
    H = D * Q * a - B ∧
    H + J = (2 : Int) ^ (5 * r - 1) * 13 ∧
    H + B = D * Q * a ∧
    1 < (13 : Int) ∧ (13 : Int) < 16 * P ∧
    0 < B ∧ B < 16 * P ∧
    0 < C ∧ C < 16 * P ∧
    0 < a ∧ a < 16 * P := by
  obtain ⟨hp, h2Q⟩ := pow5_even (by omega : 1 ≤ r)
  have h := even_alg_pos ((2 : Int) ^ r) ((2 : Int) ^ r * (2 : Int) ^ r / 2) (two_pow_ge_1024 hr) h2Q
  dsimp only at h ⊢
  rw [← hp] at h
  exact h

/-- Public even-width family theorem (`w = 2*r + 4`, `r ≥ 10`), opposite-sign (`even_lower.md` §2). -/
theorem even_neg_family {r : Nat} (hr : 10 ≤ r) :
    let D : Int := (2 : Int) ^ r
    let P := D * D
    let Q := P / 2
    let a := 13 * (P + D + 1)
    let B := 13 * Q + D + 3
    let C := 11 * Q - 2 * D + 3
    let J := Q * a + D + 3
    let H := D * J + C
    H = D * Q * a + B ∧
    H - J = (2 : Int) ^ (5 * r - 1) * 13 ∧
    H - B = D * Q * a ∧
    1 < (13 : Int) ∧ (13 : Int) < 16 * P ∧
    0 < B ∧ B < 16 * P ∧
    0 < C ∧ C < 16 * P ∧
    0 < a ∧ a < 16 * P := by
  obtain ⟨hp, h2Q⟩ := pow5_even (by omega : 1 ≤ r)
  have h := even_alg_neg ((2 : Int) ^ r) ((2 : Int) ^ r * (2 : Int) ^ r / 2) (two_pow_ge_1024 hr) h2Q
  dsimp only at h ⊢
  rw [← hp] at h
  exact h

#print axioms odd_pos_family
#print axioms odd_neg_family
#print axioms even_pos_family
#print axioms even_neg_family

end Safe.Exp
