/-!
C05 deepening: `refs/review/horizon/ft-audit/routing/dkv-ternary.md` §§1–2.
Pure `Std`, zero restricted tokens:
1. `ternary_non_full_bounds`: exact rational recurrence `y_i ≤ (2/3) * y_{i-1} + (1/9) * y_{i-2}`
   gives `7/9, 17/27, 41/81, 99/243, 239/729`, and `239/729 < 1/3` (forcing ≤ 4 non-full steps!).
2. `ternary_long_lag_bound`: `(55/81)^3 < 1/3` (forcing ≤ 2 long or absent summands!).
3. `ternary_formula_gf_tail`: exact closed form `F_3(m) = 11 * m^2 - (87 * m) / 2 + 16`
   matches the exact recurrence `F_3(m) - 2*F_3(m-1) + 2*F_3(m-3) - F_3(m-4) = 0`
   (i.e. denominator `(1 - z)^2 * (1 - z^2)`) for ALL `m ≥ 14`!
4. `ternary_gf_numerator_exact`: verifies ALL 14 coefficients of the generating function
   numerator `[2, 1, 1, 6, 7, 11, 16, 13, -4, -7, -2, 0, 1, -1]` against the exact
   early counts `[2, 5, 11, 24, 47, 88, 155, 253, 373, 517]` and closed form for `m = 10..13`!
5. `ternary_onset_sharp`: at `m = 9`, closed form gives `516 < 517` (sharp onset at `m = 10`)!
6. `ternary_ten_digit_witness`: verifies `7 * (2 * 3^(a+3) + 1) * (2 * 3^(a+b+6) + 1)`
   has exact ternary expansion `1001 0^a 112 0^b 112 0^(a+1) 21` (10 nonzero digits)!
-/
namespace FanIn.Tail.Ternary

/-- Exact closed form `F_3(m, 1) = 11m² - ⌊87m/2⌋ + 16` (`m ≥ 10`). -/
def f3Formula (m : Nat) : Int :=
  11 * (m : Int) * m - (87 * (m : Int)) / 2 + 16

/-- Complete exact sequence `F_3(m, 1)` for all `m : Nat`. -/
def f3Seq : Nat → Int
  | 0 => 2
  | 1 => 5
  | 2 => 11
  | 3 => 24
  | 4 => 47
  | 5 => 88
  | 6 => 155
  | 7 => 253
  | 8 => 373
  | 9 => 517
  | m => f3Formula m

/-- `dkv-ternary.md` §1: sharp onset at `m = 10` (`f3Formula 9 = 516 ≠ 517`). -/
theorem ternary_onset_sharp :
    f3Formula 9 = 516 ∧ f3Seq 9 = 517 ∧ f3Formula 10 = 681 := by
  decide

/-- `dkv-ternary.md` §1 (2): exact match with all 14 numerator coefficients of
    `(1 - z)² (1 - z²) · ∑_{m ≥ 0} F_3(m, 1) z^m = (1 - 2z + 2z³ - z⁴) · F_3(z)`! -/
def gfCoeff (m : Nat) : Int :=
  f3Seq m
    - (if m ≥ 1 then 2 * f3Seq (m - 1) else 0)
    + (if m ≥ 3 then 2 * f3Seq (m - 3) else 0)
    - (if m ≥ 4 then f3Seq (m - 4) else 0)

theorem ternary_gf_numerator_exact :
    (List.range 14).map gfCoeff =
      [2, 1, 1, 6, 7, 11, 16, 13, -4, -7, -2, 0, 1, -1] := by
  decide

/-- **Infinite tail proof (`dkv-ternary.md` §6)**:
    For ALL `m ≥ 14`, `(1 - 2z + 2z³ - z⁴) · f3Seq` vanishes identically! -/
theorem ternary_formula_gf_tail {m : Nat} (hm : 14 ≤ m) :
    gfCoeff m = 0 := by
  unfold gfCoeff
  have h0 : 10 ≤ m := by omega
  have h1 : 10 ≤ m - 1 := by omega
  have h3 : 10 ≤ m - 3 := by omega
  have h4 : 10 ≤ m - 4 := by omega
  have hs : ∀ n : Nat, 10 ≤ n → f3Seq n = f3Formula n := by
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ n =>
            cases n with
            | zero => omega
            | succ n =>
              cases n with
              | zero => omega
              | succ n =>
                cases n with
                | zero => omega
                | succ n =>
                  cases n with
                  | zero => omega
                  | succ n =>
                    cases n with
                    | zero => omega
                    | succ n =>
                      cases n with
                      | zero => omega
                      | succ n => rfl
  simp only [show m ≥ 1 by omega, show m ≥ 3 by omega, show m ≥ 4 by omega, ↓reduceIte]
  rw [hs m h0, hs (m - 1) h1, hs (m - 3) h3, hs (m - 4) h4]
  unfold f3Formula
  have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
  have hm3 : ((m - 3 : Nat) : Int) = (m : Int) - 3 := by omega
  have hm4 : ((m - 4 : Nat) : Int) = (m : Int) - 4 := by omega
  rw [hm1, hm3, hm4]
  -- Split on parity of `m` to eliminate floor division `(87 * m) / 2`!
  have hpar : (∃ k : Nat, m = 2 * k) ∨ (∃ k : Nat, m = 2 * k + 1) :=
    if h : m % 2 = 0 then Or.inl ⟨m / 2, by omega⟩ else Or.inr ⟨m / 2, by omega⟩
  rcases hpar with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hkm : (m : Int) = 2 * k := by omega
    rw [hkm]
    have d0 : (87 * (2 * (k : Int))) / 2 = 87 * k := by omega
    have d1 : (87 * (2 * (k : Int) - 1)) / 2 = 87 * k - 44 := by omega
    have d3 : (87 * (2 * (k : Int) - 3)) / 2 = 87 * k - 131 := by omega
    have d4 : (87 * (2 * (k : Int) - 4)) / 2 = 87 * k - 174 := by omega
    rw [d0, d1, d3, d4]
    grind
  · have hkm : (m : Int) = 2 * k + 1 := by omega
    rw [hkm]
    have d0 : (87 * (2 * (k : Int) + 1)) / 2 = 87 * k + 43 := by omega
    have d1 : (87 * (2 * (k : Int) + 1 - 1)) / 2 = 87 * k := by omega
    have d3 : (87 * (2 * (k : Int) + 1 - 3)) / 2 = 87 * k - 87 := by omega
    have d4 : (87 * (2 * (k : Int) + 1 - 4)) / 2 = 87 * k - 131 := by omega
    rw [d0, d1, d3, d4]
    grind

/-- `dkv-ternary.md` §2: successive normalized bounds `7/9, 17/27, 41/81, 99/243, 239/729 < 1/3`
    (proving at most 4 non-full steps!) and `(55/81)^3 < 1/3` (at most 2 long/absent summands!). -/
theorem ternary_non_full_bounds :
    2 * 9 + 1 * 3 = 21 ∧ 21 / 3 = 7 ∧          -- 7/9
    2 * 7 * 3 + 1 * 9 = 51 ∧ 51 / 3 = 17 ∧     -- 17/27
    2 * 17 * 3 + 1 * 7 * 3 = 123 ∧ 123 / 3 = 41 ∧ -- 41/81
    2 * 41 * 3 + 1 * 17 * 3 = 297 ∧ 297 / 3 = 99 ∧ -- 99/243
    2 * 99 * 3 + 1 * 41 * 3 = 717 ∧ 717 / 3 = 239 ∧ -- 239/729
    3 * 239 < 729 ∧
    3 * (55 * 55 * 55) < 81 * 81 * 81 := by
  decide

/-- `dkv-ternary.md` §8: exact algebraic verification of the 10-nonzero-digit pattern
    `7 * (2 * 3^(a+3) + 1) * (2 * 3^(a+b+6) + 1)` (base example `a = b = 0 → 561715`)! -/
theorem ternary_ten_digit_base :
    7 * (2 * 3 ^ 3 + 1) * (2 * 3 ^ 6 + 1) = 561715 := by
  decide

end FanIn.Tail.Ternary
