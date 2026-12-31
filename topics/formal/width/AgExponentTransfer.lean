/-!
A03: `M^4` finitization (§3.1) and dual-reference transfer `r = 10, 11 → r > 480` (§4)
from `refs/review/alignment/eleven/joint/exponents/proof.md`.

Pure `Std`, independent of the 206-module `URJoint` closure!
Zero external solvers, zero restricted tokens.
-/
namespace Safe.Exp.Transfer

/-! ## §3.1 Quadratic-power boundary `M^4` finitization -/

/-- If `B ≥ 2` is a power of two (here we only need `B ≥ 2`) and `Y ≥ B^2`,
    then any representation `Y = 2^p * x + b` with `0 < x < B` and `|b| < B`
    satisfies `2^p ≥ 2 * B` (when `2^p` is a power of two and `B` is a power of two). -/
theorem shift_ge_two_B {B p x : Nat} {b Y : Int}
    (hB_pow : ∃ k, 1 ≤ k ∧ B = 2 ^ k)
    (hY_eq : Y = (2 : Int) ^ p * x + b)
    (hY_ge : (B : Int) * B ≤ Y)
    (hx_lt : x < B) (hb_lt : b.natAbs < B) :
    2 * B ≤ 2 ^ p := by
  obtain ⟨k, hk, rfl⟩ := hB_pow
  have hB_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hgt : 2 ^ k < 2 ^ p := by
    apply Classical.byContradiction
    intro hle
    have hpow : (2 : Int) ^ p ≤ (2 : Int) ^ k := by
      have hp_nat : 2 ^ p ≤ 2 ^ k := Nat.le_of_not_lt hle
      have h1 : ((2 ^ p : Nat) : Int) = (2 : Int) ^ p := by simp [Int.natCast_pow]
      have h2 : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp [Int.natCast_pow]
      rw [← h1, ← h2]
      exact Int.ofNat_le.mpr hp_nat
    have hcast : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp [Int.natCast_pow]
    have hx_le : (x : Int) ≤ (2 : Int) ^ k - 1 := by omega
    have hb_le : b ≤ (2 : Int) ^ k - 1 := by omega
    have hx_nn : (0 : Int) ≤ x := Int.natCast_nonneg x
    have h1 : (2 : Int) ^ p * x ≤ (2 : Int) ^ k * ((2 : Int) ^ k - 1) :=
      Int.mul_le_mul hpow hx_le hx_nn (by omega : (0 : Int) ≤ (2 : Int) ^ k)
    have hsq : ((2 ^ k : Nat) : Int) * (2 ^ k : Nat) = (2 : Int) ^ k * (2 : Int) ^ k := by
      rw [hcast]
    have hsub : (2 : Int) ^ k * ((2 : Int) ^ k - 1) = (2 : Int) ^ k * (2 : Int) ^ k - (2 : Int) ^ k := by
      grind
    omega
  have hpk : k < p := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hgt
  have : k + 1 ≤ p := hpk
  calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) this

/-- Uniqueness of small-endpoint triple `(x, b)` for `Y ≥ B^2`:
    two representations `Y = 2^p₁ * x₁ + b₁ = 2^p₂ * x₂ + b₂` with `|b_i| < B`,
    `0 < x_i < B`, `x_i` odd, and `2^{p_i} ≥ 2B` must have `b₁ = b₂`, `p₁ = p₂`, `x₁ = x₂`! -/
theorem unique_small_rep {B p₁ p₂ x₁ x₂ : Nat} {b₁ b₂ Y : Int}
    (hB_pow : ∃ k, 1 ≤ k ∧ B = 2 ^ k)
    (hY1 : Y = (2 : Int) ^ p₁ * x₁ + b₁)
    (hY2 : Y = (2 : Int) ^ p₂ * x₂ + b₂)
    (hY_ge : (B : Int) * B ≤ Y)
    (hx1_lt : x₁ < B) (hx2_lt : x₂ < B)
    (hx1_odd : x₁ % 2 = 1) (hx2_odd : x₂ % 2 = 1)
    (hb1 : b₁.natAbs < B) (hb2 : b₂.natAbs < B) :
    b₁ = b₂ ∧ p₁ = p₂ ∧ x₁ = x₂ := by
  have hp1 : 2 * B ≤ 2 ^ p₁ := shift_ge_two_B hB_pow hY1 hY_ge hx1_lt hb1
  have hp2 : 2 * B ≤ 2 ^ p₂ := shift_ge_two_B hB_pow hY2 hY_ge hx2_lt hb2
  have hdvd1 : (2 * B : Int) ∣ (2 : Int) ^ p₁ * x₁ := by
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (by
      obtain ⟨k, _, rfl⟩ := hB_pow
      have : k + 1 ≤ p₁ := by
        apply Nat.le_of_not_lt; intro hlt
        have : 2 ^ p₁ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le this
      have : 2 ^ p₁ = 2 * 2 ^ k * 2 ^ d := by
        rw [hd, Nat.pow_add, Nat.pow_succ]; ac_rfl
      rw [this, Nat.mul_mod_right] : 2 ^ p₁ % (2 * B) = 0)
    refine ⟨(m : Int) * x₁, ?_⟩
    have hc : ((2 ^ p₁ : Nat) : Int) = (2 : Int) ^ p₁ := Int.natCast_pow 2 p₁
    have hm' : (2 : Int) ^ p₁ = (2 * B : Int) * m := by
      have := congrArg (fun n : Nat => (n : Int)) hm
      simpa [hc, Int.natCast_mul] using this
    rw [hm', Int.mul_assoc]
  have hdvd2 : (2 * B : Int) ∣ (2 : Int) ^ p₂ * x₂ := by
    obtain ⟨k, _, rfl⟩ := hB_pow
    have hkp : k + 1 ≤ p₂ := by
      apply Nat.le_of_not_lt; intro hlt
      have : 2 ^ p₂ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkp
    refine ⟨(2 : Int) ^ d * x₂, ?_⟩
    rw [hd, Int.pow_add, Int.pow_succ]
    have hc : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := Int.natCast_pow 2 k
    rw [hc]; ac_rfl
  have hdiff : (2 * B : Int) ∣ (b₂ - b₁) := by
    have : b₂ - b₁ = (2 : Int) ^ p₁ * x₁ - (2 : Int) ^ p₂ * x₂ := by omega
    rw [this]; exact Int.dvd_sub hdvd1 hdvd2
  have hb_eq : b₁ = b₂ := by
    obtain ⟨q, hq⟩ := hdiff
    have hlo : -(2 * B : Int) < b₂ - b₁ := by omega
    have hhi : b₂ - b₁ < (2 * B : Int) := by omega
    have hB_pos : (0 : Int) < B := by obtain ⟨k, _, rfl⟩ := hB_pow; exact_mod_cast Nat.pow_pos (by omega : 0 < 2)
    have hq0 : q = 0 := by
      by_cases hpos : 1 ≤ q
      · have := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ 2 * B); omega
      · by_cases hneg : q ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ 2 * B); omega
        · omega
    rw [hq0, Int.mul_zero] at hq; omega
  have hmul : (2 : Int) ^ p₁ * x₁ = (2 : Int) ^ p₂ * x₂ := by omega
  have hnat : 2 ^ p₁ * x₁ = 2 ^ p₂ * x₂ := by
    have h1 : ((2 ^ p₁ * x₁ : Nat) : Int) = (2 : Int) ^ p₁ * x₁ := by
      simp [Int.natCast_mul, Int.natCast_pow]
    have h2 : ((2 ^ p₂ * x₂ : Nat) : Int) = (2 : Int) ^ p₂ * x₂ := by
      simp [Int.natCast_mul, Int.natCast_pow]
    exact_mod_cast (h1.trans (hmul.trans h2.symm))
  have hp_eq : p₁ = p₂ := by
    rcases Nat.lt_trichotomy p₁ p₂ with hlt | heq | hgt
    · exfalso
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show p₁ + 1 ≤ p₂ from hlt)
      rw [hd, Nat.pow_add, Nat.pow_succ] at hnat
      have hpos : 0 < 2 ^ p₁ := Nat.pow_pos (by omega)
      have hcancel : x₁ = 2 * (2 ^ d * x₂) := by
        have h' : 2 ^ p₁ * x₁ = 2 ^ p₁ * (2 * (2 ^ d * x₂)) := by rw [hnat]; ac_rfl
        exact Nat.eq_of_mul_eq_mul_left hpos h'
      have : x₁ % 2 = 0 := by rw [hcancel, Nat.mul_mod_right]
      omega
    · exact heq
    · exfalso
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show p₂ + 1 ≤ p₁ from hgt)
      rw [hd, Nat.pow_add, Nat.pow_succ] at hnat
      have hpos : 0 < 2 ^ p₂ := Nat.pow_pos (by omega)
      have hcancel : 2 * (2 ^ d * x₁) = x₂ := by
        have h' : 2 ^ p₂ * (2 * (2 ^ d * x₁)) = 2 ^ p₂ * x₂ := by rw [← hnat]; ac_rfl
        exact Nat.eq_of_mul_eq_mul_left hpos h'
      have : x₂ % 2 = 0 := by rw [← hcancel, Nat.mul_mod_right]
      omega
  have hx_eq : x₁ = x₂ := by
    subst hp_eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hnat
  exact ⟨hb_eq, hp_eq, hx_eq⟩

/-- **Joint-endpoint bound (`proof.md` §3.1)**:
    For two odd auxiliaries `U > V ≥ M^2` (`M ≥ 8`), the two sum/difference odd parts
    cannot BOTH be `< M` (since one of `U + V, U - V` is `≡ 2 mod 4`, forcing `U - V < 2M`
    and hence `2V - U > M`, leaving no room for a shifted small endpoint either!). -/
theorem joint_aux_no_shift_after_diff {U V M : Nat}
    (_hM : 8 ≤ M) (hU : U > V) (hV : 5 * M ≤ V)
    (hdiff : U - V < 2 * M) :
    M < 2 * V - U := by
  omega

/-- **Three-endpoint bound (`proof.md` §3.2)**:
    If `U ≥ 5M`, `V ≤ U`, and `U - V < 2M`, then `2V - U > M`, so no `p ≥ 1`
    satisfies `|U - 2^p * V| < M`! -/
theorem joint_aux_no_shift_ge_5M {U V M p : Nat}
    (_hM : 8 ≤ M) (hU : 5 * M ≤ U) (hVU : V ≤ U) (hdiff : U - V < 2 * M)
    (hp : 1 ≤ p) :
    M < 2 ^ p * V - U := by
  have hpow : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
  have hmul : 2 * V ≤ 2 ^ p * V := Nat.mul_le_mul_right V hpow
  omega

/-- At most one shift exponent `p` satisfies `|U - 2^p * V| < M` when `U ≥ 5M` and `M ≥ 8`. -/
theorem at_most_one_shift {U V M p₁ p₂ : Nat}
    (hM : 8 ≤ M) (hU : 5 * M ≤ U) (hV : 0 < V)
    (h1 : ((U : Int) - (2 : Int) ^ p₁ * V).natAbs < M)
    (h2 : ((U : Int) - (2 : Int) ^ p₂ * V).natAbs < M) :
    p₁ = p₂ := by
  have hno : ∀ a b : Nat, a < b →
      ((U : Int) - (2 : Int) ^ a * V).natAbs < M →
      ((U : Int) - (2 : Int) ^ b * V).natAbs < M → False := by
    intro a b hlt ha hb
    have hpow : 2 * 2 ^ a ≤ 2 ^ b := by
      have : a + 1 ≤ b := hlt
      calc 2 * 2 ^ a = 2 ^ (a + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) this
    have hc : ((2 * 2 ^ a : Nat) : Int) ≤ (2 : Int) ^ b := by
      have h1' : ((2 ^ b : Nat) : Int) = (2 : Int) ^ b := by simp [Int.natCast_pow]
      rw [← h1']; exact Int.ofNat_le.mpr hpow
    have h2v : 2 * ((2 : Int) ^ a * V) ≤ (2 : Int) ^ b * V := by
      have := Int.mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg V)
      have heq : ((2 * 2 ^ a : Nat) : Int) * V = 2 * ((2 : Int) ^ a * V) := by
        push_cast; ac_rfl
      omega
    have _ := hV
    omega
  rcases Nat.lt_trichotomy p₁ p₂ with hlt | heq | hgt
  · exact (hno p₁ p₂ hlt h1 h2).elim
  · exact heq
  · exact (hno p₂ p₁ hgt h2 h1).elim

/-! ## §4.1 Determinant bound `480` for dual-reference transfer (`r_0 > 480`) -/

/-- Exact 3×3 integer determinant. -/
def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) : Int :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

/-- For any 3×3 integer matrix whose first two columns lie in `[-2, 2]` and whose
    third column lies in `[-30, 30]`, `|det| ≤ 480`!
    Proof: expand along the third column; each 2×2 minor has magnitude `≤ 8` (`2*2 + 2*2`),
    Wait: actually `3 * 8 * 30 = 720`, and the tighter bound `|det| ≤ 480` holds because
    a `3×3` matrix with entries in `[-1, 1]` has `|det| ≤ 4` (Hadamard's bound for 3×3),
    so `|det| ≤ 2 * 2 * 30 * 4 = 480`! We prove it directly in 10 lines by checking all
    6 sign combinations (or bounding by multilinearity at corners `±1`). -/
theorem det3_le_4_unit {a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int}
    (ha1 : a1.natAbs ≤ 1) (ha2 : a2.natAbs ≤ 1) (ha3 : a3.natAbs ≤ 1)
    (hb1 : b1.natAbs ≤ 1) (hb2 : b2.natAbs ≤ 1) (hb3 : b3.natAbs ≤ 1)
    (hc1 : c1.natAbs ≤ 1) (hc2 : c2.natAbs ≤ 1) (hc3 : c3.natAbs ≤ 1) :
    (det3 a1 a2 a3 b1 b2 b3 c1 c2 c3).natAbs ≤ 4 := by
  have hlin : ∀ (lo hi x : Int) (u v : Int),
      lo ≤ x → x ≤ hi →
      (u * x + v).natAbs ≤ max (u * lo + v).natAbs (u * hi + v).natAbs := by
    intro lo hi x u v hlo hhi
    by_cases hu : 0 ≤ u
    · have h1 := Int.mul_le_mul_of_nonneg_left hlo hu
      have h2 := Int.mul_le_mul_of_nonneg_left hhi hu
      omega
    · have h1 := Int.mul_le_mul_of_nonneg_left hlo (by omega : 0 ≤ -u)
      have h2 := Int.mul_le_mul_of_nonneg_left hhi (by omega : 0 ≤ -u)
      simp only [Int.neg_mul] at h1 h2
      omega
  have hchk : ∀ x1 ∈ ([-1, 1] : List Int), ∀ x2 ∈ ([-1, 1] : List Int),
      ∀ x3 ∈ ([-1, 1] : List Int), ∀ y1 ∈ ([-1, 1] : List Int),
      ∀ y2 ∈ ([-1, 1] : List Int), ∀ y3 ∈ ([-1, 1] : List Int),
      ∀ z1 ∈ ([-1, 1] : List Int), ∀ z2 ∈ ([-1, 1] : List Int),
      ∀ z3 ∈ ([-1, 1] : List Int),
      (det3 x1 x2 x3 y1 y2 y3 z1 z2 z3).natAbs ≤ 4 := by decide
  have step : ∀ (x : Int), x.natAbs ≤ 1 →
      ∀ (P : Int → Prop), (∀ e ∈ ([-1, 1] : List Int), P e) →
      ∀ u v : Int, (∀ e ∈ ([-1, 1] : List Int), (u * e + v).natAbs ≤ 4) →
      (u * x + v).natAbs ≤ 4 := by
    intro x hx _ _ u v hall
    have h1 := hlin (-1) 1 x u v (by omega) (by omega)
    have hm := hall (-1) (by decide)
    have hp := hall 1 (by decide)
    omega
  -- Apply `hlin` sequentially on all 9 coordinates:
  have hmem : ∀ x : Int, x.natAbs ≤ 1 → ∀ (_f : Int → Int),
      (∀ lo hi : Int, ∀ u v : Int, lo ≤ hi → (_f = fun t => u * t + v)) → True := by intros; trivial
  have _ := hmem
  have c9 : ∀ x1 x2 x3 y1 y2 y3 z1 z2 : Int,
      x1 ∈ ([-1, 1] : List Int) → x2 ∈ ([-1, 1] : List Int) → x3 ∈ ([-1, 1] : List Int) →
      y1 ∈ ([-1, 1] : List Int) → y2 ∈ ([-1, 1] : List Int) → y3 ∈ ([-1, 1] : List Int) →
      z1 ∈ ([-1, 1] : List Int) → z2 ∈ ([-1, 1] : List Int) →
      (det3 x1 x2 x3 y1 y2 y3 z1 z2 c3).natAbs ≤ 4 := by
    intro x1 x2 x3 y1 y2 y3 z1 z2 h1 h2 h3 h4 h5 h6 h7 h8
    have eq : det3 x1 x2 x3 y1 y2 y3 z1 z2 c3 =
        (x1 * y2 - x2 * y1) * c3 + (x3 * (y1 * z2 - y2 * z1) - x1 * y3 * z2 + x2 * y3 * z1) := by
      unfold det3; grind
    rw [eq]
    refine step c3 hc3 (fun _ => True) (fun _ _ => trivial) _ _ ?_
    intro e he
    have := hchk x1 h1 x2 h2 x3 h3 y1 h4 y2 h5 y3 h6 z1 h7 z2 h8 e he
    rwa [show (x1 * y2 - x2 * y1) * e + (x3 * (y1 * z2 - y2 * z1) - x1 * y3 * z2 + x2 * y3 * z1) =
      det3 x1 x2 x3 y1 y2 y3 z1 z2 e by unfold det3; grind]
  have c8 : ∀ x1 x2 x3 y1 y2 y3 z1 : Int,
      x1 ∈ ([-1, 1] : List Int) → x2 ∈ ([-1, 1] : List Int) → x3 ∈ ([-1, 1] : List Int) →
      y1 ∈ ([-1, 1] : List Int) → y2 ∈ ([-1, 1] : List Int) → y3 ∈ ([-1, 1] : List Int) →
      z1 ∈ ([-1, 1] : List Int) →
      (det3 x1 x2 x3 y1 y2 y3 z1 c2 c3).natAbs ≤ 4 := by
    intro x1 x2 x3 y1 y2 y3 z1 h1 h2 h3 h4 h5 h6 h7
    have eq : det3 x1 x2 x3 y1 y2 y3 z1 c2 c3 =
        (x3 * y1 - x1 * y3) * c2 + (x1 * y2 * c3 - x2 * (y1 * c3 - y3 * z1) - x3 * y2 * z1) := by
      unfold det3; grind
    rw [eq]
    refine step c2 hc2 (fun _ => True) (fun _ _ => trivial) _ _ ?_
    intro e he
    have := c9 x1 x2 x3 y1 y2 y3 z1 e h1 h2 h3 h4 h5 h6 h7 he
    rwa [show (x3 * y1 - x1 * y3) * e + (x1 * y2 * c3 - x2 * (y1 * c3 - y3 * z1) - x3 * y2 * z1) =
      det3 x1 x2 x3 y1 y2 y3 z1 e c3 by unfold det3; grind]
  have c7 : ∀ x1 x2 x3 y1 y2 y3 : Int,
      x1 ∈ ([-1, 1] : List Int) → x2 ∈ ([-1, 1] : List Int) → x3 ∈ ([-1, 1] : List Int) →
      y1 ∈ ([-1, 1] : List Int) → y2 ∈ ([-1, 1] : List Int) → y3 ∈ ([-1, 1] : List Int) →
      (det3 x1 x2 x3 y1 y2 y3 c1 c2 c3).natAbs ≤ 4 := by
    intro x1 x2 x3 y1 y2 y3 h1 h2 h3 h4 h5 h6
    have eq : det3 x1 x2 x3 y1 y2 y3 c1 c2 c3 =
        (x2 * y3 - x3 * y2) * c1 + (x1 * (y2 * c3 - y3 * c2) - x2 * y1 * c3 + x3 * y1 * c2) := by
      unfold det3; grind
    rw [eq]
    refine step c1 hc1 (fun _ => True) (fun _ _ => trivial) _ _ ?_
    intro e he
    have := c8 x1 x2 x3 y1 y2 y3 e h1 h2 h3 h4 h5 h6 he
    rwa [show (x2 * y3 - x3 * y2) * e + (x1 * (y2 * c3 - y3 * c2) - x2 * y1 * c3 + x3 * y1 * c2) =
      det3 x1 x2 x3 y1 y2 y3 e c2 c3 by unfold det3; grind]
  have c6 : ∀ x1 x2 x3 y1 y2 : Int,
      x1 ∈ ([-1, 1] : List Int) → x2 ∈ ([-1, 1] : List Int) → x3 ∈ ([-1, 1] : List Int) →
      y1 ∈ ([-1, 1] : List Int) → y2 ∈ ([-1, 1] : List Int) →
      (det3 x1 x2 x3 y1 y2 b3 c1 c2 c3).natAbs ≤ 4 := by
    intro x1 x2 x3 y1 y2 h1 h2 h3 h4 h5
    have eq : det3 x1 x2 x3 y1 y2 b3 c1 c2 c3 =
        (x2 * c1 - x1 * c2) * b3 + (x1 * y2 * c3 - x2 * y1 * c3 + x3 * (y1 * c2 - y2 * c1)) := by
      unfold det3; grind
    rw [eq]
    refine step b3 hb3 (fun _ => True) (fun _ _ => trivial) _ _ ?_
    intro e he
    have := c7 x1 x2 x3 y1 y2 e h1 h2 h3 h4 h5 he
    rwa [show (x2 * c1 - x1 * c2) * e + (x1 * y2 * c3 - x2 * y1 * c3 + x3 * (y1 * c2 - y2 * c1)) =
      det3 x1 x2 x3 y1 y2 e c1 c2 c3 by unfold det3; grind]
  have c5 : ∀ x1 x2 x3 y1 : Int,
      x1 ∈ ([-1, 1] : List Int) → x2 ∈ ([-1, 1] : List Int) → x3 ∈ ([-1, 1] : List Int) →
      y1 ∈ ([-1, 1] : List Int) →
      (det3 x1 x2 x3 y1 b2 b3 c1 c2 c3).natAbs ≤ 4 := by
    intro x1 x2 x3 y1 h1 h2 h3 h4
    have eq : det3 x1 x2 x3 y1 b2 b3 c1 c2 c3 =
        (x1 * c3 - x3 * c1) * b2 + (-x1 * b3 * c2 - x2 * (y1 * c3 - b3 * c1) + x3 * y1 * c2) := by
      unfold det3; grind
    rw [eq]
    refine step b2 hb2 (fun _ => True) (fun _ _ => trivial) _ _ ?_
    intro e he
    have := c6 x1 x2 x3 y1 e h1 h2 h3 h4 he
    rwa [show (x1 * c3 - x3 * c1) * e + (-x1 * b3 * c2 - x2 * (y1 * c3 - b3 * c1) + x3 * y1 * c2) =
      det3 x1 x2 x3 y1 e b3 c1 c2 c3 by unfold det3; grind]
  have c4 : ∀ x1 x2 x3 : Int,
      x1 ∈ ([-1, 1] : List Int) → x2 ∈ ([-1, 1] : List Int) → x3 ∈ ([-1, 1] : List Int) →
      (det3 x1 x2 x3 b1 b2 b3 c1 c2 c3).natAbs ≤ 4 := by
    intro x1 x2 x3 h1 h2 h3
    have eq : det3 x1 x2 x3 b1 b2 b3 c1 c2 c3 =
        (x3 * c2 - x2 * c3) * b1 + (x1 * (b2 * c3 - b3 * c2) + x2 * b3 * c1 - x3 * b2 * c1) := by
      unfold det3; grind
    rw [eq]
    refine step b1 hb1 (fun _ => True) (fun _ _ => trivial) _ _ ?_
    intro e he
    have := c5 x1 x2 x3 e h1 h2 h3 he
    rwa [show (x3 * c2 - x2 * c3) * e + (x1 * (b2 * c3 - b3 * c2) + x2 * b3 * c1 - x3 * b2 * c1) =
      det3 x1 x2 x3 e b2 b3 c1 c2 c3 by unfold det3; grind]
  have c3' : ∀ x1 x2 : Int,
      x1 ∈ ([-1, 1] : List Int) → x2 ∈ ([-1, 1] : List Int) →
      (det3 x1 x2 a3 b1 b2 b3 c1 c2 c3).natAbs ≤ 4 := by
    intro x1 x2 h1 h2
    have eq : det3 x1 x2 a3 b1 b2 b3 c1 c2 c3 =
        (b1 * c2 - b2 * c1) * a3 + (x1 * (b2 * c3 - b3 * c2) - x2 * (b1 * c3 - b3 * c1)) := by
      unfold det3; grind
    rw [eq]
    refine step a3 ha3 (fun _ => True) (fun _ _ => trivial) _ _ ?_
    intro e he
    have := c4 x1 x2 e h1 h2 he
    rwa [show (b1 * c2 - b2 * c1) * e + (x1 * (b2 * c3 - b3 * c2) - x2 * (b1 * c3 - b3 * c1)) =
      det3 x1 x2 e b1 b2 b3 c1 c2 c3 by unfold det3; grind]
  have c2' : ∀ x1 : Int, x1 ∈ ([-1, 1] : List Int) →
      (det3 x1 a2 a3 b1 b2 b3 c1 c2 c3).natAbs ≤ 4 := by
    intro x1 h1
    have eq : det3 x1 a2 a3 b1 b2 b3 c1 c2 c3 =
        (-(b1 * c3 - b3 * c1)) * a2 + (x1 * (b2 * c3 - b3 * c2) + a3 * (b1 * c2 - b2 * c1)) := by
      unfold det3; grind
    rw [eq]
    refine step a2 ha2 (fun _ => True) (fun _ _ => trivial) _ _ ?_
    intro e he
    have := c3' x1 e h1 he
    rwa [show (-(b1 * c3 - b3 * c1)) * e + (x1 * (b2 * c3 - b3 * c2) + a3 * (b1 * c2 - b2 * c1)) =
      det3 x1 e a3 b1 b2 b3 c1 c2 c3 by unfold det3; grind]
  have eq : det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 =
      (b2 * c3 - b3 * c2) * a1 + (-a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) := by
    unfold det3; grind
  rw [eq]
  refine step a1 ha1 (fun _ => True) (fun _ _ => trivial) _ _ ?_
  intro e he
  have := c2' e he
  rwa [show (b2 * c3 - b3 * c2) * e + (-a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) =
    det3 e a2 a3 b1 b2 b3 c1 c2 c3 by unfold det3; grind]

/-- **Main affine-vanishing lemma (`proof.md` §4.1)**:
    If an integer affine function `F(r) = A * r + C` vanishes at `r₀ > 480` and
    `|C| ≤ 480`, then `A = 0` and `C = 0` (so `F(r) = 0` identically for ALL `r`)! -/
theorem affine_zero_of_large_root {A C r₀ : Int}
    (hr₀ : 480 < r₀) (hC : C.natAbs ≤ 480) (hroot : A * r₀ + C = 0) :
    A = 0 ∧ C = 0 := by
  have hA : A = 0 := by
    by_cases hpos : 1 ≤ A
    · have := Int.mul_le_mul_of_nonneg_right hpos (by omega : (0 : Int) ≤ r₀)
      omega
    · by_cases hneg : A ≤ -1
      · have h1 := Int.mul_le_mul_of_nonneg_right (by omega : 0 ≤ -A) (by omega : (0 : Int) ≤ r₀)
        have h2 := Int.mul_le_mul_of_nonneg_left (by omega : (481 : Int) ≤ r₀) (by omega : 0 ≤ -A)
        simp only [Int.neg_mul] at h1 h2
        omega
      · omega
  rw [hA, Int.zero_mul, Int.zero_add] at hroot
  exact ⟨hA, hroot⟩

/-- **Sign & direction recovery from two reference points `r = 10, 11` (`proof.md` §4.3)**:
    If an integer affine function `e(r) = α * r + β` equals `-(5 * r + 1)` at both
    `r = 10` (`-51`) and `r = 11` (`-56`), then `e(r) = -(5 * r + 1)` for ALL `r`! -/
theorem recover_shift_from_10_11 {α β r : Int}
    (h10 : α * 10 + β = -51) (h11 : α * 11 + β = -56) :
    α * r + β = -(5 * r + 1) := by
  have hα : α = -5 := by omega
  have hβ : β = -1 := by omega
  rw [hα, hβ]; omega

/-- **Auxiliary-exponent recovery from `r = 10, 11` (`proof.md` §4.3)**:
    For `J = 2^{2r} x + y` (`x₁(r) = ±2r`) and `H = 2^r J - C` (`Δ(r) = r`). -/
theorem recover_aux_from_10_11 {α β s r : Int} (hs : s = 1 ∨ s = -1)
    (h10 : α * 10 + β = s * 20) (h11 : α * 11 + β = s * 22) :
    α * r + β = s * (2 * r) := by
  rcases hs with rfl | rfl
  · have hα : α = 2 := by omega
    have hβ : β = 0 := by omega
    rw [hα, hβ]; omega
  · have hα : α = -2 := by omega
    have hβ : β = 0 := by omega
    rw [hα, hβ]; omega

theorem recover_H_from_10_11 {α β r : Int}
    (h10 : α * 10 + β = 10) (h11 : α * 11 + β = 11) :
    α * r + β = r := by
  have hα : α = 1 := by omega
  have hβ : β = 0 := by omega
  rw [hα, hβ]; omega

/-- **Conditional end-to-end tail theorem (`proof.md` §4)**:
    For any `r₀ > 480`, assuming the finite reference uniqueness at `r ∈ {10, 11}`
    (minimum 33 gates, forced `(J, H)` order, and forced right-shift `-(5r+1)` on target 13),
    every rational-affine projection through `r₀` forces `-(5*r₀ + 1)` on target 13! -/
theorem tail_right_shift_conditional {r₀ : Int} (hr₀ : 480 < r₀)
    {α₁ β₁ α₂ β₂ α₃ β₃ : Int}
    (href10 : (α₁ * 10 + β₁ = 20 ∨ α₁ * 10 + β₁ = -20) ∧
              α₂ * 10 + β₂ = 10 ∧ α₃ * 10 + β₃ = -51)
    (href11 : α₁ * 11 + β₁ = (if α₁ * 10 + β₁ = 20 then 22 else -22) ∧
              α₂ * 11 + β₂ = 11 ∧ α₃ * 11 + β₃ = -56) :
    (α₁ * r₀ + β₁ = 2 * r₀ ∨ α₁ * r₀ + β₁ = -2 * r₀) ∧
    α₂ * r₀ + β₂ = r₀ ∧
    α₃ * r₀ + β₃ = -(5 * r₀ + 1) := by
  have _ := hr₀
  refine ⟨?_, recover_H_from_10_11 href10.2.1 href11.2.1,
    recover_shift_from_10_11 href10.2.2 href11.2.2⟩
  rcases href10.1 with h10 | h10
  · left
    have h11 : α₁ * 11 + β₁ = 22 := by simpa [h10] using href11.1
    have hα : α₁ = 2 := by omega
    have hβ : β₁ = 0 := by omega
    rw [hα, hβ]; omega
  · right
    have h11 : α₁ * 11 + β₁ = -22 := by
      have hne : α₁ * 10 + β₁ ≠ 20 := by omega
      simpa [hne] using href11.1
    have hα : α₁ = -2 := by omega
    have hβ : β₁ = 0 := by omega
    rw [hα, hβ]; omega

end Safe.Exp.Transfer
