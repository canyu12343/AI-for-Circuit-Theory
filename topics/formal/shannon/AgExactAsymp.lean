import AgExactUnsigned

/-!
# A01 Explicit Asymptotic Parameter Instantiation (`exact-transpose`)

For `L = W.log2`, `h = rank L`, `b = L - 4 * h`, and `D = W / (L * L)` (with
`256 ≤ L` so `b ≥ 1`, `D ≥ 1`, and `2 * b ≥ L`), we prove the completely
explicit, cleared-denominator natural-number bound:

  `2 * (L * L) * (D + p + u + K * 2^b * b * (N.log2 + 1)) ≤ L * W + (14 + 5 * K) * W * h`

whenever `1 ≤ K`, `2 * p + u ≤ N := ceilQuot W b`, and
`u ≤ K * 2^b * ceilQuot N D`.

Dividing by `2 * L^2` gives `cost ≤ W / (2 * L) + ((14 + 5 * K) / 2) * W * h / L^2`
with no floating point and no hidden constants.

Corollaries:
- `exact_unsigned_asymp`: instantiates `exact_unsigned_odd` (`K = 2`) to get
  `2 * L^2 * a.length ≤ L * w + 24 * w * rank L` at exact depth `rank (wt x)`.

No `Mathlib` import is used. Everything runs on Lean 4.36.0 `Std` only.
-/
namespace Shift.Exact

open Shift.Positive

/-- Explicit polynomial-vs-exponential bound: `8 * rank L ≤ L` for `L ≥ 256`. -/
theorem eight_mul_rank_le (L : Nat) (hL : 256 ≤ L) : 8 * rank L ≤ L := by
  have haux : ∀ k : Nat, 8 ≤ k → 16 * k ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h8 : k = 7
      · subst h8; decide
      have h1 := ih (by omega)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
  by_cases hsmall : rank L ≤ 8
  · omega
  have h9 : 8 ≤ rank L - 1 := by omega
  have hpow := haux (rank L - 1) h9
  have hlt : 2 ^ (rank L - 1) < L := by
    apply Classical.byContradiction
    intro hge
    have := rank_min (n := L) (d := rank L - 1) (by omega)
    omega
  omega

/-- Cleared-denominator asymptotic bound for `exact-transpose` with any color
multiplier `K ≥ 1` (`K = 2` for unsigned, `K = 4` for signed NAF). -/
theorem exact_transpose_cost_bound {W K p u : Nat} (hL_big : 256 ≤ W.log2) (_hK : 1 ≤ K)
    (hpu : 2 * p + u ≤ ceilQuot W (W.log2 - 4 * rank W.log2))
    (hu : u ≤ K * 2 ^ (W.log2 - 4 * rank W.log2) *
      ceilQuot (ceilQuot W (W.log2 - 4 * rank W.log2)) (W / (W.log2 * W.log2))) :
    let L := W.log2
    let h := rank L
    let b := L - 4 * h
    let D := W / (L * L)
    let N := ceilQuot W b
    2 * (L * L) * (D + p + u + K * 2 ^ b * b * (N.log2 + 1)) ≤
      L * W + (14 + 5 * K) * W * h := by
  dsimp only
  let L := W.log2
  let h := rank L
  let b := L - 4 * h
  let D := W / (L * L)
  let N := ceilQuot W b
  have h8h : 8 * h ≤ L := eight_mul_rank_le L hL_big
  have hb_ge_half : L ≤ 2 * b := by omega
  have hb_pos : 0 < b := by omega
  have hb_le_L : b ≤ L := by omega
  have hh_ge_8 : 8 ≤ h := by
    have hr := rank_spec L
    apply Classical.byContradiction
    intro hlt
    have hle7 : h ≤ 7 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hle7
    have h128 : 2 ^ 7 = 128 := by decide
    change L ≤ 2 ^ h at hr
    omega
  have hh_pos : 0 < h := by omega
  have hL_pow : 2 ^ L ≤ W := by
    have hWne : W ≠ 0 := by
      intro hz; have : L = 0 := by change W.log2 = 0; rw [hz]; simp
      omega
    exact Nat.log2_self_le hWne
  have hL4_le_2_4h : L * L * L * L ≤ 2 ^ (4 * h) := by
    have h1 : L ≤ 2 ^ h := rank_spec L
    have h2 : L * L ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul h1 h1
    have h3 : (L * L) * (L * L) ≤ (2 ^ h * 2 ^ h) * (2 ^ h * 2 ^ h) := Nat.mul_le_mul h2 h2
    have h4 : (2 ^ h * 2 ^ h) * (2 ^ h * 2 ^ h) = 2 ^ (4 * h) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    have h5 : L * L * L * L = (L * L) * (L * L) := by ac_rfl
    omega
  have h2b_le_W : 2 ^ b * (L * L * L * L) ≤ W := by
    have hmul : 2 ^ b * 2 ^ (4 * h) = 2 ^ L := by
      rw [← Nat.pow_add, show b + 4 * h = L by omega]
    calc 2 ^ b * (L * L * L * L)
        ≤ 2 ^ b * 2 ^ (4 * h) := Nat.mul_le_mul_left _ hL4_le_2_4h
      _ = 2 ^ L := hmul
      _ ≤ W := hL_pow
  have hW_ge_L4 : L * L * L * L ≤ W :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))) h2b_le_W
  have hL2_le_W : L * L ≤ W := by
    have : L * L ≤ L * L * L * L := by
      calc L * L = (L * L) * 1 := by omega
        _ ≤ (L * L) * (L * L) := Nat.mul_le_mul_left _ (Nat.mul_pos (by omega) (by omega))
        _ = L * L * L * L := by ac_rfl
    omega
  have h2L_le_W : 2 * L ≤ W := by
    have : 2 * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
    omega
  have hW_ge_2D : D * (L * L) ≤ W := Nat.div_mul_le_self W (L * L)
  have hD_le_W : D ≤ W := Nat.div_le_self W _
  -- Bound 1: 2 * L^2 * D ≤ W * h (since 2 ≤ h)
  have hterm_D : 2 * (L * L) * D ≤ W * h := by
    have h1 : 2 * (L * L) * D = 2 * (D * (L * L)) := by ac_rfl
    have h2 : 2 * W ≤ W * h := by
      calc 2 * W ≤ h * W := Nat.mul_le_mul_right W (by omega)
        _ = W * h := Nat.mul_comm h W
    omega
  -- Basic N bounds
  have hN_mul_b : N * b ≤ W + b := by
    change ceilQuot W b * b ≤ W + b
    unfold ceilQuot
    have h1 := Nat.div_mul_le_self (W + b - 1) b
    omega
  have hN_le_W : N ≤ W := by
    change ceilQuot W b ≤ W
    unfold ceilQuot
    have h1 : W + b - 1 ≤ W * b := by
      have : W * 2 ≤ W * b := Nat.mul_le_mul_left W (by omega)
      omega
    exact Nat.div_le_of_le_mul (Nat.mul_comm b W ▸ h1)
  have hLN_le : L * N ≤ 2 * W + 2 * L := by
    have h1 : L * N ≤ (2 * b) * N := Nat.mul_le_mul_right N hb_ge_half
    have h2 : (2 * b) * N = 2 * (N * b) := by ac_rfl
    omega
  -- Bound 2: L^2 * N ≤ L * W + 13 * W * h
  have hterm_N : L * L * N ≤ L * W + 13 * W * h := by
    have hstep : N * L = N * b + 4 * (h * N) := by
      have hL_eq : L = b + 4 * h := by omega
      calc N * L = N * (b + 4 * h) := by rw [hL_eq]
        _ = N * b + N * (4 * h) := Nat.mul_add N b (4 * h)
        _ = N * b + 4 * (h * N) := by ac_rfl
    have hL2N : L * L * N = L * (N * L) := by ac_rfl
    rw [hL2N, hstep, Nat.mul_add]
    have h1 : L * (N * b) ≤ L * W + L * b := by
      have := Nat.mul_le_mul_left L hN_mul_b
      rwa [Nat.mul_add] at this
    have h2 : L * b ≤ L * L := Nat.mul_le_mul_left L hb_le_L
    have h3 : L * L ≤ W * h := Nat.le_trans hL2_le_W (Nat.le_mul_of_pos_right W hh_pos)
    have h4 : L * (4 * (h * N)) = 4 * h * (L * N) := by ac_rfl
    have h5 : 4 * h * (L * N) ≤ 4 * h * (2 * W + 2 * L) := Nat.mul_le_mul_left _ hLN_le
    have h6 : 4 * h * (2 * W + 2 * L) ≤ 12 * (W * h) := by
      calc 4 * h * (2 * W + 2 * L)
          ≤ 4 * h * (3 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 12 * (W * h) := by ac_rfl
    have h13 : 13 * W * h = 13 * (W * h) := by ac_rfl
    rw [h4, h13]
    omega
  -- Bound 3: L^2 * u ≤ K * W * h (since 2^b * L^2 ≤ D, so 2^b * L^2 * ceilQuot N D ≤ N + D ≤ 2 * W)
  have hterm_u : L * L * u ≤ K * W * h := by
    have hD_pos : 0 < D := Nat.div_pos hL2_le_W (Nat.mul_pos (by omega) (by omega))
    have hc_le : ceilQuot N D * D ≤ N + D := by
      unfold ceilQuot
      have h1 := Nat.div_mul_le_self (N + D - 1) D
      omega
    have h2bL2_le_D : 2 ^ b * (L * L) ≤ D := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr
      have : 2 ^ b * (L * L) * (L * L) = 2 ^ b * (L * L * L * L) := by ac_rfl
      omega
    have h_core : L * L * (2 ^ b * ceilQuot N D) ≤ 2 * W := by
      have h1 : 2 ^ b * (L * L) * ceilQuot N D ≤ D * ceilQuot N D :=
        Nat.mul_le_mul_right _ h2bL2_le_D
      have h2 : D * ceilQuot N D ≤ N + D := by rwa [Nat.mul_comm]
      have h3 : L * L * (2 ^ b * ceilQuot N D) = 2 ^ b * (L * L) * ceilQuot N D := by ac_rfl
      omega
    have hK_mul : L * L * (K * 2 ^ b * ceilQuot N D) ≤ 2 * K * W := by
      have : L * L * (K * 2 ^ b * ceilQuot N D) = K * (L * L * (2 ^ b * ceilQuot N D)) := by ac_rfl
      rw [this]
      calc K * (L * L * (2 ^ b * ceilQuot N D))
          ≤ K * (2 * W) := Nat.mul_le_mul_left K h_core
        _ = 2 * K * W := by ac_rfl
    calc L * L * u
        ≤ L * L * (K * 2 ^ b * ceilQuot N D) := Nat.mul_le_mul_left _ hu
      _ ≤ 2 * K * W := hK_mul
      _ ≤ h * (K * W) := by
        have : 2 * K * W = 2 * (K * W) := by ac_rfl
        rw [this]
        exact Nat.mul_le_mul_right _ (by omega)
      _ = K * W * h := by ac_rfl
  -- Bound 4: 2 * L^2 * (K * 2^b * b * (N.log2 + 1)) ≤ 4 * K * W * h
  have hlogN_le : N.log2 + 1 ≤ 2 * L := by
    by_cases hN0 : N = 0
    · rw [hN0]; simp; omega
    have hN_lt : N < 2 ^ (L + 1) := by
      have hW_lt : W < 2 ^ (L + 1) := Nat.lt_log2_self
      have hb_lt : b ≤ 2 ^ (L + 1) := by
        have := Nat.lt_two_pow_self (n := L)
        have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
        omega
      have hnum : W + b - 1 < 2 ^ (L + 1) * b := by
        calc W + b - 1 < 2 ^ (L + 1) + 2 ^ (L + 1) := by omega
          _ = 2 ^ (L + 1) * 2 := by omega
          _ ≤ 2 ^ (L + 1) * b := Nat.mul_le_mul_left _ (by omega)
      change ceilQuot W b < 2 ^ (L + 1)
      unfold ceilQuot
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm b _ ▸ hnum)
    have hlt := (Nat.log2_lt hN0).mpr hN_lt
    omega
  have hterm_trans : 2 * (L * L) * (K * 2 ^ b * b * (N.log2 + 1)) ≤ 4 * K * W * h := by
    have hprod : 2 * (L * L) * (K * 2 ^ b * b * (N.log2 + 1)) ≤
        2 * (L * L) * (K * 2 ^ b * L * (2 * L)) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_left _ hb_le_L
      · exact hlogN_le
    have hrearr : 2 * (L * L) * (K * 2 ^ b * L * (2 * L)) =
        4 * K * (2 ^ b * (L * L * L * L)) := by
      have h4 : 2 * 2 = 4 := rfl
      calc 2 * (L * L) * (K * 2 ^ b * L * (2 * L))
          = (2 * 2) * K * (2 ^ b * (L * L * L * L)) := by ac_rfl
        _ = 4 * K * (2 ^ b * (L * L * L * L)) := by rw [h4]
    have hstep := Nat.mul_le_mul_left (4 * K) h2b_le_W
    have hmul_h : 4 * K * W ≤ 4 * K * W * h := Nat.le_mul_of_pos_right _ hh_pos
    omega
  -- Combine all four bounds!
  have hpu_mul : 2 * (L * L) * (p + u) = L * L * (2 * p + u) + L * L * u := by
    have : 2 * (L * L) * (p + u) = L * L * (2 * (p + u)) := by ac_rfl
    rw [this, show 2 * (p + u) = (2 * p + u) + u by omega, Nat.mul_add]
  have hpu_le : 2 * (L * L) * (p + u) ≤ L * W + 13 * W * h + K * W * h := by
    have hN_step : L * L * (2 * p + u) ≤ L * L * N := Nat.mul_le_mul_left _ hpu
    omega
  have hdist : 2 * (L * L) * (D + p + u + K * 2 ^ b * b * (N.log2 + 1)) =
      2 * (L * L) * D + 2 * (L * L) * (p + u) +
      2 * (L * L) * (K * 2 ^ b * b * (N.log2 + 1)) := by
    simp only [Nat.mul_add]; omega
  rw [hdist]
  have hsum_coeff : (14 + 5 * K) * W * h =
      W * h + 13 * W * h + K * W * h + 4 * K * W * h := by
    have : 14 + 5 * K = 1 + 13 + K + 4 * K := by omega
    rw [this]
    simp only [Nat.add_mul, Nat.one_mul]
  calc 2 * (L * L) * D + 2 * (L * L) * (p + u) +
        2 * (L * L) * (K * 2 ^ b * b * (N.log2 + 1))
      ≤ W * h + (L * W + 13 * W * h + K * W * h) + 4 * K * W * h :=
        Nat.add_le_add (Nat.add_le_add hterm_D hpu_le) hterm_trans
    _ = L * W + (W * h + 13 * W * h + K * W * h + 4 * K * W * h) := by omega
    _ = L * W + (14 + 5 * K) * W * h := by rw [← hsum_coeff]

/-- Unsigned A01 exact-depth asymptotic law (cleared denominators, zero slack):
for every odd `x < 2^w` with `256 ≤ w.log2`, there exists an addition-only,
positive-odd normalized, strictly left-shifted circuit of **exact** minimum
depth `rank (wt x)` and size satisfying
`2 * L^2 * a.length ≤ L * w + 24 * w * rank L`. -/
theorem exact_unsigned_asymp {x w : Nat} (odd : x % 2 = 1) (hw : x < 2 ^ w)
    (hL_big : 256 ≤ w.log2) :
    let L := w.log2
    let h := rank L
    ∃ a : Plan, AtMost x (rank (wt x)) a ∧
      2 * (L * L) * a.length ≤ L * w + 24 * w * h := by
  dsimp only
  let L := w.log2
  let h := rank L
  let b := L - 4 * h
  let D := w / (L * L)
  have h8h : 8 * h ≤ L := eight_mul_rank_le L hL_big
  have hb_pos : 0 < b := by omega
  have hD_pos : 0 < D := by
    have hL_pow : 2 ^ L ≤ w := Nat.log2_self_le (by
      intro hz; rw [hz] at hL_big; simp at hL_big)
    have hL2 : L * L ≤ 2 ^ L := by
      have hr : L ≤ 2 ^ h := rank_spec L
      have h2 : L * L ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul hr hr
      rw [← Nat.pow_add] at h2
      exact Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.div_pos (Nat.le_trans hL2 hL_pow) (Nat.mul_pos (by omega) (by omega))
  obtain ⟨a, p, u, phys, hpu, hu, hlen⟩ := exact_unsigned_odd odd hw hb_pos hD_pos
  have hu' : u ≤ 2 * 2 ^ b * ceilQuot (ceilQuot w b) D := by
    have : 2 ^ b - 1 ≤ 2 * 2 ^ b := by omega
    exact Nat.le_trans hu (Nat.mul_le_mul_right _ this)
  have hbound := exact_transpose_cost_bound (W := w) (K := 2) (p := p) (u := u)
    hL_big (by decide) hpu hu'
  have hlen' : a.length ≤ D + p + u + 2 * 2 ^ b * b * ((ceilQuot w b).log2 + 1) := by
    have : 2 ^ b - 1 ≤ 2 ^ b := Nat.sub_le _ _
    have hmul : 2 * (2 ^ b - 1) * b * ((ceilQuot w b).log2 + 1) ≤
        2 * 2 ^ b * b * ((ceilQuot w b).log2 + 1) := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul_left 2 this
    omega
  have hmul_len : 2 * (L * L) * a.length ≤
      2 * (L * L) * (D + p + u + 2 * 2 ^ b * b * ((ceilQuot w b).log2 + 1)) :=
    Nat.mul_le_mul_left _ hlen'
  exact ⟨a, phys, Nat.le_trans hmul_len hbound⟩

#print axioms eight_mul_rank_le
#print axioms exact_transpose_cost_bound
#print axioms exact_unsigned_asymp

/-- Unsigned dyadic-rational-shift DAG model: allows arbitrary nonnegative
left shifts `p` and exact right shifts `r` (with repeated parents and sharing). -/
inductive PosCircuit : Nat → Nat → Prop where
  | unit (d : Nat) : PosCircuit d 1
  | zero (d : Nat) : PosCircuit d 0
  | gate {d p r x y z : Nat} (left : PosCircuit d x) (right : PosCircuit d y)
      (eq : 2 ^ r * z = 2 ^ p * x + y) : PosCircuit (d + 1) z

/-- General unsigned rational-shift depth lower bound: any `PosCircuit d x`
has depth at least `rank (wt x)`. -/
theorem pos_circuit_depth_lower {d x : Nat} (c : PosCircuit d x) : rank (wt x) ≤ d := by
  have hwt : wt x ≤ 2 ^ d := by
    induction c with
    | unit d => rw [wt_one]; exact Nat.pow_pos (by decide)
    | zero d => rw [wt_zero]; exact Nat.zero_le _
    | @gate d p r x y z _ _ eq ihl ihr =>
      have h1 : wt z = wt (2 ^ r * z) := (wt_scale r z).symm
      have h2 := wt_add (2 ^ p * x) y
      rw [wt_scale] at h2
      rw [h1, eq, Nat.pow_succ]
      omega
  exact rank_min hwt

#print axioms pos_circuit_depth_lower

end Shift.Exact
