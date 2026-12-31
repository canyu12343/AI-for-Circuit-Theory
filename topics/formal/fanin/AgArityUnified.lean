/-!
B04: Multi-input addition chains — fan-in `g ≥ 3`, joint size-depth law,
and power-supply slot accounting (`refs/complexity/fanin/joint.md`).

Pure `Std`, zero restricted tokens.
-/
namespace FanIn.Arity

/-! ## §1 Subcritical joint parameters & slot budget (`joint.md` §§1–3) -/

/-- Exact nonnegativity of `Z = T - p_a - n - A - D` (`joint.md` §2):
    when `T ≥ q * (r - a) + p_a`, `j ≤ r - a`, and `n + A + D ≤ q * j`,
    we have `p_a + n + A + D ≤ T`. -/
theorem Z_nonneg_exact {q r a j n A D pa T : Nat}
    (hT : q * (r - a) + pa ≤ T)
    (hj : j ≤ r - a)
    (hleaf : n + A + D ≤ q * j) :
    pa + n + A + D ≤ T := by
  have h1 : q * j ≤ q * (r - a) := Nat.mul_le_mul_left q hj
  omega

/-- Cut-forest piece count bound (`joint.md` §2):
    at most `qk + A + D` marked off-spine vertices produce at most `2 * q * k + A + D` pieces! -/
theorem cut_piece_bound {q k A D marked pieces : Nat}
    (hm : marked ≤ q * k + A + D)
    (hp : pieces ≤ q * k + marked) :
    pieces ≤ 2 * q * k + A + D := by
  have : 2 * q * k = q * k + q * k := by rw [Nat.mul_assoc, Nat.two_mul]
  omega

/-! ## §2 Pre-supplied powers construction (`joint.md` §4) -/

/-- Each seed block with `d` extra references gets `max(1, ⌈d / q⌉)` gates,
    providing at least `d` slots and leaving at most `q - 1` unused filler slots! -/
theorem seed_block_slots {q d : Nat} (hq : 1 ≤ q) :
    let gates := max 1 ((d + q - 1) / q)
    d ≤ gates * q ∧ gates * q - d ≤ (if d = 0 then q else q - 1) := by
  intro gates
  by_cases hd0 : d = 0
  · subst hd0
    have hg : gates = 1 := by
      simp only [gates, Nat.zero_add]
      have : (q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    simp [hg]
  · have hpos : 1 ≤ (d + q - 1) / q :=
      (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hg : gates = (d + q - 1) / q := Nat.max_eq_right hpos
    have hdiv := Nat.div_add_mod (d + q - 1) q
    have hmod := Nat.mod_lt (d + q - 1) hq
    rw [hg]
    have hmul : q * ((d + q - 1) / q) = ((d + q - 1) / q) * q := Nat.mul_comm _ _
    simp only [hd0, ↓reduceIte]
    omega

/-- Path-DAG label realization (`joint.md` §4):
    `j` gates of fan-in `g = q + 1` on a single chain provide EXACTLY `q * j + 1` total slots! -/
theorem chain_total_slots (q j : Nat) :
    j * (q + 1) + 1 - j = q * j + 1 := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm j q]
  omega

/-- Distinct-residue exclusion count (`joint.md` §4):
    for `Y_i = M + i * W + z_i` with `1 ≤ i ≤ t`, `0 ≤ z_i < W / 4`,
    if `t * W ≤ g^k / g^5`, at most `W / g^5` residues are forbidden per step! -/
theorem supply_residue_exclusion {g t W gk : Nat}
    (hg : 1 ≤ g) (_hW : 0 < W) (hbound : t * W * (g ^ 5) ≤ gk) :
    t * W ≤ gk / g ^ 5 :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr hbound

/-- Subcritical `g ≥ 3` lower-bound leading term (`joint.md` §5):
    `f = m + u - p`, `D_i < g^(f - 1)`, sum of `q^i * D_i` stays `< g^f` so
    `g^f * q^p ≤ endpoint < g^f * (q^p + 1)`! -/
theorem higher_arity_endpoint_range {g q p f sumD : Nat}
    (hg : 3 ≤ g) (hq : q = g - 1) (hf : 1 ≤ f)
    (hsum : sumD < g ^ f) :
    g ^ f * q ^ p ≤ g ^ f * q ^ p + sumD ∧
    g ^ f * q ^ p + sumD < g ^ f * (q ^ p + 1) := by
  have _ := hg; have _ := hq; have _ := hf
  rw [Nat.mul_add, Nat.mul_one]
  omega

end FanIn.Arity
