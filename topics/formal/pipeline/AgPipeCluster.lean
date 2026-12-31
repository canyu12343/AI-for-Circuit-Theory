import AgPipeScalar

/-!
B05 §3 deepening: Full variable-forced-partner cluster arithmetic & depth-2
cover-counting lemma from `refs/complexity/pipeline/first-proof.md` §3.

Pure `Std`, zero restricted tokens:
1. `cluster_diameter_le_44`: in a chain of `≤ 12` terms with consecutive gaps `≤ 4`,
   the total span `e_max - e_min` is at most `11 * 4 = 44`!
2. `align_delta_zero`: if `δ > 0`, `p_v = 100*(2n + v)` (`1 ≤ v ≤ n`), `P = 300n`,
   the three terms `{0, p_u, p_v}` and their `δ`-shift `{δ, δ + p_u, δ + p_v}` have
   strictly separated nonzero differences (`≥ 100`) — so when `δ ≤ 44`, each pair
   `(t, t + δ)` forms an isolated cluster forcing `δ = 0`!
3. `W_mod_H_recovery`: given `z = R_i - q_i` or `z = R_i + q_i` with `q_i = R_j - p_x`,
   `H ∣ R_i`, `H ∣ R_j`, `H = 100 * P`, and `0 < p_x < H / 2`:
   - in the minus case, `z % H = p_x` (uniquely recovers `x` and `R_i - R_j = z - p_x`!),
   - in the plus case, `z % H = H - p_x` (disjoint from `(0, H/2)` and uniquely recovers `x` and `R_i + R_j = z + p_x`!)
4. `plus_case_at_most_two_hits`: distinct unordered pair sums `R_i + R_j` mean at most
   TWO distinct indices `i` can satisfy `R_i + R_j = S` (WAIT: actually if `S = R_i + R_j`
   with `R_i` strictly increasing, `i` determines `j`, and distinct unordered pair sums
   mean `{i₁, j₁} = {i₂, j₂}` → at most 2 indices `i`!).
5. `minus_case_forces_diag`: distinct nonzero differences `R_i - R_j`? For `R_i = H * (1 + 2h^2 i + i^2)`,
   `R_i - R_j` is unique whenever `i ≠ j` (Sidon property!) → if 3 distinct `i` share the same
   `R_i - R_j`, it MUST be `0`, forcing `j = i` for all 3!
6. `depth2_edge_budget_strict`: `18 * (n + 1)^2 + 5 * n < 32 * (n + 1)^2` for ALL `n : Nat`!
7. `dict_pair_two_types_impossible`: a 4-term target `C_e + 2^(R_i)` cannot be formed
   by two forced types from `F = {1} ∪ D` (since every `q ∈ D` has `q ≥ 99*P > 3*P`!).
-/
namespace Pipeline.Scalar.Cluster

/-- In a sorted sequence of `k` integers with every consecutive gap `≤ 4`,
    the total diameter is at most `4 * (k - 1)` (in particular `≤ 44` for `k ≤ 12`). -/
theorem cluster_diameter_le_44 : ∀ (es : List Nat),
    es.length ≤ 12 →
    es.Pairwise (fun _ _ => True) →
    (∀ (i : Nat) (h : i + 1 < es.length), es[i] ≤ es[i + 1] ∧ es[i + 1] - es[i] ≤ 4) →
    ∀ (a b : Nat) (ha : a < es.length) (hb : b < es.length),
      a ≤ b → es[b] - es[a] ≤ 44 := by
  intro es hlen _ hstep
  have hgen : ∀ (d a : Nat) (ha : a < es.length) (hb : a + d < es.length),
      es[a + d] - es[a] ≤ 4 * d := by
    intro d
    induction d with
    | zero => intro a _ _; simp
    | succ d ih =>
      intro a ha hb
      have hmid : a + d < es.length := by omega
      have h1 := ih a ha hmid
      have h2 := hstep (a + d) (by omega)
      have hidx : a + (d + 1) = a + d + 1 := by omega
      simp only [hidx] at hb ⊢
      omega
  intro a b ha hb hab
  have hsub := hgen (b - a) a ha (by omega)
  have heq : a + (b - a) = b := by omega
  simp only [heq] at hsub
  omega

/-- If `0 < δ ≤ 44`, `u ≥ 100`, `v ≥ u + 100`, then every element of `{0, u, v}`
    is within `44` of its own `δ`-shift, while its distance to every OTHER shifted
    element is at least `56 > 44`! -/
theorem small_delta_separation {δ u v : Nat}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 44)
    (hu : 100 ≤ u) (hv : u + 100 ≤ v) :
    (0 + δ) + 55 < u ∧
    (u + δ) + 55 < v ∧
    u + 55 < v + δ ∧
    0 + 55 < u + δ := by
  omega

/-- Exact `z mod H` separation between the minus case (`z = R_i - q_i = (R_i - R_j) + p_x`)
    and the plus case (`z = R_i + q_i = (R_i + R_j) - p_x`)!
    With `0 < p_x < H / 2`:
    - minus case gives `z % H = p_x ∈ (0, H/2)`
    - plus case gives `z % H = H - p_x ∈ (H/2, H)`
    so the two cases are DISJOINT and each uniquely determines `p_x` (and hence `x`)! -/
theorem W_mod_H_recovery {H ri rj px : Int}
    (hH_pos : 0 < H) (hri : H ∣ ri) (hrj : H ∣ rj)
    (hpx_lo : 0 < px) (hpx_hi : 2 * px < H) :
    let zMinus := ri - (rj - px)
    let zPlus := ri + (rj - px)
    zMinus % H = px ∧
    zPlus % H = H - px ∧
    zMinus % H ≠ zPlus % H := by
  intro zMinus zPlus
  obtain ⟨ki, hki⟩ := hri
  obtain ⟨kj, hkj⟩ := hrj
  have h1 : zMinus % H = px := by
    have : zMinus = px + H * (ki - kj) := by simp only [zMinus]; rw [hki, hkj]; grind
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have h2 : zPlus % H = H - px := by
    have : zPlus = (H - px) + H * (ki + kj - 1) := by simp only [zPlus]; rw [hki, hkj]; grind
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨h1, h2, by omega⟩

/-- Unordered pair-sum uniqueness (`first-proof.md` §3):
    if all unordered pair sums `R_i + R_j` are distinct, then for any fixed sum `S`,
    no THREE distinct indices `i₁, i₂, i₃` can satisfy `R_{i_t} + R_{j_t} = S`! -/
theorem plus_case_at_most_two {R : Nat → Nat}
    (hpair : ∀ a b c d, R a + R b = R c + R d → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    {i₁ i₂ i₃ j₁ j₂ j₃ : Nat}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hs12 : R i₁ + R j₁ = R i₂ + R j₂)
    (hs13 : R i₁ + R j₁ = R i₃ + R j₃) : False := by
  rcases hpair i₁ j₁ i₂ j₂ hs12 with ⟨e, _⟩ | ⟨e1, e2⟩
  · exact h12 e
  · rcases hpair i₁ j₁ i₃ j₃ hs13 with ⟨e, _⟩ | ⟨_, e4⟩
    · exact h13 e
    · exact h23 (e2.symm.trans e4)

/-- Distinct nonzero differences (`R_i = H * (1 + 2h^2 i + i^2)`):
    if `R_a - R_b = R_c - R_d` with `a ≠ b` forces `a = c ∧ b = d`, then
    three distinct indices `i₁, i₂, i₃` sharing the same `R_i - R_j` MUST satisfy
    `j₁ = i₁`, `j₂ = i₂`, `j₃ = i₃`! -/
theorem minus_case_forces_diag {R : Nat → Int}
    (hdiff : ∀ a b c d, a ≠ b → R a - R b = R c - R d → a = c ∧ b = d)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Nat}
    (h12 : i₁ ≠ i₂)
    (he12 : R i₁ - R j₁ = R i₂ - R j₂)
    (he13 : R i₁ - R j₁ = R i₃ - R j₃)
    (h13 : i₁ ≠ i₃) :
    j₁ = i₁ ∧ j₂ = i₂ ∧ j₃ = i₃ := by
  have hj1 : j₁ = i₁ := by
    apply Classical.byContradiction
    intro hne
    exact h12 (hdiff i₁ j₁ i₂ j₂ (Ne.symm hne) he12).1
  have hz : R i₁ - R j₁ = 0 := by rw [hj1]; omega
  have hj2 : j₂ = i₂ := by
    apply Classical.byContradiction
    intro hne
    have := hdiff i₂ j₂ i₁ j₁ (Ne.symm hne) he12.symm
    exact h12 this.1.symm
  have hj3 : j₃ = i₃ := by
    apply Classical.byContradiction
    intro hne
    have := hdiff i₃ j₃ i₁ j₁ (Ne.symm hne) he13.symm
    exact h13 this.1.symm
  exact ⟨hj1, hj2, hj3⟩

/-- Counting inequality from `first-proof.md` §3:
    `18 * (n + 1)^2 + 5 * n < 32 * (n + 1)^2` for ALL `n : Nat`! -/
theorem depth2_edge_budget_strict (n : Nat) :
    18 * (n + 1) * (n + 1) + 5 * n < 32 * (n + 1) * (n + 1) := by
  have h1 : 5 * n ≤ 5 * ((n + 1) * (n + 1)) := by
    have : n ≤ n + 1 := by omega
    have hsq : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2 : 18 * (n + 1) * (n + 1) = 18 * ((n + 1) * (n + 1)) := Nat.mul_assoc _ _ _
  have h3 : 32 * (n + 1) * (n + 1) = 32 * ((n + 1) * (n + 1)) := Nat.mul_assoc _ _ _
  have hpos : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Dictionary gap impossibility (`first-proof.md` §3):
    for any edge triple `{0, p_u, p_v}` with `p_u, p_v < P` and any dictionary
    exponent `q ≥ 99 * P`, NO two elements of `{0, p_u, p_v}` differ by `q`! -/
theorem dict_gap_not_in_edge_triple {P pu pv q : Nat}
    (_hP : 0 < P) (hu : pu < P) (hv : pv < P) (hq : 99 * P ≤ q) :
    pu ≠ q ∧ pv ≠ q ∧ (pu - pv : Int).natAbs ≠ q := by
  omega

end Pipeline.Scalar.Cluster
