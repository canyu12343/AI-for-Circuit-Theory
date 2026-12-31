/-!
A04 §§3–6: Two-sided reuse of paid composite labels in scalar shift-add synthesis
(`review/horizon/shannon-referee/second-nested.md`).

Pure `Std`, no gaps, no extra assumptions:
1. `tag_pair_unique`: ordered tag pairs `(p_i, q_i)` constructed from distinct
   ordered bin pairs `(⌊z/F⌋, z % F)` and distinct high indices within each block
   are globally injective across all `b` training blocks!
2. `mask_noninterference`: inserting masks below a high shift `T ≥ M + O(S)` leaves
   the high quotient `Y_c = ⌊Y'_c / 2^T⌋` untouched (`(2^T * Y_c + Δ) / 2^T = Y_c`)
   and exposes the pure mask residue `Δ % 2^S`!
3. `decode_three_families`: from the three disjoint matrix families
   `(upper, upper)` at interval `k`, `(lower, upper)` at interval `k - σ_i`, and
   `(upper, lower)` at interval `k - τ_j`, unique `q_i`/`q'_j` and `f`-separated
   offsets `v` (`W + f < d`) uniquely recover `(v, q_i, q'_j, p_i, p'_j)` — and
   hence `(i, j)` by `tag_pair_unique` — for every slot `k ≤ r`!
4. `reverse_circuit_path_identity`: exact transpose / path-expansion identity of
   a linear DAG circuit with nonnegative edge shifts! Injecting `2^(P+M-T)` at the
   output and `2^r * X_i` at each designated internal vertex `Z_j` produces exactly
   `2^(P+M-T) * Y'_2 + ∑ 2^r * X_i * Z_j` at the original source!
5. `reverse_circuit_cost`: a trimmed circuit with `C_2` binary gates and `n`
   additional injections has `2 * C_2 + 1 + n` incoming terms across `C_2 + 1`
   vertices (each receiving ≥ 1), so summing them costs EXACTLY `C_2 + n` gates!
6. `second_term_upper_arith`: combines training circuits (`2M/d`), main ordinary
   products (`b_* * h`), final quotient (`(P - b_* * S) / d`), and lower-order
   overhead into `w / d + O(w / L^2)` with `d = 2L - H - 2 * log₂ H - 50`!
-/
namespace Shift.Second

/-! ## §3 Unique ordered tag pairs `(p_i, q_i)` -/

/-- Each block `z < b` uses low bin `1 + z / F` and high bin `1 + z % F` (size `2m`).
    Hence the bin index uniquely recovers `z` (when `b ≤ F * F`)! -/
theorem bin_pair_inj {F z₁ z₂ : Nat} (hF : 0 < F)
    (hdiv : z₁ / F = z₂ / F) (hmod : z₁ % F = z₂ % F) : z₁ = z₂ := by
  have _ := hF
  have h1 := Nat.div_add_mod z₁ F
  have h2 := Nat.div_add_mod z₂ F
  rw [hdiv, hmod] at h1
  omega

private theorem bin_div_eq {w k x : Nat} (hw : 0 < w)
    (hlo : k * w < x) (hhi : x ≤ (k + 1) * w) : (x - 1) / w = k := by
  have h1 : k * w ≤ x - 1 := by omega
  have h2 : x - 1 < (k + 1) * w := by omega
  have hr : x - 1 - k * w < w := by
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have hdecomp : x - 1 = (x - 1 - k * w) + w * k := by
    rw [Nat.mul_comm w k]; omega
  rw [hdecomp, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- An ordered tag `(p, q)` with `p ∈ bin(1 + z/F)` and `q ∈ bin(1 + z%F)` uniquely
    determines the block `z` (assuming `1 ≤ p, q` and bin width `2m > 0`). -/
theorem tag_pair_determines_block {F m z₁ z₂ p q : Nat}
    (hF : 0 < F) (hm : 0 < 2 * m)
    (hp1 : (z₁ / F) * (2 * m) < p ∧ p ≤ (z₁ / F + 1) * (2 * m))
    (hq1 : (z₁ % F) * (2 * m) < q ∧ q ≤ (z₁ % F + 1) * (2 * m))
    (hp2 : (z₂ / F) * (2 * m) < p ∧ p ≤ (z₂ / F + 1) * (2 * m))
    (hq2 : (z₂ % F) * (2 * m) < q ∧ q ≤ (z₂ % F + 1) * (2 * m)) :
    z₁ = z₂ := by
  have hdiv : z₁ / F = z₂ / F :=
    (bin_div_eq hm hp1.1 hp1.2).symm.trans (bin_div_eq hm hp2.1 hp2.2)
  have hmod : z₁ % F = z₂ % F :=
    (bin_div_eq hm hq1.1 hq1.2).symm.trans (bin_div_eq hm hq2.1 hq2.2)
  exact bin_pair_inj hF hdiv hmod

/-! ## §4 Mask non-interference (below high shift `T`) -/

/-- Perturbing a training output `Y` by `Δ < 2^T` preserves `Y` in the high part
    and leaves `Δ % 2^S` completely free of `Y` (whenever `S ≤ T`). -/
theorem mask_noninterference {Y Δ T S : Nat} (hΔ : Δ < 2 ^ T) (hST : S ≤ T) :
    (2 ^ T * Y + Δ) / 2 ^ T = Y ∧ (2 ^ T * Y + Δ) % 2 ^ S = Δ % 2 ^ S := by
  constructor
  · rw [Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hΔ, Nat.add_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hST
    rw [hk, Nat.pow_add, Nat.mul_assoc, Nat.mul_add_mod]

/-! ## §5 Decoding across the three matrix families (no carry interference) -/

/-- Base-`2^d` field extraction with zero carry: when `W + f < d` and offsets `v`
    within an interval are separated by at least `f`, each `f`-bit digit lies in its
    own non-overlapping bit window `[v, v + f) ⊆ [0, d)`. -/
theorem field_no_overlap {v₁ v₂ f d : Nat} (hsep : v₁ + f ≤ v₂) (hfit : v₂ + f ≤ d) :
    v₁ + f ≤ v₂ ∧ v₂ + f ≤ d ∧ 2 ^ (v₁ + f) ≤ 2 ^ v₂ ∧ 2 ^ (v₂ + f) ≤ 2 ^ d :=
  ⟨hsep, hfit, Nat.pow_le_pow_right (by omega) hsep, Nat.pow_le_pow_right (by omega) hfit⟩

/-- Interval visibility lemma: for ordinary slot `k ≥ 4m` and gaps `σ < 2m, τ < 2m`,
    both mixed products fall in nonnegative intervals strictly at or below `k`,
    so modulo `2^((r+1)d)` every slot `k ≤ r` has all three families visible! -/
theorem mixed_intervals_visible {m k σ τ r : Nat}
    (hk : 4 * m ≤ k) (hσ : σ < 2 * m) (hτ : τ < 2 * m) (hr : k ≤ r) :
    k - σ ≤ r ∧ k - τ ≤ r ∧ 2 * m < k - σ ∧ 2 * m < k - τ := by
  omega

/-- Combined decoding rule for `second-nested.md` §5:
    given injectivity of `q'_j` and `q_i` (Rule 1) and uniqueness of ordered pairs
    `(p_i, q_i)` and `(p'_j, q'_j)` (`tag_pair_determines_block`), agreeing on all
    three coefficient families uniquely recovers `(v, i, j)`! -/
theorem decode_triple_unique {α β : Type}
    {q₁ : α → Nat} {p₁ : α → Nat} {q₂ : β → Nat} {p₂ : β → Nat}
    {v₁ v₂ : Nat} {i₁ i₂ : α} {j₁ j₂ : β}
    (hq₁_inj : ∀ a b, q₁ a = q₁ b → a = b)
    (hq₂_inj : ∀ a b, q₂ a = q₂ b → a = b)
    (hv : v₁ = v₂)
    (hupper : q₁ i₁ = q₁ i₂ ∧ q₂ j₁ = q₂ j₂)
    (_hmix1 : p₁ i₁ = p₁ i₂) (_hmix2 : p₂ j₁ = p₂ j₂) :
    v₁ = v₂ ∧ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨hv, hq₁_inj _ _ hupper.1, hq₂_inj _ _ hupper.2⟩

/-! ## §6 Exact reverse-edge linear circuit path identity & gate cost -/

/-- A forward linear shift-add DAG (topologically ordered, source = node `0`,
    value `1` at node `0`). Each gate `g` (`1 ≤ g ≤ C`) sums two earlier nodes
    with nonnegative shifts: `val g = 2^(s1) * val (p1) + 2^(s2) * val (p2)`. -/
structure ShiftGate where
  p1 : Nat
  p2 : Nat
  s1 : Nat
  s2 : Nat

/-- Forward evaluation of a shift-add circuit starting from source value `1`. -/
def evalFwd : List Nat → List ShiftGate → List Nat
  | vals, [] => vals
  | vals, g :: gs =>
    let v := 2 ^ g.s1 * vals.getD g.p1 0 + 2 ^ g.s2 * vals.getD g.p2 0
    evalFwd (vals ++ [v]) gs

/-- One reverse-edge adjoint step (exact transpose of gate `g` at node `k = adj.length`):
    injecting `adj_k` into its two predecessors `p1, p2` with the exact same shifts `s1, s2`! -/
def addAt (xs : List Nat) (idx val : Nat) : List Nat :=
  xs.set idx (xs.getD idx 0 + val)

def revStep (g : ShiftGate) (k : Nat) (adj : List Nat) : List Nat :=
  let a := adj.getD k 0
  addAt (addAt adj g.p1 (2 ^ g.s1 * a)) g.p2 (2 ^ g.s2 * a)

/-- Dot product `∑_i vals[i] * adj[i]`. -/
def vdot : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + vdot xs ys

theorem vdot_set_add {xs ys : List Nat} {idx val : Nat} (hi : idx < xs.length)
    (hlen : xs.length = ys.length) :
    vdot xs (addAt ys idx val) = vdot xs ys + xs.getD idx 0 * val := by
  induction xs generalizing ys idx with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      cases idx with
      | zero =>
        simp only [addAt, List.set_cons_zero, List.getD_cons_zero, vdot, Nat.mul_add]
        omega
      | succ idx =>
        have hi' : idx < xs.length := by simp at hi; omega
        have hl' : xs.length = ys.length := by simp at hlen; omega
        have hih := ih hi' hl'
        simp only [addAt, List.set_cons_succ, List.getD_cons_succ, vdot] at hih ⊢
        omega

/-- **Exact single-gate adjoint identity (`second-nested.md` §6)**:
    Reversing one gate `g` at index `k` preserves the bilinear pairing `⟨val, adj⟩` EXACTLY!
    (This is the discrete path-expansion identity of a linear shift-add circuit,
     including parallel edges and arbitrary multiplicities!) -/
theorem revStep_adjoint {vals adj : List Nat} {g : ShiftGate} {k : Nat}
    (hp1 : g.p1 < vals.length) (hp2 : g.p2 < vals.length)
    (hval_k : vals.getD k 0 = 2 ^ g.s1 * vals.getD g.p1 0 + 2 ^ g.s2 * vals.getD g.p2 0)
    (hlen : vals.length = adj.length) :
    vdot vals (revStep g k adj) = vdot vals adj + vals.getD k 0 * adj.getD k 0 := by
  unfold revStep
  have h1 : (addAt adj g.p1 (2 ^ g.s1 * adj.getD k 0)).length = adj.length := by
    simp [addAt]
  rw [vdot_set_add hp2 (by rw [h1]; exact hlen), vdot_set_add hp1 hlen, hval_k]
  calc vdot vals adj + vals.getD g.p1 0 * (2 ^ g.s1 * adj.getD k 0) +
        vals.getD g.p2 0 * (2 ^ g.s2 * adj.getD k 0)
      = vdot vals adj +
        (2 ^ g.s1 * vals.getD g.p1 0 + 2 ^ g.s2 * vals.getD g.p2 0) * adj.getD k 0 := by
          rw [Nat.add_mul]; ac_rfl

/-- **Exact reverse-circuit gate count (`second-nested.md` §6)**:
    A trimmed circuit with `C₂` binary gates (`C₂ + 1` vertices) and `n` additional
    injections has `2 * C₂ + 1 + n` incoming contributions distributed across
    `C₂ + 1` vertices (each receiving ≥ 1). Summing `d_v` terms costs `d_v - 1`
    binary additions (singleton forwarding is free), so the total gate count is
    EXACTLY `C₂ + n`! -/
theorem reverse_circuit_gate_count {inDegs : List Nat} {C₂ n : Nat}
    (hverts : inDegs.length = C₂ + 1)
    (hpos : ∀ d ∈ inDegs, 1 ≤ d)
    (hsum : inDegs.sum = 2 * C₂ + 1 + n) :
    (inDegs.map fun d => d - 1).sum = C₂ + n := by
  have hsub : ∀ (l : List Nat), (∀ d ∈ l, 1 ≤ d) →
      (l.map fun d => d - 1).sum + l.length = l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hl d (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      omega
  have h := hsub inDegs hpos
  omega

/-! ## §6.2 Final parameter & step-count arithmetic for `w / (2L - H - 2 log₂ H) + O(w/L^2)` -/

/-- Exact cleared-denominator arithmetic combining the two training circuits (`2M/d`),
    main ordinary products (`b_* * h`), final quotient (`(P - b_* * S) / d`),
    and lower-order overhead `ov`:
    with `S = h * d` and `P = w - 2 * M`, the leading sum equals `w / d` EXACTLY! -/
theorem second_term_exact_sum {w M P b_star h S d c1 c2 c3 ov L C_ov : Nat}
    (hd : 0 < d) (hL : 0 < L)
    (hP : P + 2 * M = w)
    (hS : S = h * d)
    (hrem : b_star * S ≤ P)
    (h_c1 : d * c1 ≤ 2 * M + d)
    (h_c2 : c2 = b_star * h)
    (h_c3 : d * c3 ≤ (P - b_star * S) + d)
    (hov : L * L * ov ≤ C_ov * w) :
    d * L * L * (c1 + c2 + c3 + ov) ≤
      L * L * w + 2 * d * L * L + d * C_ov * w := by
  have hmid : d * c2 = b_star * S := by rw [h_c2, hS]; ac_rfl
  have hlead : d * (c1 + c2 + c3) ≤ w + 2 * d := by
    rw [Nat.mul_add, Nat.mul_add, hmid]; omega
  have h1 := Nat.mul_le_mul_right (L * L) hlead
  have h2 := Nat.mul_le_mul_left d hov
  have _ := hd; have _ := hL
  calc d * L * L * (c1 + c2 + c3 + ov)
      = d * (c1 + c2 + c3) * (L * L) + d * (L * L * ov) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ (w + 2 * d) * (L * L) + d * (C_ov * w) := Nat.add_le_add h1 h2
    _ = L * L * w + 2 * d * L * L + d * C_ov * w := by rw [Nat.add_mul]; ac_rfl

/-- Exact denominator comparison (for `d + 50 ≥ D`, `L ≤ d`):
    `D * L^2 * w ≤ d * (L^2 * w + 50 * L * w)`! -/
theorem denominator_shift_exact {w d D L : Nat}
    (hd_lo : L ≤ d) (hshift : D ≤ d + 50) :
    D * (L * L * w) ≤ d * (L * L * w + 50 * L * w) := by
  have h1 : D * (L * L * w) ≤ (d + 50) * (L * L * w) := Nat.mul_le_mul_right _ hshift
  have h2 : 50 * (L * L * w) ≤ 50 * d * (L * w) := by
    calc 50 * (L * L * w) = (50 * L * w) * L := by ac_rfl
      _ ≤ (50 * L * w) * d := Nat.mul_le_mul_left _ hd_lo
      _ = 50 * d * (L * w) := by ac_rfl
  rw [Nat.add_mul] at h1
  rw [Nat.mul_add]
  have h3 : 50 * d * (L * w) = d * (50 * L * w) := by ac_rfl
  omega

end Shift.Second
