import AgExactReview
import AgExactOutput
import AgExactDyadic
import AgExactSupport

/-!
# A01 Unified Closure Entry (`AgExactClosure`)

Unified entry importing all R1 baseline modules (`AgExactReview`) and all R2
closure modules (`AgExactOutput`, `AgExactDyadic`, `AgExactSupport`), closing
every remaining gap of task A01 for ALL positive targets `0 < x < 2^w`:

1. **Free output shift covering odd and even targets (`AgExactOutput`)**:
   - `x = 2^t * u` with `u` positive odd, invariance of `wt` and `nafWt`,
     free final output shift `2^t` preserving gate count and depth.
2. **General dyadic-rational-shift lower bounds (`AgExactDyadic`)**:
   - Allows arbitrary exact dyadic rational intermediates `z / 2^k`, independent
     integer shifts `el, er : Int` on left/right parents, negative values and
     zero cancellation (signed), and free output shifts.
   - Proves `rank (wt x) ≤ d` for every `PosDyadicCircuit` / `PosDyadicDag`,
     and `rank (nafWt x) ≤ d` for every `SignedDyadicCircuit` / `SignedDyadicDag`.
3. **Per-gate disjoint aligned supports (`AgExactSupport`)**:
   - Constructs ONE refined physical plan (`UnsignedSuppPlan` / `SignedSuppPlan`)
     carrying per-gate disjoint aligned positioned supports, exact output, exact
     minimum depth (zero `+1` slack), exact cost bounds, and semantic-preserving
     forgetting (`forgetUnsignedSupp`, `forgetSignedSupp`).
4. **Unified closure theorems (`AgExactClosure`)**:
   - **All-width finite theorems** (arbitrary `w ≥ 1`, `0 < x < 2^w`, `b, D > 0`):
     `a01_unsigned_exact_finite`, `a01_signed_exact_finite`, and exact depth
     equivalences `a01_unsigned_min_depth_iff`, `a01_signed_min_depth_iff`.
   - **Explicit-threshold asymptotic cost theorems** (`L = W.log2 ≥ 256`,
     `W = w` for unsigned, `W = w + 1` for signed):
     `a01_unsigned_exact_asymp` (`2 * L^2 * a.length ≤ L * w + 24 * w * rank L`),
     `a01_signed_exact_asymp` (`2 * L^2 * a.length ≤ L * W + 34 * W * rank L`),
     and `a01_signed_exact_asymp_in_w` (`2 * L^2 * a.length ≤ L * w + 35 * w * rank L`).

No `Mathlib` import is used. Everything runs on Lean 4.36.0 `Std` only.
-/
namespace Shift.Exact

open Shift.Positive

/-! ## 1. All-width finite unified theorems (arbitrary `w`, `0 < x < 2^w`, `b, D > 0`) -/

/-- Unified unsigned finite theorem (all bit widths `w`, all `0 < x < 2^w`, all `b, D > 0`):
for the SAME support-annotated physical plan `a` (and its forgotten `Shift.Positive.Plan`),
establishes:
- exact output `x = 2^t * u` with free final shift `2^t`,
- exact minimum depth `rank (wt x)` (zero `+1` slack),
- per-gate disjoint aligned supports at every gate in `a` and `Nodup` output support evaluating to `x`,
- exact finite gate-count bound `a.length ≤ D + p + u + 2 * (2^b - 1) * b * (N.log2 + 1)`,
- projection into `PosDyadicCircuit (rank (wt x)) (DyadicNat.ofNat x)`,
- universal lower bound `rank (wt x) ≤ d` against every competing `PosDyadicCircuit` and `PosDyadicDag`. -/
theorem a01_unsigned_exact_finite {x w b D : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let N := ceilQuot w b
    (∃ (a : UnsignedSuppPlan) (t : Nat) (supp : List Nat) (p u : Nat),
      UnsignedSuppOutput x (rank (wt x)) a t supp ∧
      UnsignedOutput x (rank (wt x)) (forgetUnsignedSupp a) t ∧
      PosDyadicCircuit (rank (wt x)) (DyadicNat.ofNat x) ∧
      (∀ row ∈ a, ∃ suppLo suppHi : List Nat,
        suppLo.Nodup ∧ suppHi.Nodup ∧
        evalBits suppLo = row.gate.low ∧
        evalBits suppHi = row.gate.high ∧
        (∀ e ∈ suppLo, e ∉ shiftBits row.gate.shift suppHi) ∧
        row.supp = suppLo ++ shiftBits row.gate.shift suppHi) ∧
      supp.Nodup ∧ evalBits supp = x ∧
      2 * p + u ≤ N ∧
      u ≤ (2 ^ b - 1) * ceilQuot N D ∧
      a.length ≤ D + p + u + 2 * (2 ^ b - 1) * b * (N.log2 + 1)) ∧
    (∀ d, PosDyadicCircuit d (DyadicNat.ofNat x) → rank (wt x) ≤ d) ∧
    (∀ dag : PosDyadicDag, dag.Valid → DyadicNat.Eq dag.eval (DyadicNat.ofNat x) →
      rank (wt x) ≤ dag.depth) := by
  dsimp only
  refine ⟨?_, fun _ c => pos_dyadic_nat_depth_lower c, fun _ hv he => PosDyadicDag.depth_lower hv he⟩
  obtain ⟨a, t, supp, p, u, hout, hpu, hu, hlen⟩ := exact_unsigned_supp_all hx hw hb hD
  have hfor := hout.forget
  have hdy := hout.to_posDyadic
  have hev := hout.eval
  refine ⟨a, t, supp, p, u, hout, hfor, hdy, ?_, hev.1, hev.2, hpu, hu, hlen⟩
  obtain ⟨_, _, _, _, hat⟩ := hout
  exact hat.1.all_gates_disjoint

/-- Unified signed NAF finite theorem (all bit widths `w`, all `0 < x < 2^w`, all `b, D > 0`):
with `W = w + 1`, `N = ceilQuot W b`, for the SAME support-annotated signed physical
plan `a` (and its forgotten `SignedPlan`), establishes:
- exact output `x = 2^t * u` with free final shift `2^t` and all stored/aligned odd magnitudes `< 2^W`,
- exact minimum depth `rank (nafWt x)` (zero `+1` slack),
- per-gate disjoint aligned signed supports at every gate in `a` and `Nodup`-exponent output support
  evaluating to `(x : Int)`,
- exact finite gate-count bound `a.length ≤ D + p + u + 4 * 2^b * b * (N.log2 + 1)`,
- projection into `SignedDyadicCircuit (rank (nafWt x)) (DyadicInt.ofNat x)`,
- universal lower bound `rank (nafWt x) ≤ d` against every competing `SignedDyadicCircuit`
  and `SignedDyadicDag` (allowing arbitrary signed dyadic intermediates, negative values,
  zero cancellation, independent integer shifts, and free output shifts). -/
theorem a01_signed_exact_finite {x w b D : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let W := w + 1
    let N := ceilQuot W b
    (∃ (a : SignedSuppPlan) (t : Nat) (supp : List SDigit) (p u : Nat),
      SignedSuppOutput (2 ^ W) (rank (nafWt x)) x a t supp ∧
      SignedOutput (2 ^ W) (rank (nafWt x)) x (forgetSignedSupp a) t ∧
      SignedDyadicCircuit (rank (nafWt x)) (DyadicInt.ofNat x) ∧
      (∀ row ∈ a, ∃ suppLo suppHi : List SDigit,
        (suppLo.map Prod.fst).Nodup ∧ (suppHi.map Prod.fst).Nodup ∧
        evalNAF suppLo = (row.gate.low : Int) ∧
        evalNAF suppHi = (row.gate.high : Int) ∧
        (∀ e ∈ suppLo.map Prod.fst, e ∉ (shiftNAF row.gate.shift suppHi).map Prod.fst) ∧
        row.supp = flipNAF row.gate.orientLo suppLo ++
          shiftNAF row.gate.shift (flipNAF row.gate.orientHi suppHi)) ∧
      (supp.map Prod.fst).Nodup ∧ evalNAF supp = (x : Int) ∧
      2 * p + u ≤ N ∧
      u ≤ 2 * 2 ^ b * ceilQuot N D ∧
      a.length ≤ D + p + u + 4 * 2 ^ b * b * (N.log2 + 1)) ∧
    (∀ d, SignedDyadicCircuit d (DyadicInt.ofNat x) → rank (nafWt x) ≤ d) ∧
    (∀ dag : SignedDyadicDag, dag.Valid → DyadicInt.Eq dag.eval (DyadicInt.ofNat x) →
      rank (nafWt x) ≤ dag.depth) := by
  dsimp only
  refine ⟨?_, fun _ c => signed_dyadic_nat_depth_lower c,
    fun _ hv he => by simpa [DyadicInt.ofNat, DyadicInt.ofInt] using SignedDyadicDag.depth_lower hv he⟩
  obtain ⟨a, t, supp, p, u, hout, hpu, hu, hlen⟩ := exact_signed_supp_all hx hw hb hD
  have hfor := hout.forget
  have hdy := hout.to_signedDyadic
  have hev := hout.eval
  refine ⟨a, t, supp, p, u, hout, hfor, hdy, ?_, hev.1, hev.2, hpu, hu, hlen⟩
  obtain ⟨_, _, _, _, hat⟩ := hout
  exact hat.1.all_gates_disjoint

/-- Exact depth characterization for unsigned dyadic-shift circuits (every positive `x`):
`x` is realizable at depth `d` iff `rank (wt x) ≤ d`. -/
theorem a01_unsigned_min_depth_iff {x : Nat} (hx : 0 < x) (d : Nat) :
    PosDyadicCircuit d (DyadicNat.ofNat x) ↔ rank (wt x) ≤ d := by
  constructor
  · exact pos_dyadic_nat_depth_lower
  · intro hle
    have hw : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
    obtain ⟨_, _, _, _, _, hout, _, _, _⟩ :=
      exact_unsigned_supp_all hx hw (by decide : 0 < 1) (by decide : 0 < 1)
    exact hout.to_posDyadic.weaken hle

/-- Exact depth characterization for signed dyadic-shift circuits (every positive `x`):
`x` is realizable at depth `d` iff `rank (nafWt x) ≤ d`. -/
theorem a01_signed_min_depth_iff {x : Nat} (hx : 0 < x) (d : Nat) :
    SignedDyadicCircuit d (DyadicInt.ofNat x) ↔ rank (nafWt x) ≤ d := by
  constructor
  · exact signed_dyadic_nat_depth_lower
  · intro hle
    have hw : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
    obtain ⟨_, _, _, _, _, hout, _, _, _⟩ :=
      exact_signed_supp_all hx hw (by decide : 0 < 1) (by decide : 0 < 1)
    exact hout.to_signedDyadic.weaken hle

/-! ## 2. Explicit-threshold unified asymptotic cost theorems (`256 ≤ L`) -/

/-- Unified unsigned minimum-depth + explicit asymptotic cost theorem:
for every `0 < x < 2^w` with `L = w.log2 ≥ 256` and `h = rank L`, ONE single
per-gate disjoint-support physical plan `a` achieves:
- exact output `x = 2^t * u` (free output shift `2^t`),
- exact minimum depth `rank (wt x)` (zero `+1` slack),
- cleared-denominator cost bound `2 * L^2 * a.length ≤ L * w + 24 * w * h`
  (equivalently `a.length ≤ w / (2 * L) + 12 * w * h / L^2`),
- universal lower bound `rank (wt x) ≤ d` against every `PosDyadicCircuit` / `PosDyadicDag`. -/
theorem a01_unsigned_exact_asymp {x w : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hL_big : 256 ≤ w.log2) :
    let L := w.log2
    let h := rank L
    (∃ (a : UnsignedSuppPlan) (t : Nat) (supp : List Nat),
      UnsignedSuppOutput x (rank (wt x)) a t supp ∧
      UnsignedOutput x (rank (wt x)) (forgetUnsignedSupp a) t ∧
      PosDyadicCircuit (rank (wt x)) (DyadicNat.ofNat x) ∧
      2 * (L * L) * a.length ≤ L * w + 24 * w * h) ∧
    (∀ d, PosDyadicCircuit d (DyadicNat.ofNat x) → rank (wt x) ≤ d) ∧
    (∀ dag : PosDyadicDag, dag.Valid → DyadicNat.Eq dag.eval (DyadicNat.ofNat x) →
      rank (wt x) ≤ dag.depth) := by
  dsimp only
  refine ⟨?_, fun _ c => pos_dyadic_nat_depth_lower c, fun _ hv he => PosDyadicDag.depth_lower hv he⟩
  obtain ⟨a, t, supp, hout, hcost⟩ := exact_unsigned_supp_asymp hx hw hL_big
  exact ⟨a, t, supp, hout, hout.forget, hout.to_posDyadic, hcost⟩

/-- Unified signed NAF minimum-depth + explicit asymptotic cost theorem:
for every `0 < x < 2^w` with `W = w + 1`, `L = W.log2 ≥ 256`, `h = rank L`, ONE
single per-gate disjoint-support signed physical plan `a` achieves:
- exact output `x = 2^t * u` (free output shift `2^t`, magnitudes `< 2^W`),
- exact minimum depth `rank (nafWt x)` (zero `+1` slack),
- cleared-denominator cost bound `2 * L^2 * a.length ≤ L * W + 34 * W * h`
  (equivalently `a.length ≤ W / (2 * L) + 17 * W * h / L^2`),
- universal lower bound `rank (nafWt x) ≤ d` against every `SignedDyadicCircuit` / `SignedDyadicDag`. -/
theorem a01_signed_exact_asymp {x w : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hL_big : 256 ≤ (w + 1).log2) :
    let W := w + 1
    let L := W.log2
    let h := rank L
    (∃ (a : SignedSuppPlan) (t : Nat) (supp : List SDigit),
      SignedSuppOutput (2 ^ W) (rank (nafWt x)) x a t supp ∧
      SignedOutput (2 ^ W) (rank (nafWt x)) x (forgetSignedSupp a) t ∧
      SignedDyadicCircuit (rank (nafWt x)) (DyadicInt.ofNat x) ∧
      2 * (L * L) * a.length ≤ L * W + 34 * W * h) ∧
    (∀ d, SignedDyadicCircuit d (DyadicInt.ofNat x) → rank (nafWt x) ≤ d) ∧
    (∀ dag : SignedDyadicDag, dag.Valid → DyadicInt.Eq dag.eval (DyadicInt.ofNat x) →
      rank (nafWt x) ≤ dag.depth) := by
  dsimp only
  refine ⟨?_, fun _ c => signed_dyadic_nat_depth_lower c,
    fun _ hv he => by simpa [DyadicInt.ofNat, DyadicInt.ofInt] using SignedDyadicDag.depth_lower hv he⟩
  obtain ⟨a, t, supp, hout, hcost⟩ := exact_signed_supp_asymp hx hw hL_big
  exact ⟨a, t, supp, hout, hout.forget, hout.to_signedDyadic, hcost⟩

/-- Explicit conversion of the signed `W = w + 1` bound directly into `w`:
when `256 ≤ (w + 1).log2`, `L * (w + 1) + 34 * (w + 1) * h ≤ L * w + 35 * w * h`,
so `2 * L^2 * a.length ≤ L * w + 35 * w * rank L` with `L = (w + 1).log2`. -/
theorem a01_signed_exact_asymp_in_w {x w : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hL_big : 256 ≤ (w + 1).log2) :
    let W := w + 1
    let L := W.log2
    let h := rank L
    (∃ (a : SignedSuppPlan) (t : Nat) (supp : List SDigit),
      SignedSuppOutput (2 ^ W) (rank (nafWt x)) x a t supp ∧
      SignedOutput (2 ^ W) (rank (nafWt x)) x (forgetSignedSupp a) t ∧
      SignedDyadicCircuit (rank (nafWt x)) (DyadicInt.ofNat x) ∧
      2 * (L * L) * a.length ≤ L * w + 35 * w * h) ∧
    (∀ d, SignedDyadicCircuit d (DyadicInt.ofNat x) → rank (nafWt x) ≤ d) ∧
    (∀ dag : SignedDyadicDag, dag.Valid → DyadicInt.Eq dag.eval (DyadicInt.ofNat x) →
      rank (nafWt x) ≤ dag.depth) := by
  dsimp only
  let W := w + 1
  let L := W.log2
  let h := rank L
  obtain ⟨⟨a, t, supp, hout, hfor, hdy, hcost⟩, hlow1, hlow2⟩ :=
    a01_signed_exact_asymp hx hw hL_big
  have h8h : 8 * h ≤ L := eight_mul_rank_le L hL_big
  have hh_pos : 1 ≤ h := by
    have hr : L ≤ 2 ^ h := rank_spec L
    cases h_eq : h with
    | zero => rw [h_eq, Nat.pow_zero] at hr; change 256 ≤ L at hL_big; omega
    | succ _ => omega
  have hL_pow : 2 ^ L ≤ W := Nat.log2_self_le (by omega)
  have hL2_le_W : L * L ≤ W := by
    have hr : L ≤ 2 ^ h := rank_spec L
    have h2 : L * L ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul hr hr
    rw [← Nat.pow_add] at h2
    exact Nat.le_trans h2 (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hL_pow)
  have h6L_le_w : 6 * L ≤ w := by
    have h1 : 256 * L ≤ L * L := Nat.mul_le_mul_right L hL_big
    omega
  have hwh_ge : L + 34 * h ≤ w * h := by
    have h1 : L + 34 * h ≤ 6 * L := by omega
    have h2 : w ≤ w * h := Nat.le_mul_of_pos_right w hh_pos
    omega
  have hconv : L * W + 34 * W * h ≤ L * w + 35 * w * h := by
    have e1 : L * W = L * w + L := by dsimp only [W]; rw [Nat.mul_succ]
    have e2 : 34 * W * h = 34 * w * h + 34 * h := by
      dsimp only [W]
      calc 34 * (w + 1) * h = (34 * w + 34) * h := by rw [Nat.mul_succ]
        _ = 34 * w * h + 34 * h := Nat.add_mul _ _ _
    have e3 : 35 * w * h = 34 * w * h + w * h := by
      have : 35 * w = 34 * w + w := by omega
      rw [this, Nat.add_mul]
    rw [e1, e2, e3]
    omega
  exact ⟨⟨a, t, supp, hout, hfor, hdy, Nat.le_trans hcost hconv⟩, hlow1, hlow2⟩

/-! ## 3. Complete axioms audit for all R2 closure theorems -/

-- AgExactOutput
#print axioms oddDecomp_eq
#print axioms oddDecomp_unique
#print axioms wt_mul_pow2
#print axioms nafWt_mul_pow2
#print axioms exact_unsigned_all
#print axioms exact_unsigned_tight_all
#print axioms exact_unsigned_asymp_all
#print axioms exact_signed_all
#print axioms exact_signed_tight_all
#print axioms exact_signed_asymp_all
#print axioms example_one
#print axioms example_two
#print axioms example_pow2
#print axioms example_top_odd_15
#print axioms example_naf_overflow_even_30
#print axioms example_naf_overflow_general

-- AgExactDyadic
#print axioms PosDyadicDag.to_circuit
#print axioms PosDyadicDag.depth_lower
#print axioms UnsignedOutput.to_posDyadic
#print axioms PosDyadicCircuit.clear_denom
#print axioms PosDyadicCircuit.to_pos_terms
#print axioms pos_dyadic_depth_lower
#print axioms pos_dyadic_nat_depth_lower
#print axioms SignedDyadicDag.to_circuit
#print axioms SignedDyadicDag.depth_lower
#print axioms PosDyadicCircuit.to_signedDyadic
#print axioms SignedOutput.to_signedDyadic
#print axioms SignedDyadicCircuit.clear_denom
#print axioms SignedDyadicCircuit.to_signed_weight
#print axioms signed_dyadic_depth_lower
#print axioms signed_dyadic_int_depth_lower
#print axioms signed_dyadic_nat_depth_lower
#print axioms example_seven_no_subtraction_shortcut
#print axioms example_signed_negative_and_zero_cancel

-- AgExactSupport
#print axioms UnsignedSuppTimed.forget
#print axioms UnsignedSuppTimed.sound
#print axioms UnsignedSuppTimed.all_gates_disjoint
#print axioms UnsignedSuppOutput.forget
#print axioms UnsignedSuppOutput.eval
#print axioms UnsignedSuppOutput.to_posDyadic
#print axioms exact_unsigned_supp_odd
#print axioms exact_unsigned_supp_all
#print axioms exact_unsigned_supp_asymp
#print axioms SignedGate.eval_orient
#print axioms SignedGate.xor_outNeg_orient
#print axioms SignedSuppTimed.forget
#print axioms SignedSuppTimed.sound
#print axioms SignedSuppTimed.all_gates_disjoint
#print axioms SignedSuppOutput.forget
#print axioms SignedSuppOutput.eval
#print axioms SignedSuppOutput.to_signedDyadic
#print axioms embed_supp_timed
#print axioms exact_signed_supp_odd
#print axioms exact_signed_supp_all
#print axioms exact_signed_supp_asymp

-- AgExactClosure
#print axioms a01_unsigned_exact_finite
#print axioms a01_signed_exact_finite
#print axioms a01_unsigned_min_depth_iff
#print axioms a01_signed_min_depth_iff
#print axioms a01_unsigned_exact_asymp
#print axioms a01_signed_exact_asymp
#print axioms a01_signed_exact_asymp_in_w

end Shift.Exact
