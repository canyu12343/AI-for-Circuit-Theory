import AgExactAsymp
import AgExactSignedMain

/-!
# A01 Free Output Shift and Arbitrary Positive Targets (`AgExactOutput`)

For any positive natural number `0 < x < 2^w`, this module factors `x = 2^t * u`
with `u` positive odd (`u ≤ x < 2^w`), proves invariance of both binary weight
`wt` and minimum signed (NAF) weight `nafWt` under power-of-two scaling, and
introduces explicit free final-edge shift output predicates `UnsignedOutput` and
`SignedOutput` whose output value is `x = 2^t * u` with identical gate count and
depth as the odd core `u`.

All R1 odd-target theorems (`exact_unsigned_odd`, `exact_unsigned_tight`,
`exact_unsigned_asymp`, `exact_signed_odd`, `exact_signed_tight`,
`exact_signed_asymp`) are lifted to every `0 < x < 2^w` (both odd and even),
preserving the quantified parameters `b, D > 0` and exact gate-count bounds.
Concrete checkable examples cover `x = 1`, `x = 2`, pure powers `2^k`, top-end
odd targets `2^w - 1`, and NAF one-bit overflow (both odd `15` and even `30`).

No `Mathlib` import is used. Everything runs on Lean 4.36.0 `Std` only.
-/
namespace Shift.Exact

open Shift.Positive

/-! ## 1. Odd-part decomposition `x = 2^t * u` -/

/-- The 2-adic valuation (exponent of 2) of a natural number (`0` for `x = 0`). -/
def oddExp (x : Nat) : Nat :=
  if x = 0 ∨ x % 2 = 1 then 0 else oddExp (x / 2) + 1
termination_by x
decreasing_by omega

/-- The odd part of a natural number (`0` for `x = 0`). -/
def oddPart (x : Nat) : Nat :=
  if x = 0 ∨ x % 2 = 1 then x else oddPart (x / 2)
termination_by x
decreasing_by omega

theorem oddDecomp_eq (x : Nat) : x = 2 ^ oddExp x * oddPart x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [oddExp, oddPart]
    by_cases h : x = 0 ∨ x % 2 = 1
    · simp [h]
    · simp only [h, ite_false]
      have hx : x / 2 < x := by omega
      have hrec := ih (x / 2) hx
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ oddExp (x / 2)) 2, Nat.mul_assoc]
      omega

theorem oddPart_odd {x : Nat} (hx : 0 < x) : oddPart x % 2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [oddPart]
    by_cases h : x = 0 ∨ x % 2 = 1
    · simp only [h, ite_true]
      omega
    · simp only [h, ite_false]
      exact ih (x / 2) (by omega) (by omega)

theorem oddPart_pos {x : Nat} (hx : 0 < x) : 0 < oddPart x := by
  have := oddPart_odd hx
  omega

theorem oddPart_le (x : Nat) : oddPart x ≤ x := by
  have h := oddDecomp_eq x
  have hpow : 1 ≤ 2 ^ oddExp x := Nat.pow_pos (by decide)
  have hle : oddPart x ≤ 2 ^ oddExp x * oddPart x := Nat.le_mul_of_pos_left _ hpow
  omega

theorem oddPart_lt_pow {x w : Nat} (hw : x < 2 ^ w) : oddPart x < 2 ^ w :=
  Nat.lt_of_le_of_lt (oddPart_le x) hw

theorem oddDecomp_unique {t1 t2 u1 u2 : Nat}
    (h1 : u1 % 2 = 1) (h2 : u2 % 2 = 1)
    (heq : 2 ^ t1 * u1 = 2 ^ t2 * u2) : t1 = t2 ∧ u1 = u2 := by
  induction t1 generalizing t2 with
  | zero =>
    cases t2 with
    | zero => simpa using heq
    | succ t2 =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ t2) 2, Nat.mul_assoc] at heq
      omega
  | succ t1 ih =>
    cases t2 with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ t1) 2, Nat.mul_assoc] at heq
      omega
    | succ t2 =>
      rw [Nat.pow_succ, Nat.pow_succ] at heq
      have hmul : 2 * (2 ^ t1 * u1) = 2 * (2 ^ t2 * u2) := by
        have e1 : 2 ^ t1 * 2 * u1 = 2 * (2 ^ t1 * u1) := by ac_rfl
        have e2 : 2 ^ t2 * 2 * u2 = 2 * (2 ^ t2 * u2) := by ac_rfl
        omega
      have ⟨ht, hu⟩ := ih (by omega : 2 ^ t1 * u1 = 2 ^ t2 * u2)
      exact ⟨by omega, hu⟩

theorem oddDecomp_exists {x : Nat} (hx : 0 < x) :
    ∃ t u : Nat, u % 2 = 1 ∧ 0 < u ∧ u ≤ x ∧ x = 2 ^ t * u :=
  ⟨oddExp x, oddPart x, oddPart_odd hx, oddPart_pos hx, oddPart_le x, oddDecomp_eq x⟩

/-! ## 2. Weight invariance under power-of-two scaling -/

/-- Ordinary binary weight is invariant under multiplication by `2^t`. -/
theorem wt_mul_pow2 (t u : Nat) : wt (2 ^ t * u) = wt u :=
  wt_scale t u

theorem wt_oddPart (x : Nat) : wt (oddPart x) = wt x := by
  calc wt (oddPart x) = wt (2 ^ oddExp x * oddPart x) := (wt_mul_pow2 _ _).symm
    _ = wt x := congrArg wt (oddDecomp_eq x).symm

/-- Public NAF weight scaling invariance: `nafWt (2^t * u) = nafWt u`. -/
theorem nafWt_mul_pow2 (t u : Nat) : nafWt (2 ^ t * u) = nafWt u := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc, nafWt_even, ih]

theorem nafWt_oddPart (x : Nat) : nafWt (oddPart x) = nafWt x := by
  calc nafWt (oddPart x) = nafWt (2 ^ oddExp x * oddPart x) := (nafWt_mul_pow2 _ _).symm
    _ = nafWt x := congrArg nafWt (oddDecomp_eq x).symm

/-! ## 3. Free final-edge output shift semantics -/

/-- Unsigned physical plan `a` of depth `≤ D` producing exact output `x = 2^t * u`
via a free final output shift `2^t` applied to its positive odd core `u`.
Gate count `a.length` and depth `D` are identical to the odd core `u`. -/
def UnsignedOutput (x D : Nat) (a : Plan) (t : Nat) : Prop :=
  ∃ u : Nat, x = 2 ^ t * u ∧ AtMost u D a

/-- Existential free-output-shift unsigned realization of `x` at depth `≤ D`. -/
def UnsignedAtMost (x D : Nat) (a : Plan) : Prop :=
  ∃ t : Nat, UnsignedOutput x D a t

theorem UnsignedOutput.of_odd {x D : Nat} {a : Plan} (h : AtMost x D a) :
    UnsignedOutput x D a 0 :=
  ⟨x, by simp, h⟩

theorem UnsignedOutput.odd_shift_zero {x D t : Nat} {a : Plan}
    (odd : x % 2 = 1) (h : UnsignedOutput x D a t) :
    t = 0 ∧ AtMost x D a := by
  obtain ⟨u, hx, hat⟩ := h
  have h0 : 2 ^ 0 * x = 2 ^ t * u := by simpa using hx
  have ⟨ht, hu⟩ := oddDecomp_unique odd hat.2.1.1 h0
  exact ⟨ht.symm, hu ▸ hat⟩

theorem UnsignedOutput.pos {x D t : Nat} {a : Plan} (h : UnsignedOutput x D a t) :
    0 < x := by
  obtain ⟨u, hx, hat⟩ := h
  have hu : 0 < u := by have := hat.2.1.1; omega
  have hpow : 0 < 2 ^ t := Nat.pow_pos (by decide)
  rw [hx]
  exact Nat.mul_pos hpow hu

theorem UnsignedOutput.minimum {x D t : Nat} {a : Plan} (h : UnsignedOutput x D a t) :
    rank (wt x) ≤ D := by
  obtain ⟨u, hx, hat⟩ := h
  rw [hx, wt_mul_pow2]
  exact hat.minimum

theorem UnsignedAtMost.minimum {x D : Nat} {a : Plan} (h : UnsignedAtMost x D a) :
    rank (wt x) ≤ D := by
  obtain ⟨_, ho⟩ := h
  exact ho.minimum

/-- Signed odd-magnitude physical plan `a` of depth `≤ D` (all stored and aligned
magnitudes `< cap`) producing exact output `x = 2^t * u` via a free final output
shift `2^t`. Gate count `a.length` and depth `D` are unchanged from `u`. -/
def SignedOutput (cap D x : Nat) (a : SignedPlan) (t : Nat) : Prop :=
  ∃ u : Nat, x = 2 ^ t * u ∧ SignedAtMost cap D u a

/-- Existential free-output-shift signed realization of `x` at depth `≤ D`. -/
def SignedAtMostOut (cap D x : Nat) (a : SignedPlan) : Prop :=
  ∃ t : Nat, SignedOutput cap D x a t

theorem SignedOutput.of_odd {cap D x : Nat} {a : SignedPlan} (h : SignedAtMost cap D x a) :
    SignedOutput cap D x a 0 :=
  ⟨x, by simp, h⟩

theorem SignedOutput.odd_shift_zero {cap D x t : Nat} {a : SignedPlan}
    (odd : x % 2 = 1) (h : SignedOutput cap D x a t) :
    t = 0 ∧ SignedAtMost cap D x a := by
  obtain ⟨u, hx, hat⟩ := h
  have h0 : 2 ^ 0 * x = 2 ^ t * u := by simpa using hx
  have ⟨ht, hu⟩ := oddDecomp_unique odd hat.2.1.1 h0
  exact ⟨ht.symm, hu ▸ hat⟩

theorem SignedOutput.pos {cap D x t : Nat} {a : SignedPlan} (h : SignedOutput cap D x a t) :
    0 < x := by
  obtain ⟨u, hx, hat⟩ := h
  have hu : 0 < u := by have := hat.2.1.1; omega
  have hpow : 0 < 2 ^ t := Nat.pow_pos (by decide)
  rw [hx]
  exact Nat.mul_pos hpow hu

theorem SignedOutput.minimum {cap D x t : Nat} {a : SignedPlan} (h : SignedOutput cap D x a t) :
    rank (nafWt x) ≤ D := by
  obtain ⟨u, hx, hat⟩ := h
  rw [hx, nafWt_mul_pow2]
  exact hat.minimum

theorem SignedAtMostOut.minimum {cap D x : Nat} {a : SignedPlan} (h : SignedAtMostOut cap D x a) :
    rank (nafWt x) ≤ D := by
  obtain ⟨_, ho⟩ := h
  exact ho.minimum

/-! ## 4. Generalization of R1 upper, lower, tight, and asymptotic theorems to all `0 < x < 2^w` -/

/-- Unsigned exact minimum-depth upper bound for ALL `0 < x < 2^w` (odd or even),
retaining arbitrary parameters `b, D > 0` and identical gate-count bounds. -/
theorem exact_unsigned_all {x w b D : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let N := ceilQuot w b
    ∃ (a : Plan) (t p u : Nat),
      UnsignedOutput x (rank (wt x)) a t ∧
      2 * p + u ≤ N ∧
      u ≤ (2 ^ b - 1) * ceilQuot N D ∧
      a.length ≤ D + p + u + 2 * (2 ^ b - 1) * b * (N.log2 + 1) := by
  dsimp only
  let t := oddExp x
  let xOdd := oddPart x
  have hodd : xOdd % 2 = 1 := oddPart_odd hx
  have hlt : xOdd < 2 ^ w := oddPart_lt_pow hw
  obtain ⟨a, p, u, hphys, hpu, hu, hlen⟩ := exact_unsigned_odd hodd hlt hb hD
  have hwt : wt xOdd = wt x := wt_oddPart x
  rw [hwt] at hphys
  exact ⟨a, t, p, u, ⟨xOdd, oddDecomp_eq x, hphys⟩, hpu, hu, hlen⟩

/-- Unsigned paired upper + lower bound for ALL `0 < x < 2^w` (odd or even). -/
theorem exact_unsigned_tight_all {x w b D : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let N := ceilQuot w b
    (∃ (a : Plan) (t p u : Nat),
      UnsignedOutput x (rank (wt x)) a t ∧
      2 * p + u ≤ N ∧
      u ≤ (2 ^ b - 1) * ceilQuot N D ∧
      a.length ≤ D + p + u + 2 * (2 ^ b - 1) * b * (N.log2 + 1)) ∧
    (∀ d a, UnsignedAtMost x d a → rank (wt x) ≤ d) ∧
    (∀ d, PosCircuit d x → rank (wt x) ≤ d) :=
  ⟨exact_unsigned_all hx hw hb hD,
    fun _ _ h => h.minimum,
    fun _ c => pos_circuit_depth_lower c⟩

/-- Unsigned explicit asymptotic-threshold bound for ALL `0 < x < 2^w` with `256 ≤ w.log2`. -/
theorem exact_unsigned_asymp_all {x w : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hL_big : 256 ≤ w.log2) :
    let L := w.log2
    let h := rank L
    ∃ (a : Plan) (t : Nat),
      UnsignedOutput x (rank (wt x)) a t ∧
      2 * (L * L) * a.length ≤ L * w + 24 * w * h := by
  dsimp only
  let t := oddExp x
  let xOdd := oddPart x
  have hodd : xOdd % 2 = 1 := oddPart_odd hx
  have hlt : xOdd < 2 ^ w := oddPart_lt_pow hw
  obtain ⟨a, hphys, hcost⟩ := exact_unsigned_asymp hodd hlt hL_big
  have hwt : wt xOdd = wt x := wt_oddPart x
  rw [hwt] at hphys
  exact ⟨a, t, ⟨xOdd, oddDecomp_eq x, hphys⟩, hcost⟩

/-- Signed NAF exact minimum-depth upper bound for ALL `0 < x < 2^w` (odd or even),
retaining arbitrary parameters `b, D > 0` and identical gate-count bounds. -/
theorem exact_signed_all {x w b D : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let W := w + 1
    let N := ceilQuot W b
    ∃ (a : SignedPlan) (t p u : Nat),
      SignedOutput (2 ^ W) (rank (nafWt x)) x a t ∧
      2 * p + u ≤ N ∧
      u ≤ 2 * 2 ^ b * ceilQuot N D ∧
      a.length ≤ D + p + u + 4 * 2 ^ b * b * (N.log2 + 1) := by
  dsimp only
  let t := oddExp x
  let xOdd := oddPart x
  have hodd : xOdd % 2 = 1 := oddPart_odd hx
  have hlt : xOdd < 2 ^ w := oddPart_lt_pow hw
  obtain ⟨a, p, u, hphys, hpu, hu, hlen⟩ := exact_signed_odd hodd hlt hb hD
  have hwt : nafWt xOdd = nafWt x := nafWt_oddPart x
  rw [hwt] at hphys
  exact ⟨a, t, p, u, ⟨xOdd, oddDecomp_eq x, hphys⟩, hpu, hu, hlen⟩

/-- Signed NAF paired upper + lower bound for ALL `0 < x < 2^w` (odd or even). -/
theorem exact_signed_tight_all {x w b D : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let W := w + 1
    let N := ceilQuot W b
    (∃ (a : SignedPlan) (t p u : Nat),
      SignedOutput (2 ^ W) (rank (nafWt x)) x a t ∧
      2 * p + u ≤ N ∧
      u ≤ 2 * 2 ^ b * ceilQuot N D ∧
      a.length ≤ D + p + u + 4 * 2 ^ b * b * (N.log2 + 1)) ∧
    (∀ cap d a, SignedAtMostOut cap d x a → rank (nafWt x) ≤ d) ∧
    (∀ S d, Shift.Depth.Circuit S d (x : Int) → rank (nafWt x) ≤ d) :=
  ⟨exact_signed_all hx hw hb hD,
    fun _ _ _ h => h.minimum,
    fun _ _ c => by simpa using signed_circuit_depth_lower c⟩

/-- Signed NAF explicit asymptotic-threshold bound for ALL `0 < x < 2^w` with `256 ≤ (w + 1).log2`. -/
theorem exact_signed_asymp_all {x w : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hL_big : 256 ≤ (w + 1).log2) :
    let W := w + 1
    let L := W.log2
    let h := rank L
    ∃ (a : SignedPlan) (t : Nat),
      SignedOutput (2 ^ W) (rank (nafWt x)) x a t ∧
      2 * (L * L) * a.length ≤ L * W + 34 * W * h := by
  dsimp only
  let t := oddExp x
  let xOdd := oddPart x
  have hodd : xOdd % 2 = 1 := oddPart_odd hx
  have hlt : xOdd < 2 ^ w := oddPart_lt_pow hw
  obtain ⟨a, hphys, hcost⟩ := exact_signed_asymp hodd hlt hL_big
  have hwt : nafWt xOdd = nafWt x := nafWt_oddPart x
  rw [hwt] at hphys
  exact ⟨a, t, ⟨xOdd, oddDecomp_eq x, hphys⟩, hcost⟩

/-! ## 5. Checkable concrete examples (`x = 1`, `x = 2`, pure powers `2^k`, top-end odd, NAF overflow) -/

/-- `x = 1`: 0 gates, depth 0, output shift `t = 0`. -/
theorem example_one :
    wt 1 = 1 ∧ nafWt 1 = 1 ∧
    rank (wt 1) = 0 ∧ rank (nafWt 1) = 0 ∧
    UnsignedOutput 1 0 [] 0 ∧
    SignedOutput (2 ^ 2) 0 1 [] 0 := by
  have hnaf1 : toNAF 1 = [(0, false)] := by rw [toNAF]; simp [toNAF_zero, shiftNAF]
  refine ⟨wt_one, by simp [nafWt, hnaf1], by rw [wt_one]; decide, by simp [nafWt, hnaf1, rank], ?_, ?_⟩
  · exact ⟨1, by decide, Timed.empty, Ready.unit [] 0, by simp⟩
  · exact ⟨1, by decide, SignedTimed.empty, SignedReady.unit [] 0, by simp⟩

/-- `x = 2` (`w = 2`): 0 gates, depth 0, free output shift `t = 1`. -/
theorem example_two :
    wt 2 = 1 ∧ nafWt 2 = 1 ∧
    rank (wt 2) = 0 ∧ rank (nafWt 2) = 0 ∧
    UnsignedOutput 2 0 [] 1 ∧
    SignedOutput (2 ^ 3) 0 2 [] 1 := by
  have hwt2 : wt 2 = 1 := by simpa using wt_even 1
  have hnaf1 : toNAF 1 = [(0, false)] := by rw [toNAF]; simp [toNAF_zero, shiftNAF]
  have hnaf2 : nafWt 2 = 1 := by
    have := nafWt_even 1
    simpa [nafWt, hnaf1] using this
  refine ⟨hwt2, hnaf2, by rw [hwt2]; decide, by rw [hnaf2]; decide, ?_, ?_⟩
  · exact ⟨1, by decide, Timed.empty, Ready.unit [] 0, by simp⟩
  · exact ⟨1, by decide, SignedTimed.empty, SignedReady.unit [] 0, by simp⟩

/-- Pure power of two `x = 2^k` (`w = k + 1`): 0 gates, depth 0, free output shift `t = k`. -/
theorem example_pow2 (k : Nat) :
    wt (2 ^ k) = 1 ∧ nafWt (2 ^ k) = 1 ∧
    rank (wt (2 ^ k)) = 0 ∧ rank (nafWt (2 ^ k)) = 0 ∧
    UnsignedOutput (2 ^ k) 0 [] k ∧
    SignedOutput (2 ^ (k + 2)) 0 (2 ^ k) [] k := by
  have hwt : wt (2 ^ k) = 1 := by simpa using wt_mul_pow2 k 1
  have hnaf1 : toNAF 1 = [(0, false)] := by rw [toNAF]; simp [toNAF_zero, shiftNAF]
  have hnaf : nafWt (2 ^ k) = 1 := by
    have := nafWt_mul_pow2 k 1
    simpa [nafWt, hnaf1] using this
  refine ⟨hwt, hnaf, by rw [hwt]; decide, by rw [hnaf]; decide, ?_, ?_⟩
  · exact ⟨1, by simp, Timed.empty, Ready.unit [] 0, by simp⟩
  · exact ⟨1, by simp, SignedTimed.empty, SignedReady.unit [] 0, by simp⟩

/-- Top-end odd `x = 15 = 2^4 - 1 < 2^4`:
- Unsigned: `wt 15 = 4`, exact depth `2`, 2-gate circuit `3 = 1 + 2*1`, `15 = 3 + 4*3`.
- Signed NAF: `toNAF 15 = [(0, true), (4, false)]` (overflows by 1 bit into exponent `4 = w`),
  `nafWt 15 = 2`, exact depth `1`, 1-gate circuit `|1 - 2^4 * 1| = 15 < 2^5`. -/
theorem example_top_odd_15 :
    wt 15 = 4 ∧ rank (wt 15) = 2 ∧
    toNAF 15 = [(0, true), (4, false)] ∧
    nafWt 15 = 2 ∧ rank (nafWt 15) = 1 ∧
    UnsignedOutput 15 2 [(⟨3, 3, 2⟩, 2), (⟨1, 1, 1⟩, 1)] 0 ∧
    SignedOutput (2 ^ 5) 1 15 [(⟨1, 1, 4, true⟩, 1)] 0 := by
  have hwt15 : wt 15 = 4 := by
    rw [wt_step 15, wt_step 7, wt_step 3, wt_step 1, wt_zero]
  have hnaf1 : toNAF 1 = [(0, false)] := by rw [toNAF]; simp [toNAF_zero, shiftNAF]
  have hnaf2 : toNAF 2 = [(1, false)] := by rw [toNAF]; simp [hnaf1, shiftNAF]
  have hnaf4 : toNAF 4 = [(2, false)] := by rw [toNAF]; simp [hnaf2, shiftNAF]
  have hnaf15 : toNAF 15 = [(0, true), (4, false)] := by
    rw [toNAF]; simp [hnaf4, shiftNAF]
  have hnafWt15 : nafWt 15 = 2 := by simp [nafWt, hnaf15]
  refine ⟨hwt15, by rw [hwt15]; decide, hnaf15, hnafWt15, by rw [hnafWt15]; decide, ?_, ?_⟩
  · refine ⟨15, by decide, ?_, ?_, ?_⟩
    · have h1 : Timed 15 [(⟨1, 1, 1⟩, 1)] :=
        Timed.step Timed.empty (Ready.unit [] 0) (Ready.unit [] 0) (by decide) (by decide)
      have hr3 : Ready [(⟨1, 1, 1⟩, 1)] 3 1 :=
        ⟨by decide, Or.inr ⟨(⟨1, 1, 1⟩, 1), List.mem_cons_self .., by decide, by decide⟩⟩
      exact Timed.step h1 hr3 hr3 (by decide) (by decide)
    · exact ⟨by decide, Or.inr ⟨(⟨3, 3, 2⟩, 2), List.mem_cons_self .., by decide, by decide⟩⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide
  · refine ⟨15, by decide, ?_, ?_, ?_⟩
    · exact SignedTimed.step SignedTimed.empty (SignedReady.unit [] 0) (SignedReady.unit [] 0)
        (by decide) (by decide) (by decide) (by decide)
    · exact ⟨by decide, Or.inr ⟨(⟨1, 1, 4, true⟩, 1), List.mem_cons_self .., by decide, by decide⟩⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl
      decide

/-- Even NAF 1-bit overflow example `x = 30 = 2 * 15 < 2^5`:
`toNAF 30 = [(1, true), (5, false)]` hits bit `5 = w`, `nafWt 30 = 2`,
exact depth `1` with 1 gate and free output shift `t = 1`. -/
theorem example_naf_overflow_even_30 :
    toNAF 30 = [(1, true), (5, false)] ∧
    nafWt 30 = 2 ∧ rank (nafWt 30) = 1 ∧
    SignedOutput (2 ^ 6) 1 30 [(⟨1, 1, 4, true⟩, 1)] 1 := by
  have h15 := example_top_odd_15
  have hnaf30 : toNAF 30 = [(1, true), (5, false)] := by
    rw [toNAF]; simp [h15.2.2.1, shiftNAF]
  have hnafWt30 : nafWt 30 = 2 := by simp [nafWt, hnaf30]
  refine ⟨hnaf30, hnafWt30, by rw [hnafWt30]; decide, ?_⟩
  refine ⟨15, by decide, ?_, ?_, ?_⟩
  · exact SignedTimed.step SignedTimed.empty (SignedReady.unit [] 0) (SignedReady.unit [] 0)
      (by decide) (by decide) (by decide) (by decide)
  · exact ⟨by decide, Or.inr ⟨(⟨1, 1, 4, true⟩, 1), List.mem_cons_self .., by decide, by decide⟩⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    decide

/-- General top-end odd NAF 1-bit overflow for every `w ≥ 2`:
`x = 2^w - 1 < 2^w` has `toNAF (2^w - 1) = [(0, true), (w, false)]` (overflowing
into exponent `w`), `nafWt (2^w - 1) = 2`, exact signed depth `1`, and a 1-gate
physical witness `SignedOutput (2^(w+1)) 1 (2^w - 1) [(⟨1, 1, w, true⟩, 1)] 0`. -/
theorem example_naf_overflow_general (w : Nat) (hw : 2 ≤ w) :
    toNAF (2 ^ w - 1) = [(0, true), (w, false)] ∧
    nafWt (2 ^ w - 1) = 2 ∧
    rank (nafWt (2 ^ w - 1)) = 1 ∧
    SignedOutput (2 ^ (w + 1)) 1 (2 ^ w - 1) [(⟨1, 1, w, true⟩, 1)] 0 := by
  have hpow2 : ∀ k : Nat, toNAF (2 ^ k) = [(k, false)] := by
    intro k
    induction k with
    | zero =>
      rw [Nat.pow_zero, toNAF]; simp [toNAF_zero, shiftNAF]
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, toNAF]
      have hne : 2 * 2 ^ k ≠ 0 := by have := Nat.pow_pos (by decide : 0 < 2) (n := k); omega
      have hev : (2 * 2 ^ k) % 2 = 0 := by omega
      simp only [hne, hev, ite_false, ite_true,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), ih, shiftNAF, List.map_cons, List.map_nil]
  have hpow4 : 2 ^ w = 4 * 2 ^ (w - 2) := by
    calc 2 ^ w = 2 ^ (2 + (w - 2)) := by congr 1; omega
      _ = 2 ^ 2 * 2 ^ (w - 2) := Nat.pow_add 2 2 (w - 2)
      _ = 4 * 2 ^ (w - 2) := rfl
  have hpow_ge4 : 4 ≤ 2 ^ w := by
    have : 1 ≤ 2 ^ (w - 2) := Nat.pow_pos (by decide)
    omega
  have hnaf : toNAF (2 ^ w - 1) = [(0, true), (w, false)] := by
    rw [toNAF]
    have hne : 2 ^ w - 1 ≠ 0 := by omega
    have hodd : (2 ^ w - 1) % 2 ≠ 0 := by rw [hpow4]; omega
    have hmod4 : (2 ^ w - 1) % 4 ≠ 1 := by rw [hpow4]; omega
    have hdiv4 : (2 ^ w - 1 + 1) / 4 = 2 ^ (w - 2) := by
      have hadd1 : 2 ^ w - 1 + 1 = 2 ^ w := by omega
      rw [hadd1, hpow4]
      exact Nat.mul_div_cancel_left _ (by decide)
    rw [ite_eq_right hne, ite_eq_right hodd, ite_eq_right hmod4, hdiv4, hpow2 (w - 2)]
    simp only [shiftNAF, List.map_cons, List.map_nil, show w - 2 + 2 = w by omega]
  have hwt : nafWt (2 ^ w - 1) = 2 := by simp [nafWt, hnaf]
  refine ⟨hnaf, hwt, by rw [hwt]; decide, ?_⟩
  let g : SignedGate := ⟨1, 1, w, true⟩
  have hval : g.val = 2 ^ w - 1 := by
    unfold SignedGate.val
    have h1 : ¬ 2 ^ w ≤ 1 := by omega
    simp [g, h1]
  have hpow_succ : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  refine ⟨2 ^ w - 1, by simp, ?_, ?_, ?_⟩
  · refine SignedTimed.step SignedTimed.empty (SignedReady.unit [] 0) (SignedReady.unit [] 0)
      (by dsimp only [g]; omega) (by rw [hval]; omega) (by dsimp only [g]; omega)
      (by dsimp only [g]; omega)
  · exact ⟨by omega, Or.inr ⟨(g, 1), List.mem_cons_self .., hval, Nat.le_refl 1⟩⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    exact Nat.le_refl 1

#print axioms oddDecomp_eq
#print axioms oddDecomp_unique
#print axioms wt_mul_pow2
#print axioms nafWt_mul_pow2
#print axioms UnsignedOutput.minimum
#print axioms SignedOutput.minimum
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

end Shift.Exact
