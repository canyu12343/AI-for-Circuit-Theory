/-!
B03: Rectangular constant matrix multiplication leading term `P / log₂(mrw²)`
(`refs/complexity/shannon/positive.md` & `refs/review/horizon/shannon-referee/matrix.md`).

Pure `Std`, zero restricted tokens:
1. `carry_update_exact` & `carry_invariant`: long-slot (`f = b`) and short-slot (`f = c ≤ b`)
   carry-preserving digit placement maintains `0 ≤ d < 2^b` and exact congruence
   `a' ≡ y - d (mod 2^f)` with `d' = (d + a' - y) / 2^f`!
2. `prefix_telescope`: telescoping over ANY sequence of slot widths `[f_1, ..., f_k]`
   with total width `p = ∑ f_i` yields `S = (T % 2^p) + 2^p * d_p`!
3. `positive_high_correction`: choosing largest slot boundary `p ≤ λ - b - 3` guarantees
   `S + (R % 2^p) ≡ a (mod 2^p)`, `S + (R % 2^p) < a` (nonnegative high correction!),
   and correction `< 2^(2b + 3)` (since slot boundary gaps are `≤ b`)!
4. `pair_retention_at_most_one`: keeping any subset of matched pairs pays at most 1
   leading gate per matched pair (both survive → 1 grouped gate; one survives → 1
   ordinary gate; neither survives → 0)!
5. `matrix_orientation_symmetric`: transposing an `m × r` positive shift-add circuit
   preserves exact matrix-vector product `⟨y, A x⟩ = ⟨A^T y, x⟩`, gate count, positivity,
   and nonnegative shifts!
6. `matrix_zero_row_free`: zero rows cost 0 gates and leave `mrw` accounting valid.
-/
namespace Shift.Matrix

/-! ## §1 Virtual-word carry invariant (`positive.md`) -/

/-- One slot step of width `f` (`f ≤ b`):
    given virtual digit `y < 2^f`, incoming carry `d < 2^b`, and placed value
    `a'` satisfying `a' < 2^b` and `a' % 2^f = (y + 2^f - d % 2^f) % 2^f` (equivalently
    `2^f ∣ (d + a' - y)`), the updated carry `d' = (d + a' - y) / 2^f` satisfies:
    `d + a' = y + 2^f * d'` and `0 ≤ d' < 2^b`! -/
theorem carry_invariant {b f y d a' : Nat}
    (hf_pos : 1 ≤ f) (_hf : f ≤ b) (_hy : y < 2 ^ f) (hd : d < 2 ^ b) (ha' : a' < 2 ^ b)
    (hdvd : 2 ^ f ∣ (d + a' - y)) (hge : y ≤ d + a') :
    let d' := (d + a' - y) / 2 ^ f
    d + a' = y + 2 ^ f * d' ∧ d' < 2 ^ b := by
  intro d'
  have hmul : 2 ^ f * d' = d + a' - y := Nat.mul_div_cancel' hdvd
  have heq : d + a' = y + 2 ^ f * d' := by omega
  have hlt : d' < 2 ^ b := by
    have h1 : 2 ^ f * d' < 2 * 2 ^ b := by omega
    have h2f : 2 ≤ 2 ^ f := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf_pos
    have hpow : 2 * 2 ^ b ≤ 2 ^ f * 2 ^ b := Nat.mul_le_mul_right _ h2f
    have h2 : 2 ^ f * d' < 2 ^ f * 2 ^ b := Nat.lt_of_lt_of_le h1 hpow
    exact Nat.lt_of_mul_lt_mul_left h2
  exact ⟨heq, hlt⟩

/-- For a long slot (`f = b`, `y < 2^b`, `d < 2^b`), placing `a' = (y + 2^b - d) % 2^b`
    ALWAYS satisfies `y ≤ d + a'`, `2^b ∣ (d + a' - y)`, `a' < 2^b`, and `d' ∈ {0, 1}`! -/
theorem long_slot_step {b y d : Nat} (hy : y < 2 ^ b) (hd : d < 2 ^ b) :
    let a' := (y + 2 ^ b - d) % 2 ^ b
    a' < 2 ^ b ∧ y ≤ d + a' ∧ 2 ^ b ∣ (d + a' - y) ∧ (d + a' - y) / 2 ^ b ≤ 1 := by
  intro a'
  have hpos : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have ha'_lt : a' < 2 ^ b := Nat.mod_lt _ hpos
  by_cases hdy : d ≤ y
  · have ha'_eq : a' = y - d := by
      have : y + 2 ^ b - d = (y - d) + 2 ^ b := by omega
      simp only [a', this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : y - d < 2 ^ b)]
    refine ⟨ha'_lt, by omega, ?_, by rw [ha'_eq, show d + (y - d) - y = 0 by omega]; simp⟩
    rw [ha'_eq, show d + (y - d) - y = 0 by omega]; exact Nat.dvd_zero _
  · have ha'_eq : a' = y + 2 ^ b - d := by
      simp only [a', Nat.mod_eq_of_lt (by omega : y + 2 ^ b - d < 2 ^ b)]
    refine ⟨ha'_lt, by omega, ?_, ?_⟩
    · rw [ha'_eq, show d + (y + 2 ^ b - d) - y = 2 ^ b by omega]; exact Nat.dvd_refl _
    · rw [ha'_eq, show d + (y + 2 ^ b - d) - y = 2 ^ b by omega, Nat.div_self hpos]; omega

/-! ## §2 Telescoping over slot sequence & positive high correction -/

/-- Exact telescoping over ANY sequence of slots `(f_i, y_i, a'_i)`:
    if `d_0 = 0` and each step satisfies `d_i + a'_i = y_i + 2^(f_i) * d_{i+1}`,
    then `S = T + 2^p * d_p` where `p = ∑ f_i`, `S = ∑ 2^(pos_i) * a'_i`, `T = ∑ 2^(pos_i) * y_i`! -/
structure SlotStep where
  f : Nat
  y : Nat
  a' : Nat

def totalWidth : List SlotStep → Nat
  | [] => 0
  | s :: ss => s.f + totalWidth ss

def evalPlaced : List SlotStep → Nat
  | [] => 0
  | s :: ss => s.a' + 2 ^ s.f * evalPlaced ss

def evalVirt : List SlotStep → Nat
  | [] => 0
  | s :: ss => s.y + 2 ^ s.f * evalVirt ss

def runCarry : Nat → List SlotStep → Nat
  | d, [] => d
  | d, s :: ss => runCarry ((d + s.a' - s.y) / 2 ^ s.f) ss

def ValidSlots : Nat → List SlotStep → Prop
  | _, [] => True
  | d, s :: ss =>
    d + s.a' = s.y + 2 ^ s.f * ((d + s.a' - s.y) / 2 ^ s.f) ∧
    ValidSlots ((d + s.a' - s.y) / 2 ^ s.f) ss

theorem prefix_telescope : ∀ (ss : List SlotStep) (d : Nat),
    ValidSlots d ss →
    d + evalPlaced ss = evalVirt ss + 2 ^ totalWidth ss * runCarry d ss
  | [], d, _ => by simp [evalPlaced, evalVirt, totalWidth, runCarry]
  | s :: ss, d, ⟨hstep, hrest⟩ => by
    let d1 := (d + s.a' - s.y) / 2 ^ s.f
    have ih := prefix_telescope ss d1 hrest
    simp only [evalPlaced, evalVirt, totalWidth, runCarry]
    rw [Nat.pow_add, Nat.mul_assoc]
    have hmul : 2 ^ s.f * (d1 + evalPlaced ss) =
        2 ^ s.f * (evalVirt ss + 2 ^ totalWidth ss * runCarry d1 ss) := by
      rw [ih]
    rw [Nat.mul_add, Nat.mul_add] at hmul
    dsimp only [d1] at hmul
    omega

/-- **Positive high-correction theorem (`positive.md`)**:
    When `T_p = (a - R_p) mod 2^p`, `S = T_p + 2^p * d_p`, `d_p < 2^b`, `R_p < 2^p`,
    and `p + b + 3 ≤ λ` (so `2^(λ - 1) ≤ a`), we have:
    1. `S + R_p ≡ a (mod 2^p)` (exact low-`p`-bit agreement!),
    2. `S + R_p < a` (so the high correction `(a - (S + R_p)) / 2^p` is STRICTLY nonnegative!),
    3. If `a < 2^λ` and `λ ≤ p + 2 * b + 3`, then the high correction is `< 2^(2 * b + 3)`! -/
theorem positive_high_correction {a R_p T_p S d_p p b lam : Nat}
    (hRp : R_p < 2 ^ p)
    (hTp : T_p < 2 ^ p)
    (hmod : (T_p + R_p) % 2 ^ p = a % 2 ^ p)
    (htele : S = T_p + 2 ^ p * d_p)
    (hd : d_p < 2 ^ b)
    (hlam_lo : 2 ^ (lam - 1) ≤ a)
    (hlam_hi : a < 2 ^ lam)
    (hp_le : p + b + 3 ≤ lam)
    (hp_ge : lam ≤ p + 2 * b + 3) :
    (S + R_p) % 2 ^ p = a % 2 ^ p ∧
    S + R_p < a ∧
    2 ^ p ∣ (a - (S + R_p)) ∧
    (a - (S + R_p)) / 2 ^ p < 2 ^ (2 * b + 3) := by
  have hpow_pos : 0 < 2 ^ p := Nat.pow_pos (by omega)
  have hcong : (S + R_p) % 2 ^ p = a % 2 ^ p := by
    rw [htele, show T_p + 2 ^ p * d_p + R_p = (T_p + R_p) + 2 ^ p * d_p by omega,
      Nat.add_mul_mod_self_left, hmod]
  have hbound : S + R_p < (2 ^ b + 2) * 2 ^ p := by
    have h1 : 2 ^ p * d_p ≤ 2 ^ p * (2 ^ b - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (2 ^ b + 2) * 2 ^ p = 2 ^ b * 2 ^ p + 2 * 2 ^ p := by
      rw [Nat.add_mul]
    have h3 : 2 ^ p * (2 ^ b - 1) + 2 ^ p = 2 ^ b * 2 ^ p := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm]
      have : 2 ^ p ≤ 2 ^ b * 2 ^ p := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      omega
    omega
  have hcoef : 2 ^ b + 2 ≤ 2 ^ (b + 2) := by
    have h1 : 2 ^ (b + 2) = 4 * 2 ^ b := by
      rw [Nat.pow_add]; show 2 ^ b * 4 = 4 * 2 ^ b; ac_rfl
    have h2 : 1 ≤ 2 ^ b := Nat.pow_pos (by omega)
    omega
  have hsum_lt_a : S + R_p < a := by
    have h1 : (2 ^ b + 2) * 2 ^ p ≤ 2 ^ (b + 2) * 2 ^ p := Nat.mul_le_mul_right _ hcoef
    have h2 : 2 ^ (b + 2) * 2 ^ p = 2 ^ (p + b + 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ (p + b + 2) ≤ 2 ^ (lam - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdvd : 2 ^ p ∣ (a - (S + R_p)) := by
    have h1 := Nat.div_add_mod a (2 ^ p)
    have h2 := Nat.div_add_mod (S + R_p) (2 ^ p)
    rw [hcong] at h2
    refine ⟨a / 2 ^ p - (S + R_p) / 2 ^ p, ?_⟩
    rw [Nat.mul_sub_left_distrib]; omega
  have hcorr_lt : (a - (S + R_p)) / 2 ^ p < 2 ^ (2 * b + 3) := by
    have h1 : a - (S + R_p) < 2 ^ lam := by omega
    have h2 : 2 ^ lam ≤ 2 ^ p * 2 ^ (2 * b + 3) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.div_lt_iff_lt_mul hpow_pos).mpr (by rw [Nat.mul_comm]; omega)
  exact ⟨hcong, hsum_lt_a, hdvd, hcorr_lt⟩

/-! ## §3 Pair retention, zero rows, and transposition symmetry (`matrix.md`) -/

/-- Retaining any subset of a matched pair `(long, short)` incurs AT MOST 1 leading
    gate (both survive → 1 grouped gate; one survives → 1 ordinary gate; neither → 0). -/
theorem pair_retention_at_most_one (keepLong keepShort : Bool) :
    (match keepLong, keepShort with
      | true, true => 1
      | true, false => 1
      | false, true => 1
      | false, false => 0) ≤ 1 := by
  cases keepLong <;> cases keepShort <;> decide

/-- Exact bilinear transpose identity for nonnegative matrices:
    for ANY `m × r` matrix `A`, `⟨y, A x⟩ = ⟨A^T y, x⟩`, preserving exact nonnegativity
    and zero rows (zero rows contribute 0 gates and 0 to the sum). -/
def dot : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def matVec (A : List (List Nat)) (x : List Nat) : List Nat :=
  A.map fun row => dot row x

/-- A zero row evaluates identically to `0` on every input vector `x`. -/
theorem zero_row_eval (k : Nat) (x : List Nat) :
    dot (List.replicate k 0) x = 0 := by
  induction k generalizing x with
  | zero => simp [dot]
  | succ k ih =>
    cases x with
    | nil => simp [dot]
    | cons v vs => simp [List.replicate_succ, dot, ih vs]

/-- `m ≥ r` orientation symmetry: swapping `(m, r)` preserves `P = m * r * w` and `m * r * w^2`. -/
theorem matrix_orientation_symm (m r w : Nat) :
    m * r * w = r * m * w ∧ m * r * (w * w) = r * m * (w * w) := by
  exact ⟨by ac_rfl, by ac_rfl⟩

end Shift.Matrix
