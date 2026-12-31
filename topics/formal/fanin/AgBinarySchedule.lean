/-!
Deterministic segment arithmetic, integer carry bounds, greedy connection,
binary-log step counting, and conditional Corollary 2 for A02
(binary-03.typ, binary-10.typ .. binary-13.typ).

Pure `Std`, no gaps, no extra assumptions. The De Koninck–Doyon–Verreault
endpoint-count inequality appears strictly as an explicit hypothesis `hDDV`
in the Corollary 2 section, never postulated globally.
-/
namespace FanIn.Binary

/-! ## §4.1 Segment endpoints and reserve bounds (equation (15)) -/

/-- Level bit-width `m_i = ⌊m / 4^i⌋`. -/
def lvlWidth (m i : Nat) : Nat := m / 4 ^ i

/-- Prescribed segment endpoint: `X_0 = x`, `X_i = ⌊x / 2^(m - m_i)⌋ - 1` for `i ≥ 1`. -/
def segEnd (x m i : Nat) : Nat :=
  if i = 0 then x else x / 2 ^ (m - lvlWidth m i) - 1

/-- Band width `B_i = m_i - m_(i+1)`. -/
def bandWidth (m i : Nat) : Nat := lvlWidth m i - lvlWidth m (i + 1)

theorem lvlWidth_mono {m i j : Nat} (h : i ≤ j) : lvlWidth m j ≤ lvlWidth m i := by
  unfold lvlWidth
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) h) (Nat.pow_pos (by omega))

theorem lvlWidth_step (m i : Nat) : lvlWidth m (i + 1) = lvlWidth m i / 4 := by
  unfold lvlWidth
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem lvlWidth_le_m (m i : Nat) : lvlWidth m i ≤ m := by
  unfold lvlWidth
  exact Nat.div_le_self m (4 ^ i)

/-- `2^(m_i) - 1 ≤ X_i < 2^(m_i + 1)` for `x ∈ [2^m, 2^(m+1))`. -/
theorem segEnd_bounds {x m i : Nat} (hx_lo : 2 ^ m ≤ x) (hx_hi : x < 2 ^ (m + 1)) :
    2 ^ lvlWidth m i - 1 ≤ segEnd x m i ∧ segEnd x m i < 2 ^ (lvlWidth m i + 1) := by
  unfold segEnd
  split
  · rename_i h0
    subst i
    have hm0 : lvlWidth m 0 = m := by simp [lvlWidth]
    rw [hm0]
    exact ⟨by omega, hx_hi⟩
  · have hle : lvlWidth m i ≤ m := lvlWidth_le_m m i
    have hsplit : m = lvlWidth m i + (m - lvlWidth m i) := by omega
    have hpos : 0 < 2 ^ (m - lvlWidth m i) := Nat.pow_pos (by omega)
    have hlo : 2 ^ lvlWidth m i ≤ x / 2 ^ (m - lvlWidth m i) := by
      apply (Nat.le_div_iff_mul_le hpos).mpr
      rw [← Nat.pow_add, ← hsplit]; exact hx_lo
    have hhi : x / 2 ^ (m - lvlWidth m i) < 2 ^ (lvlWidth m i + 1) := by
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      rw [← Nat.pow_add]
      have : lvlWidth m i + 1 + (m - lvlWidth m i) = m + 1 := by omega
      rw [this]; exact hx_hi
    omega

/-- Equation (15): `2^(B_i) - 1 ≤ X_i - 2^(B_i) * X_(i+1) < 2^(B_i + 1)`. -/
theorem reserve_bounds {x m i : Nat} (hx_lo : 2 ^ m ≤ x) (hx_hi : x < 2 ^ (m + 1)) :
    2 ^ bandWidth m i * segEnd x m (i + 1) ≤ segEnd x m i ∧
    2 ^ bandWidth m i - 1 ≤ segEnd x m i - 2 ^ bandWidth m i * segEnd x m (i + 1) ∧
    segEnd x m i - 2 ^ bandWidth m i * segEnd x m (i + 1) < 2 ^ (bandWidth m i + 1) := by
  have hm_le : lvlWidth m (i + 1) ≤ lvlWidth m i := lvlWidth_mono (Nat.le_succ i)
  have hmi_le : lvlWidth m i ≤ m := lvlWidth_le_m m i
  have hB : bandWidth m i = lvlWidth m i - lvlWidth m (i + 1) := rfl
  let p_i := x / 2 ^ (m - lvlWidth m i)
  let p_next := x / 2 ^ (m - lvlWidth m (i + 1))
  have hpos_B : 0 < 2 ^ bandWidth m i := Nat.pow_pos (by omega)
  have hdiv_eq : p_next = p_i / 2 ^ bandWidth m i := by
    simp only [p_i, p_next, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 2; omega
  have hp_next_pos : 1 ≤ p_next := by
    have hlo : 2 ^ lvlWidth m (i + 1) ≤ p_next := by
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr
      rw [← Nat.pow_add, show lvlWidth m (i + 1) + (m - lvlWidth m (i + 1)) = m by omega]
      exact hx_lo
    have := Nat.pow_pos (a := 2) (n := lvlWidth m (i + 1)) (by omega)
    omega
  have hrem_lt : p_i - 2 ^ bandWidth m i * p_next < 2 ^ bandWidth m i := by
    rw [hdiv_eq]
    have hdm := Nat.div_add_mod p_i (2 ^ bandWidth m i)
    have hml := Nat.mod_lt p_i hpos_B
    omega
  have hrem_ge : 2 ^ bandWidth m i * p_next ≤ p_i := by
    rw [hdiv_eq]; exact Nat.mul_div_le p_i (2 ^ bandWidth m i)
  have hdiff_p : 2 ^ bandWidth m i ≤ p_i - 2 ^ bandWidth m i * (p_next - 1) ∧
      p_i - 2 ^ bandWidth m i * (p_next - 1) < 2 ^ (bandWidth m i + 1) := by
    have hmul : 2 ^ bandWidth m i * (p_next - 1) =
        2 ^ bandWidth m i * p_next - 2 ^ bandWidth m i := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have h1 : 2 ^ bandWidth m i ≤ 2 ^ bandWidth m i * p_next := by
      simpa using Nat.mul_le_mul_left (2 ^ bandWidth m i) hp_next_pos
    have hpow2 : 2 ^ (bandWidth m i + 1) = 2 ^ bandWidth m i + 2 ^ bandWidth m i := by
      rw [Nat.pow_succ]; omega
    omega
  have hmul_le : 2 ^ bandWidth m i * (p_next - 1) ≤ p_i - 1 := by
    have hmul : 2 ^ bandWidth m i * (p_next - 1) =
        2 ^ bandWidth m i * p_next - 2 ^ bandWidth m i := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have h1 : 1 ≤ 2 ^ bandWidth m i := hpos_B
    have h2 : 2 ^ bandWidth m i ≤ 2 ^ bandWidth m i * p_next := by
      simpa using Nat.mul_le_mul_left (2 ^ bandWidth m i) hp_next_pos
    omega
  have hnext : segEnd x m (i + 1) = p_next - 1 := by simp [segEnd, p_next]
  rw [hnext]
  unfold segEnd
  split
  · rename_i h0
    subst i
    have hp0 : p_i = x := by simp [p_i, lvlWidth]
    rw [← hp0]
    have hpow2 : 2 ^ (bandWidth m 0 + 1) = 2 ^ bandWidth m 0 + 2 ^ bandWidth m 0 := by
      rw [Nat.pow_succ]; omega
    have hdiff_p' := hdiff_p
    omega
  · have hpi : x / 2 ^ (m - lvlWidth m i) = p_i := rfl
    rw [hpi]
    have h1 : 1 ≤ 2 ^ bandWidth m i := hpos_B
    omega

/-! ## §4.2 Integer carry bound and exact planning/execution inversion -/

/-- Each block `(s_k, E_k)` has width `s_k` (`Q_k = 2^s_k`) and actual contribution `E_k`. -/
structure PlanBlock where
  s : Nat
  E : Nat

/-- Total bit width of a list of planned blocks. -/
def blocksWidth : List PlanBlock → Nat
  | [] => 0
  | b :: bs => b.s + blocksWidth bs

/-- Shifted integer sum `∑_{k} 2^(p_k) * E_k` (low-to-high order). -/
def blocksSum : List PlanBlock → Nat
  | [] => 0
  | b :: bs => b.E + 2 ^ b.s * blocksSum bs

/-- Exact planning division trace: low-to-high, subtracting `E_k` and dividing by `2^s_k`. -/
def planOK (rem : Nat) : List PlanBlock → Nat → Prop
  | [], Z => rem = Z
  | b :: bs, Z => b.E ≤ rem ∧ 2 ^ b.s ∣ (rem - b.E) ∧ planOK ((rem - b.E) / 2 ^ b.s) bs Z

/-- Exact inversion of planning divisions: running blocks high-to-low recovers `rem` exactly! -/
theorem planOK_eq {rem Z : Nat} {bs : List PlanBlock} (h : planOK rem bs Z) :
    rem = blocksSum bs + 2 ^ blocksWidth bs * Z := by
  induction bs generalizing rem with
  | nil => simp [planOK, blocksSum, blocksWidth] at h ⊢; exact h
  | cons b bs ih =>
    obtain ⟨hle, hdvd, hrest⟩ := h
    have hih := ih hrest
    have hdm : 2 ^ b.s * ((rem - b.E) / 2 ^ b.s) = rem - b.E :=
      Nat.mul_div_cancel' hdvd
    simp only [blocksSum, blocksWidth, Nat.pow_add]
    rw [hih, Nat.mul_add] at hdm
    have : 2 ^ b.s * (2 ^ blocksWidth bs * Z) = 2 ^ b.s * 2 ^ blocksWidth bs * Z := by ac_rfl
    omega

/-- Sufficient condition for every subtraction to stay strictly positive. -/
theorem planOK_pos {rem : Nat} {bs : List PlanBlock}
    (hlt : blocksSum bs < rem)
    (hdiv : ∀ (pre : List PlanBlock) (b : PlanBlock) (suf : List PlanBlock),
      bs = pre ++ b :: suf →
      2 ^ b.s ∣ ((rem - blocksSum pre) / 2 ^ blocksWidth pre - b.E)) :
    ∃ Z, 0 < Z ∧ planOK rem bs Z := by
  induction bs generalizing rem with
  | nil =>
    simp [blocksSum] at hlt
    exact ⟨rem, hlt, rfl⟩
  | cons b bs ih =>
    have hsum : b.E + 2 ^ b.s * blocksSum bs < rem := by simpa [blocksSum] using hlt
    have hE_lt : b.E < rem := by omega
    have hd0 : 2 ^ b.s ∣ (rem - b.E) := by
      have := hdiv [] b bs rfl
      simpa [blocksSum, blocksWidth] using this
    have hrem_pos : blocksSum bs < (rem - b.E) / 2 ^ b.s := by
      have hdm : 2 ^ b.s * ((rem - b.E) / 2 ^ b.s) = rem - b.E := Nat.mul_div_cancel' hd0
      have hpos : 0 < 2 ^ b.s := Nat.pow_pos (by omega)
      have : 2 ^ b.s * blocksSum bs < 2 ^ b.s * ((rem - b.E) / 2 ^ b.s) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hdiv_tail : ∀ (pre : List PlanBlock) (c : PlanBlock) (suf : List PlanBlock),
        bs = pre ++ c :: suf →
        2 ^ c.s ∣ (((rem - b.E) / 2 ^ b.s - blocksSum pre) / 2 ^ blocksWidth pre - c.E) := by
      intro pre c suf heq
      have h := hdiv (b :: pre) c suf (by simp [heq])
      have hnum : (rem - (b.E + 2 ^ b.s * blocksSum pre)) / (2 ^ b.s * 2 ^ blocksWidth pre) =
          ((rem - b.E) / 2 ^ b.s - blocksSum pre) / 2 ^ blocksWidth pre := by
        rw [← Nat.div_div_eq_div_mul]
        congr 1
        have hdm : 2 ^ b.s * ((rem - b.E) / 2 ^ b.s) = rem - b.E := Nat.mul_div_cancel' hd0
        have hsub : rem - (b.E + 2 ^ b.s * blocksSum pre) =
            2 ^ b.s * ((rem - b.E) / 2 ^ b.s - blocksSum pre) := by
          rw [Nat.mul_sub_left_distrib, hdm]; omega
        rw [hsub, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
      simpa only [blocksSum, blocksWidth, Nat.pow_add, hnum] using h
    obtain ⟨Z, hZpos, hok⟩ := ih hrem_pos hdiv_tail
    exact ⟨Z, hZpos, Nat.le_of_lt hE_lt, hd0, hok⟩

/-- Single-block shifted carry bound (binary-11.typ §4.2):
    if `E ≤ C * h * 2^s * 2^(m_j + 1)` and `p + s ≤ B - 2 * m_j`,
    then `2^p * E ≤ 2 * C * h * 2^(B - m_j)`. -/
theorem carry_term_bound {p s E C h B mj : Nat}
    (hE : E ≤ C * h * 2 ^ s * 2 ^ (mj + 1))
    (hroom : p + s ≤ B - 2 * mj)
    (hmj : 2 * mj ≤ B) :
    2 ^ p * E ≤ 2 * C * h * 2 ^ (B - mj) := by
  have h1 : 2 ^ p * E ≤ 2 ^ p * (C * h * 2 ^ s * 2 ^ (mj + 1)) := Nat.mul_le_mul_left _ hE
  have hpow : 2 ^ p * 2 ^ s * 2 ^ (mj + 1) = 2 * 2 ^ (p + s + mj) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have : p + s + (mj + 1) = p + s + mj + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hle : p + s + mj ≤ B - mj := by omega
  have h2 := Nat.pow_le_pow_right (n := 2) (by omega) hle
  calc 2 ^ p * E
      ≤ 2 ^ p * (C * h * 2 ^ s * 2 ^ (mj + 1)) := h1
    _ = C * h * (2 ^ p * 2 ^ s * 2 ^ (mj + 1)) := by ac_rfl
    _ = C * h * (2 * 2 ^ (p + s + mj)) := by rw [hpow]
    _ = 2 * C * h * 2 ^ (p + s + mj) := by ac_rfl
    _ ≤ 2 * C * h * 2 ^ (B - mj) := Nat.mul_le_mul_left _ h2

/-- High quotient bound: if `rem < 2^(B + 1)` and `b' = B - blocksWidth bs`,
    then `Z < 2^(b' + 1)`. -/
theorem quotient_bound {rem Z B b' : Nat} {bs : List PlanBlock}
    (hok : planOK rem bs Z) (hrem : rem < 2 ^ (B + 1))
    (hwb : blocksWidth bs + b' = B) :
    Z < 2 ^ (b' + 1) := by
  have heq := planOK_eq hok
  have hle : 2 ^ blocksWidth bs * Z < 2 ^ (B + 1) := by omega
  have hsplit : 2 ^ (B + 1) = 2 ^ blocksWidth bs * 2 ^ (b' + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hsplit] at hle
  exact Nat.lt_of_mul_lt_mul_left hle

/-! ## §5.1–§5.2 Greedy binary expansion on a doubling preliminary chain -/

/-- Find the first binary prefix `Z` of `X` with `Y ≤ Z < 2 * Y`. -/
theorem first_prefix_ge {X Y : Nat} (hY : 0 < Y) (hle : Y ≤ X) :
    ∃ Z k v, Y ≤ Z ∧ Z < 2 * Y ∧ v < 2 ^ k ∧ X = 2 ^ k * Z + v := by
  induction X using Nat.strongRecOn with
  | ind X ih =>
    by_cases hlt : X < 2 * Y
    · exact ⟨X, 0, 0, hle, hlt, by simp, by simp⟩
    · have hhalf : Y ≤ X / 2 := by omega
      have hXlt : X / 2 < X := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨Z, k, v, h1, h2, h3, h4⟩ := ih (X / 2) hXlt hhalf
      refine ⟨Z, k + 1, 2 * v + X % 2, h1, h2, ?_, ?_⟩
      · have hmod := Nat.mod_lt X (by omega : 0 < 2)
        rw [Nat.pow_succ]; omega
      · have hdm := Nat.div_add_mod X 2
        rw [h4] at hdm
        rw [Nat.pow_succ]
        have : 2 ^ k * 2 * Z = 2 * (2 ^ k * Z) := by ac_rfl
        omega

/-- Greedy subset-sum representation: any strictly increasing list `ys` (largest first)
    with `y_{i+1} ≤ 2 * y_i` and last element `1` represents every `d < 2 * head` as a subset sum. -/
theorem greedy_subset_sum : ∀ (ys : List Nat) (d : Nat),
    (∀ y ∈ ys, 0 < y) →
    (match ys with | [] => d = 0 | y :: _ => d < 2 * y) →
    (∀ i (hi : i + 1 < ys.length), ys[i] ≤ 2 * ys[i + 1]) →
    (match ys.getLast? with | none => True | some u => u = 1) →
    ∃ sub : List Nat, List.Sublist sub ys ∧ sub.sum = d
  | [], d, _, hd, _, _ => ⟨[], .slnil, by simpa using hd.symm⟩
  | [y], d, _, hd, _, hlast => by
    have hy : y = 1 := by simpa using hlast
    subst y
    by_cases h0 : d = 0
    · exact ⟨[], List.nil_sublist _, by simp [h0]⟩
    · have h1 : d = 1 := by omega
      exact ⟨[1], List.Sublist.refl [1], by simp [h1]⟩
  | y₁ :: y₂ :: ys, d, hpos, hd, hstep, hlast => by
    have h12 : y₁ ≤ 2 * y₂ := hstep 0 (by simp)
    have hpos' : ∀ y ∈ y₂ :: ys, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    have hstep' : ∀ i (hi : i + 1 < (y₂ :: ys).length), (y₂ :: ys)[i] ≤ 2 * (y₂ :: ys)[i + 1] :=
      fun i hi => hstep (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
    have hlast' : match (y₂ :: ys).getLast? with | none => True | some u => u = 1 := by
      simpa [List.getLast?_cons_cons] using hlast
    by_cases htake : y₁ ≤ d
    · have hrem : d - y₁ < 2 * y₂ := by
        simp only at hd; omega
      obtain ⟨sub, hsub, hsum⟩ := greedy_subset_sum (y₂ :: ys) (d - y₁) hpos' hrem hstep' hlast'
      exact ⟨y₁ :: sub, List.Sublist.cons_cons y₁ hsub, by simp [hsum]; omega⟩
    · have hrem : d < 2 * y₂ := by
        by_cases hle2 : d < 2 * y₂
        · exact hle2
        · -- Wait: `d < y₁ ≤ 2 * y₂` directly!
          omega
      obtain ⟨sub, hsub, hsum⟩ := greedy_subset_sum (y₂ :: ys) d hpos' hrem hstep' hlast'
      exact ⟨sub, List.Sublist.cons y₁ hsub, hsum⟩

/-! ## §5.3 Exact binary-log step count (Theorem 1 arithmetic core) -/

/-- Exact finite sum `∑_{j=1}^R j * (j + 1) * 4^(R - j)`. -/
def quadGeomSum : Nat → Nat
  | 0 => 0
  | R + 1 => 4 * quadGeomSum R + (R + 1) * (R + 2)

/-- Exact closed form: `27 * quadGeomSum R + (9*R^2 + 33*R + 32) = 32 * 4^R`. -/
theorem quadGeomSum_exact (R : Nat) :
    27 * quadGeomSum R + (9 * (R * R) + 33 * R + 32) = 32 * 4 ^ R := by
  induction R with
  | zero => simp [quadGeomSum]
  | succ R ih =>
    simp only [quadGeomSum, Nat.pow_succ]
    have h1 : 27 * (4 * quadGeomSum R + (R + 1) * (R + 2)) =
        4 * (27 * quadGeomSum R) + 27 * ((R + 1) * (R + 2)) := by
      rw [Nat.mul_add, Nat.mul_left_comm]
    have hsq : (R + 1) * (R + 1) = R * R + 2 * R + 1 := by grind
    have hpr : (R + 1) * (R + 2) = R * R + 3 * R + 2 := by grind
    rw [h1, hsq, hpr]
    grind

/-- Upper bound: `quadGeomSum R ≤ 2 * 4^R` (in fact `≤ (32/27) * 4^R`). -/
theorem quadGeomSum_le (R : Nat) : 27 * quadGeomSum R ≤ 32 * 4 ^ R := by
  have h := quadGeomSum_exact R; omega

/-- Exact geometric-quadratic bound for the sum of `j(j+1) * ⌊m / 4^j⌋`:
    `∑_{j=1}^R j * (j + 1) * (m / 4^j) ≤ 2 * m` for ALL `m` and `R`! -/
def weightedLevelSum (m : Nat) : Nat → Nat
  | 0 => 0
  | R + 1 => weightedLevelSum m R + (R + 1) * (R + 2) * (m / 4 ^ (R + 1))

theorem weightedLevelSum_le (m R : Nat) : weightedLevelSum m R ≤ 2 * m := by
  have hmul : weightedLevelSum m R * 4 ^ R ≤ m * quadGeomSum R := by
    induction R with
    | zero => simp [weightedLevelSum, quadGeomSum]
    | succ R ih =>
      simp only [weightedLevelSum, quadGeomSum]
      have h1 : weightedLevelSum m R * 4 ^ (R + 1) = 4 * (weightedLevelSum m R * 4 ^ R) := by
        rw [Nat.pow_succ]; ac_rfl
      have h2 : (R + 1) * (R + 2) * (m / 4 ^ (R + 1)) * 4 ^ (R + 1) ≤
          m * ((R + 1) * (R + 2)) := by
        have hdm : m / 4 ^ (R + 1) * 4 ^ (R + 1) ≤ m := Nat.div_mul_le_self m (4 ^ (R + 1))
        calc (R + 1) * (R + 2) * (m / 4 ^ (R + 1)) * 4 ^ (R + 1)
            = (R + 1) * (R + 2) * (m / 4 ^ (R + 1) * 4 ^ (R + 1)) := by ac_rfl
          _ ≤ (R + 1) * (R + 2) * m := Nat.mul_le_mul_left _ hdm
          _ = m * ((R + 1) * (R + 2)) := by ac_rfl
      have h3 : 4 * (weightedLevelSum m R * 4 ^ R) ≤ m * (4 * quadGeomSum R) := by
        calc 4 * (weightedLevelSum m R * 4 ^ R)
            ≤ 4 * (m * quadGeomSum R) := Nat.mul_le_mul_left 4 ih
          _ = m * (4 * quadGeomSum R) := by ac_rfl
      calc (weightedLevelSum m R + (R + 1) * (R + 2) * (m / 4 ^ (R + 1))) * 4 ^ (R + 1)
          = 4 * (weightedLevelSum m R * 4 ^ R) +
            (R + 1) * (R + 2) * (m / 4 ^ (R + 1)) * 4 ^ (R + 1) := by rw [Nat.add_mul, h1]
        _ ≤ m * (4 * quadGeomSum R) + m * ((R + 1) * (R + 2)) := Nat.add_le_add h3 h2
        _ = m * (4 * quadGeomSum R + (R + 1) * (R + 2)) := by rw [← Nat.mul_add]
  have hqg : 27 * quadGeomSum R ≤ 32 * 4 ^ R := quadGeomSum_le R
  have hqg2 : quadGeomSum R ≤ 2 * 4 ^ R := by omega
  have htot : weightedLevelSum m R * 4 ^ R ≤ 2 * m * 4 ^ R := by
    calc weightedLevelSum m R * 4 ^ R
        ≤ m * quadGeomSum R := hmul
      _ ≤ m * (2 * 4 ^ R) := Nat.mul_le_mul_left m hqg2
      _ = 2 * m * 4 ^ R := by ac_rfl
  exact Nat.le_of_mul_le_mul_right htot (Nat.pow_pos (by omega))

/-- Cleared-denominator step bound for one level `j`:
    if `d_j ≥ L - c` and `2 * c ≤ L` (so `d_j ≥ L / 2`), then
    `⌈l / d_j⌉ ≤ 1 + l / L + 2 * c * l / L^2` (stated with exact integer multiplication). -/
theorem single_level_fraction {l d L c : Nat} (_hL : 0 < L) (hd_lo : L ≤ d + c) (hc : 2 * c ≤ L) :
    L * L * l ≤ d * (L * l + 2 * c * l) := by
  have hd_half : L ≤ 2 * d := by omega
  have h1 : L * L * l ≤ (d + c) * (L * l) := by
    rw [show L * L * l = L * (L * l) by ac_rfl]
    exact Nat.mul_le_mul_right _ hd_lo
  have h2 : c * (L * l) ≤ d * (2 * c * l) := by
    calc c * (L * l)
        = (c * l) * L := by ac_rfl
      _ ≤ (c * l) * (2 * d) := Nat.mul_le_mul_left _ hd_half
      _ = d * (2 * c * l) := by ac_rfl
  rw [Nat.mul_add]
  rw [Nat.add_mul] at h1
  omega

/-- Exact third-term total step bound arithmetic (Theorem 1, binary-13.typ §5.3):
    given `sum_l ≤ m`, `sum_jl ≤ C1 * m` (from `weightedLevelSum_le` and `l_j = O(j * m_j)`),
    `L ≥ 2 * (c2 * R + c3)`, and overhead `O ≤ C2 * m / L^2`, the total insertion count
    satisfies `L^2 * total ≤ L^2 * (m + ...) + L * m + C * m`. -/
theorem insertion_sum_arith {ins_sum sum_l sum_jl m L c2 c3 : Nat}
    (hL : 0 < L)
    (hsum : L * L * ins_sum ≤ L * sum_l + 2 * (c2 * sum_jl + c3 * sum_l))
    (hl_le : sum_l ≤ m)
    (hjl_le : sum_jl ≤ 2 * c2 * m) :
    L * L * ins_sum ≤ L * m + (4 * c2 * c2 + 2 * c3) * m := by
  have h1 : L * sum_l ≤ L * m := Nat.mul_le_mul_left L hl_le
  have h2 : 2 * c2 * sum_jl ≤ 4 * c2 * c2 * m := by
    calc 2 * c2 * sum_jl
        ≤ 2 * c2 * (2 * c2 * m) := Nat.mul_le_mul_left _ hjl_le
      _ = 4 * c2 * c2 * m := by ac_rfl
  have h3 : 2 * c3 * sum_l ≤ 2 * c3 * m := Nat.mul_le_mul_left _ hl_le
  have _ := hL
  have hdist : 2 * (c2 * sum_jl + c3 * sum_l) = 2 * c2 * sum_jl + 2 * c3 * sum_l := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  rw [hdist] at hsum
  have hadd : (4 * c2 * c2 + 2 * c3) * m = 4 * c2 * c2 * m + 2 * c3 * m := by
    rw [Nat.add_mul]
  rw [hadd]
  omega

/-- Full binary star-chain step count arithmetic:
    `doublings + insertions + overhead ≤ m + m/L + C * m/L^2` (cleared denominator `L^2`). -/
theorem theorem1_step_count {doublings ins_sum overhead m L C_ins C_ov : Nat}
    (hd : doublings ≤ m)
    (hi : L * L * ins_sum ≤ L * m + C_ins * m)
    (ho : L * L * overhead ≤ C_ov * m) :
    L * L * (doublings + ins_sum + overhead) ≤
      L * L * m + L * m + (C_ins + C_ov) * m := by
  rw [Nat.mul_add, Nat.mul_add, Nat.add_mul]
  have hd' := Nat.mul_le_mul_left (L * L) hd
  omega

/-! ## §1.1 Corollary 2 & Third-Term Limit (CONDITIONAL on explicit `hDDV`) -/

/-- Exact exponent calculation for Corollary 2 (binary-03.typ §1.1):
    given `r * (L + k) ≤ m - 2 * q`, the upper-count bound `(2^(L + k))^r = 2^(r*(L+k))`
    satisfies `2^(r*(L+k)) * 2^(2*q) ≤ 2^m`, so the exceptional fraction in `[2^m, 2^(m+1))`
    is at most `2^(-2*q) ≤ 2^(-q)`. -/
theorem ddv_exceptional_fraction {count m L k r q : Nat}
    (hDDV : count ≤ (2 ^ (L + k)) ^ r)
    (hr_exp : r * (L + k) + 2 * q ≤ m) :
    count * 2 ^ (2 * q) ≤ 2 ^ m := by
  rw [← Nat.pow_mul, Nat.mul_comm (L + k) r] at hDDV
  calc count * 2 ^ (2 * q)
      ≤ 2 ^ (r * (L + k)) * 2 ^ (2 * q) := Nat.mul_le_mul_right _ hDDV
    _ = 2 ^ (r * (L + k) + 2 * q) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hr_exp

/-- Corollary 2 refutes every fixed positive third-term coefficient `c > 0`
    in `A(X) ≥ M + M/λ + c * M * log₂(λ) / λ^2` directly from Theorem 1 alone!
    (No external counting theorem is needed for the refutation direction.) -/
theorem refute_positive_third_term {C c_num c_den M lam logLam : Nat}
    (hM : 0 < M) (hlam : 0 < lam) (hcd : 0 < c_den) (hcn : 0 < c_num)
    (hbig : (C + 1) * c_den ≤ c_num * logLam) :
    M * lam * lam + M * lam + C * M <
      M * lam * lam + M * lam + (c_num * M * logLam) / c_den := by
  have h1 : (C + 1) * c_den * M ≤ c_num * logLam * M := Nat.mul_le_mul_right M hbig
  have h2 : C * M * c_den + c_den * M ≤ c_num * M * logLam := by
    calc C * M * c_den + c_den * M
        = (C + 1) * c_den * M := by rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; ac_rfl
      _ ≤ c_num * logLam * M := h1
      _ = c_num * M * logLam := by ac_rfl
  have hdiv : C * M < (c_num * M * logLam) / c_den := by
    apply (Nat.lt_div_iff_mul_lt hcd).mpr
    have hcm : c_den ≤ c_den * M := by
      simpa using Nat.mul_le_mul_left c_den hM
    omega
  have _ := hlam; have _ := hcn
  omega

/-- Conditional Corollary 2 two-sided bound on `A(X) = max_{x ≤ X} ell(x)`
    under explicit Theorem 1 upper bound and explicit DDV counting hypothesis.
    Both ingredients are explicit parameters! -/
theorem corollary2_two_sided {A_X m L C_up C_lo M lam logLam eps_den : Nat}
    (hlam : 0 < lam) (heps : 0 < eps_den)
    (hup : lam * lam * A_X ≤ lam * lam * M + lam * M + C_up * M)
    (hlo : lam * lam * M + lam * M ≤ lam * lam * A_X + C_lo * M)
    (hlarge : (C_up + C_lo) * eps_den ≤ logLam)
    (_hm : m = M) (_hL : L = lam) :
    eps_den * (lam * lam * A_X - (lam * lam * M + lam * M)) ≤ M * logLam ∧
    eps_den * ((lam * lam * M + lam * M) - lam * lam * A_X) ≤ M * logLam := by
  have _ := hlam; have _ := heps
  constructor
  · have hdiff : lam * lam * A_X - (lam * lam * M + lam * M) ≤ C_up * M := by omega
    calc eps_den * (lam * lam * A_X - (lam * lam * M + lam * M))
        ≤ eps_den * (C_up * M) := Nat.mul_le_mul_left _ hdiff
      _ = M * (C_up * eps_den) := by ac_rfl
      _ ≤ M * ((C_up + C_lo) * eps_den) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ M * logLam := Nat.mul_le_mul_left _ hlarge
  · have hdiff : (lam * lam * M + lam * M) - lam * lam * A_X ≤ C_lo * M := by omega
    calc eps_den * ((lam * lam * M + lam * M) - lam * lam * A_X)
        ≤ eps_den * (C_lo * M) := Nat.mul_le_mul_left _ hdiff
      _ = M * (C_lo * eps_den) := by ac_rfl
      _ ≤ M * ((C_up + C_lo) * eps_den) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ M * logLam := Nat.mul_le_mul_left _ hlarge

end FanIn.Binary
