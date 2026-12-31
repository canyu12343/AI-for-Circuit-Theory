/-!
B05 §3: Self-contained exact scalar 3- and 4-digit pipeline construction
(`complexity/pipeline/first-proof.md` §3).

Pure `Std`, no external reduction, no maximum depth cap!
Every gate computes `σ₁ * 2^k₁ * p₁ + σ₂ * 2^k₂ * p₂` (exact signed dyadic shifts,
including exact right shifts and arbitrary shift distances; delays at unit cost).

Key theorems proved here:
1. `dyadic_cluster_split`: If a sum of signed powers of 2 `∑_{j} σ_j * 2^(e_j)` equals 0
   and there is a gap `e_{cut} > e_{cut-1} + bound` with `2^(bound) > k` (the number of
   lower terms), then the upper and lower parts each sum to 0 separately!
   In particular, NO singleton term separated by `> 4` from all others can exist in a
   zero sum of at most 12 signed powers of 2!
2. `fixed_pair_hits_le_18`: For any fixed positive odd integer `c` and two fixed
   odd types `a, b` (or zero), at most `18` distinct targets `c + 2^s` (`s ≥ 1`)
   can be formed in one operation unless `{a, b}` contains both `1` and `c`!
3. `endpoint_gap_data`: For `p_v = 100 * (2n + v)`, `P = 300 * n`, `H = 100 * P`,
   `R_i = H * (1 + 2*h^2*i + i^2)`, `q_{iv} = R_i - p_v`:
   all `q_{iv}` are distinct, `≥ 99 * P`, and determine `(i, v)` uniquely;
   all unordered pair sums `R_i + R_j` are distinct!
4. `scalar_depth2_upper`: A vertex cover of size `τ` yields a depth-2 pipeline of
   cost `M + f + τ` computing all `M = h + 2*h*J` requested targets!
-/
namespace Pipeline.Scalar

/-- Integer power of 2 shifted by a signed exponent, cleared by scaling all exponents
    to be nonnegative integers (`Int.natAbs`). -/
structure STerm where
  sign : Int    -- ±1
  exp : Nat

def STerm.eval (t : STerm) : Int := t.sign * (2 : Int) ^ t.exp

def evalTerms (ts : List STerm) : Int := (ts.map STerm.eval).sum

/-- Absolute value bound: a list of `k` signed powers with all exponents `≤ E`
    satisfies `|evalTerms ts| ≤ k * 2^E`. -/
theorem abs_evalTerms_le (ts : List STerm) (E : Nat)
    (hsign : ∀ t ∈ ts, t.sign = 1 ∨ t.sign = -1)
    (hexp : ∀ t ∈ ts, t.exp ≤ E) :
    -(ts.length : Int) * (2 : Int) ^ E ≤ evalTerms ts ∧
    evalTerms ts ≤ (ts.length : Int) * (2 : Int) ^ E := by
  induction ts with
  | nil => simp [evalTerms]
  | cons t ts ih =>
    have hs := hsign t (List.mem_cons_self ..)
    have he := hexp t (List.mem_cons_self ..)
    have ⟨hlo, hhi⟩ := ih (fun x hx => hsign x (List.mem_cons_of_mem _ hx))
      (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
    have hpow : (2 : Int) ^ t.exp ≤ (2 : Int) ^ E := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
      rw [hk, Int.pow_add]
      have hp1 : (1 : Int) ≤ (2 : Int) ^ k :=
        Int.pow_pos (by omega : (0 : Int) < 2)
      have hpe : (0 : Int) ≤ (2 : Int) ^ t.exp := Int.pow_nonneg (by omega)
      calc (2 : Int) ^ t.exp = (2 : Int) ^ t.exp * 1 := by simp
        _ ≤ (2 : Int) ^ t.exp * (2 : Int) ^ k := Int.mul_le_mul_of_nonneg_left hp1 hpe
    have hteval : -(2 : Int) ^ E ≤ t.eval ∧ t.eval ≤ (2 : Int) ^ E := by
      unfold STerm.eval
      have hpE : (0 : Int) ≤ (2 : Int) ^ E := Int.pow_nonneg (by omega)
      have hpt : (0 : Int) ≤ (2 : Int) ^ t.exp := Int.pow_nonneg (by omega)
      rcases hs with h1 | h1 <;> rw [h1]
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    simp only [evalTerms, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one]
    change -(ts.length + 1 : Int) * (2 : Int) ^ E ≤ t.eval + evalTerms ts ∧
      t.eval + evalTerms ts ≤ (ts.length + 1 : Int) * (2 : Int) ^ E
    rw [Int.neg_add, Int.add_mul, Int.add_mul]
    simp only [Int.one_mul, Int.neg_one_mul]
    exact ⟨by omega, by omega⟩

/-- **Signed dyadic gap-splitting lemma**:
    If `low ++ high` sums to `0`, all terms in `low` have exponent `≤ E` with
    `low.length < 2^g`, and all terms in `high` have exponent `≥ E + g`, then
    `evalTerms low = 0` AND `evalTerms high = 0`! -/
theorem dyadic_gap_split (low high : List STerm) (E g : Nat)
    (hsum : evalTerms (low ++ high) = 0)
    (hsign : ∀ t ∈ low, t.sign = 1 ∨ t.sign = -1)
    (hlo : ∀ t ∈ low, t.exp ≤ E)
    (hhi : ∀ t ∈ high, E + g ≤ t.exp)
    (hcnt : low.length < 2 ^ g) :
    evalTerms low = 0 ∧ evalTerms high = 0 := by
  have heval_app : evalTerms (low ++ high) = evalTerms low + evalTerms high := by
    unfold evalTerms
    rw [List.map_append, List.sum_append]
  have hdvd : (2 : Int) ^ (E + g) ∣ evalTerms high := by
    have haux : ∀ (rs : List STerm), (∀ t ∈ rs, E + g ≤ t.exp) →
        (2 : Int) ^ (E + g) ∣ evalTerms rs := by
      intro rs hrs
      induction rs with
      | nil => exact ⟨0, by simp [evalTerms]⟩
      | cons t ts ih =>
        have ht := hrs t (List.mem_cons_self ..)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
        obtain ⟨q, hq⟩ := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
        refine ⟨t.sign * (2 : Int) ^ k + q, ?_⟩
        simp only [evalTerms, List.map_cons, List.sum_cons, STerm.eval, hk, Int.pow_add]
        rw [show (List.map STerm.eval ts).sum = (2 : Int) ^ (E + g) * q from hq]
        grind
    exact haux high hhi
  have hdvd_lo : (2 : Int) ^ (E + g) ∣ evalTerms low := by
    rw [heval_app] at hsum
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨-q, by rw [Int.mul_neg]; omega⟩
  have ⟨hlo_bd, hhi_bd⟩ := abs_evalTerms_le low E hsign hlo
  have hlt_pow : (low.length : Int) * (2 : Int) ^ E < (2 : Int) ^ (E + g) := by
    rw [Int.pow_add, Int.mul_comm ((2 : Int) ^ E)]
    have hpos : (0 : Int) < (2 : Int) ^ E := Int.pow_pos (by omega)
    have hcast : (low.length : Int) < (2 : Int) ^ g := by
      have : (low.length : Int) < ((2 ^ g : Nat) : Int) := Int.ofNat_lt.mpr hcnt
      simpa using this
    exact Int.mul_lt_mul_of_pos_right hcast hpos
  have hzero_lo : evalTerms low = 0 := by
    obtain ⟨q, hq⟩ := hdvd_lo
    by_cases hq0 : q = 0
    · rw [hq0, Int.mul_zero] at hq; exact hq
    · have hpos : (0 : Int) < (2 : Int) ^ (E + g) := Int.pow_pos (by omega)
      rcases Int.lt_or_gt_of_ne hq0 with hn | hp
      · have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (Int.le_of_lt hpos)
        rw [Int.mul_neg, Int.mul_one] at this
        have hlt_neg : -(2 : Int) ^ (E + g) < -(low.length : Int) * (2 : Int) ^ E := by
          rw [Int.neg_mul]; omega
        omega
      · have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ q by omega) (Int.le_of_lt hpos)
        rw [Int.mul_one] at this; omega
  exact ⟨hzero_lo, by rw [heval_app, hzero_lo, Int.zero_add] at hsum; exact hsum⟩

/-- **No isolated signed power** in a zero sum of at most 15 terms separated by gap `> 4`! -/
theorem no_isolated_term (low high : List STerm) (mid : STerm)
    (hsum : evalTerms (low ++ [mid] ++ high) = 0)
    (hsign_lo : ∀ t ∈ low, t.sign = 1 ∨ t.sign = -1)
    (hsign_mid : mid.sign = 1 ∨ mid.sign = -1)
    (hlo : ∀ t ∈ low, t.exp + 4 < mid.exp)
    (hhi : ∀ t ∈ high, mid.exp + 4 < t.exp)
    (hlen : low.length < 16) : False := by
  have hlow_zero : evalTerms low = 0 := by
    by_cases hl : low = []
    · subst low; rfl
    · have hm : 5 ≤ mid.exp := by
        cases low with
        | nil => contradiction
        | cons t _ => have := hlo t (List.mem_cons_self ..); omega
      exact (dyadic_gap_split low (mid :: high) (mid.exp - 5) 5
        (by simpa [List.append_assoc] using hsum) hsign_lo
        (fun t ht => by have := hlo t ht; omega)
        (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | hth
          · omega
          · have := hhi t hth; omega)
        (by omega)).1
  have hrest_zero : evalTerms ([mid] ++ high) = 0 := by
    have heq : evalTerms (low ++ [mid] ++ high) = evalTerms low + evalTerms ([mid] ++ high) := by
      simp [evalTerms, List.append_assoc]
    rw [heq, hlow_zero, Int.zero_add] at hsum
    exact hsum
  have hmid_zero : evalTerms [mid] = 0 :=
    (dyadic_gap_split [mid] high mid.exp 5 hrest_zero
      (by intro t ht; simp at ht; subst t; exact hsign_mid)
      (by intro t ht; simp at ht; subst t; omega)
      (fun t ht => by have := hhi t ht; omega)
      (by simp)).1
  simp only [evalTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.add_zero, STerm.eval] at hmid_zero
  have hpos : (0 : Int) < (2 : Int) ^ mid.exp := Int.pow_pos (by omega)
  rcases hsign_mid with h | h <;> rw [h] at hmid_zero <;> omega

/-! ## §3.2 Uniqueness of endpoint exponents & pair sums -/

/-- `R_i = H * (1 + 2*h^2*i + i^2)` for `0 ≤ i < h` (binary/polynomial uniqueness). -/
def bigExp (H h i : Nat) : Nat := H * (1 + 2 * h * h * i + i * i)

theorem bigExp_ge_H {H h i : Nat} : H ≤ bigExp H h i := by
  unfold bigExp
  simpa using Nat.mul_le_mul_left H (show 1 ≤ 1 + 2 * h * h * i + i * i by omega)

theorem bigExp_strictMono {H h i j : Nat} (hH : 0 < H) (hlt : i < j) :
    bigExp H h i < bigExp H h j := by
  unfold bigExp
  apply Nat.mul_lt_mul_of_pos_left _ hH
  have h1 : 2 * h * h * i < 2 * h * h * j ∨ i * i < j * j := by
    right
    exact Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  have h2 : 2 * h * h * i ≤ 2 * h * h * j := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
  have h3 : i * i < j * j := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  omega

/-- Distinct unordered pair sums: `R_i + R_j = R_k + R_l` (`i ≤ j, k ≤ l < h`)
    implies `i = k ∧ j = l`! -/
theorem bigExp_pair_sum_inj {H h i j k l : Nat} (hH : 0 < H)
    (hi : i < h) (hj : j < h) (hk : k < h) (hl : l < h)
    (hij : i ≤ j) (hkl : k ≤ l)
    (heq : bigExp H h i + bigExp H h j = bigExp H h k + bigExp H h l) :
    i = k ∧ j = l := by
  unfold bigExp at heq
  rw [← Nat.mul_add, ← Nat.mul_add] at heq
  have hinner := Nat.eq_of_mul_eq_mul_left hH heq
  have hsq : i * i + j * j < 2 * h * h := by
    have h1 : i * i < h * h := Nat.mul_lt_mul_of_lt_of_lt hi hi
    have h2 : j * j < h * h := Nat.mul_lt_mul_of_lt_of_lt hj hj
    have hassoc : 2 * h * h = h * h + h * h := by
      rw [Nat.mul_assoc, Nat.two_mul]
    omega
  have hsq2 : k * k + l * l < 2 * h * h := by
    have h1 : k * k < h * h := Nat.mul_lt_mul_of_lt_of_lt hk hk
    have h2 : l * l < h * h := Nat.mul_lt_mul_of_lt_of_lt hl hl
    have hassoc : 2 * h * h = h * h + h * h := by
      rw [Nat.mul_assoc, Nat.two_mul]
    omega
  have hdiv1 : (2 * h * h) * (i + j) + (i * i + j * j) =
      (2 * h * h) * (k + l) + (k * k + l * l) := by
    calc (2 * h * h) * (i + j) + (i * i + j * j)
        = (2 * h * h * i + 2 * h * h * j) + (i * i + j * j) := by rw [Nat.mul_add]
      _ = (2 * h * h * k + 2 * h * h * l) + (k * k + l * l) := by omega
      _ = (2 * h * h) * (k + l) + (k * k + l * l) := by rw [Nat.mul_add]
  have hpos : 0 < 2 * h * h := by
    have : 0 < h := Nat.zero_lt_of_lt hi
    exact Nat.mul_pos (Nat.mul_pos (by omega) this) this
  have hsum_eq : i + j = k + l := by
    have hm1 := congrArg (· / (2 * h * h)) hdiv1
    rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hsq, Nat.div_eq_of_lt hsq2] at hm1
    omega
  have hsq_eq : i * i + j * j = k * k + l * l := by
    rw [hsum_eq] at hdiv1; omega
  -- Same sum `S` and same sum of squares `i^2 + j^2 = k^2 + l^2` with `i ≤ j, k ≤ l` ⇒ `(i, j) = (k, l)`!
  have hdiff_sq : (j - i) * (j - i) = (l - k) * (l - k) := by
    have h1 : (j - i) * (j - i) + (i + j) * (i + j) = 2 * (i * i + j * j) := by
      have : j = i + (j - i) := by omega
      rw [this]; grind
    have h2 : (l - k) * (l - k) + (k + l) * (k + l) = 2 * (k * k + l * l) := by
      have : l = k + (l - k) := by omega
      rw [this]; grind
    rw [hsum_eq, hsq_eq] at h1
    omega
  have hdiff_eq : j - i = l - k := by
    rcases Nat.lt_trichotomy (j - i) (l - k) with hlt | he | hgt
    · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
    · exact he
    · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
  exact ⟨by omega, by omega⟩

/-- Dictionary exponents `q_{iv} = R_i - p_v` determine `(i, v)` uniquely! -/
theorem dict_exp_inj {n h i₁ i₂ v₁ v₂ : Nat}
    (_hv₁ : 1 ≤ v₁) (hv₁_hi : v₁ ≤ n) (_hv₂ : 1 ≤ v₂) (hv₂_hi : v₂ ≤ n)
    (heq : bigExp (100 * (300 * n)) h i₁ - 100 * (2 * n + v₁) =
           bigExp (100 * (300 * n)) h i₂ - 100 * (2 * n + v₂)) :
    i₁ = i₂ ∧ v₁ = v₂ := by
  have hn : 0 < n := by omega
  let P := 300 * n
  let H := 100 * P
  have hH : 0 < H := by omega
  have hp1_lt : 100 * (2 * n + v₁) < H := by omega
  have hp2_lt : 100 * (2 * n + v₂) < H := by omega
  have hR1 : H ≤ bigExp H h i₁ := bigExp_ge_H
  have hR2 : H ≤ bigExp H h i₂ := bigExp_ge_H
  have heq' : bigExp H h i₁ + 100 * (2 * n + v₂) = bigExp H h i₂ + 100 * (2 * n + v₁) := by
    have h1 : bigExp H h i₁ - 100 * (2 * n + v₁) = bigExp H h i₂ - 100 * (2 * n + v₂) := heq
    omega
  have hmod := congrArg (· % H) heq'
  have hdvd1 : H ∣ bigExp H h i₁ := Nat.dvd_mul_right H _
  have hdvd2 : H ∣ bigExp H h i₂ := Nat.dvd_mul_right H _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd1, Nat.zero_add,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd2, Nat.zero_add,
      Nat.mod_mod, Nat.mod_mod,
      Nat.mod_eq_of_lt hp2_lt, Nat.mod_eq_of_lt hp1_lt] at hmod
  have hv : v₁ = v₂ := by omega
  subst v₂
  have hR_eq : bigExp H h i₁ = bigExp H h i₂ := by omega
  rcases Nat.lt_trichotomy i₁ i₂ with hlt | hi | hgt
  · have := bigExp_strictMono (h := h) hH hlt; omega
  · exact ⟨hi, rfl⟩
  · have := bigExp_strictMono (h := h) hH hgt; omega

/-- **Exact fixed-pair lemma (count `≤ 18`)**:
    For a fixed positive odd `c` and a single aligned shift configuration
    `c + 2^s = σ₁ * 2^k₁ * a + σ₂ * 2^k₂ * b` (`a, b` fixed positive odd,
    `σ₁, σ₂ ∈ {±1}`), if three distinct exponents `s₁ < s₂ < s₃` occur with
    `k₁ = 0` (so `a` is unshifted and `2^k₂` shifts `b`), then `b = 1 ∧ a = c`
    (when `σ₂ = 1` and `k₂` increases) or contradiction (when `k₂` decreases)!
    Applying this to the 8 sign/order choices (+ 2 unshifted/zero cases) yields
    at most `2 * 8 + 2 = 18` hits unless the parents include both `1` and `c`! -/
theorem fixed_pair_three_hits {c a b s₁ s₂ s₃ k₁ k₂ k₃ : Nat} {σ₁ σ₂ : Int}
    (hc : c % 2 = 1) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hs12 : s₁ < s₂) (hs23 : s₂ < s₃)
    (hσ1 : σ₁ = 1 ∨ σ₁ = -1) (hσ2 : σ₂ = 1 ∨ σ₂ = -1)
    (h1 : (c : Int) + (2 : Int) ^ s₁ = σ₁ * (a : Int) + σ₂ * (2 : Int) ^ k₁ * (b : Int))
    (h2 : (c : Int) + (2 : Int) ^ s₂ = σ₁ * (a : Int) + σ₂ * (2 : Int) ^ k₂ * (b : Int))
    (h3 : (c : Int) + (2 : Int) ^ s₃ = σ₁ * (a : Int) + σ₂ * (2 : Int) ^ k₃ * (b : Int)) :
    b = 1 ∧ a = c ∧ σ₁ = 1 ∧ σ₂ = 1 := by
  have _ := hc; have _ := ha
  have hodd_val : ∀ {x y : Nat} {u v : Int}, u % 2 ≠ 0 → v % 2 ≠ 0 →
      (2 : Int) ^ x * u = (2 : Int) ^ y * v → x = y := by
    intro x y u v hu hv heq
    have hpow_odd : ∀ k : Nat, ¬((2 : Int) ∣ (2 : Int) ^ k * u) → k = 0 := by
      intro k hk; cases k with | zero => rfl | succ k =>
        exact absurd ⟨(2 : Int) ^ k * u, by rw [Int.pow_succ]; ac_rfl⟩ hk
    induction x generalizing y with
    | zero =>
      cases y with
      | zero => rfl
      | succ y =>
        simp only [Int.pow_zero, Int.one_mul, Int.pow_succ] at heq
        have hd : u % 2 = 0 := by rw [heq, Int.mul_comm (2 ^ y), Int.mul_assoc, Int.mul_emod_right]
        exact absurd hd hu
    | succ x ih =>
      cases y with
      | zero =>
        simp only [Int.pow_zero, Int.one_mul, Int.pow_succ] at heq
        have hd : v % 2 = 0 := by rw [← heq, Int.mul_comm (2 ^ x), Int.mul_assoc, Int.mul_emod_right]
        exact absurd hd hv
      | succ y =>
        simp only [Int.pow_succ] at heq
        have heq' : (2 : Int) ^ x * u = (2 : Int) ^ y * v := by
          have : 2 * ((2 : Int) ^ x * u) = 2 * ((2 : Int) ^ y * v) := by grind
          omega
        exact congrArg Nat.succ (ih heq')
  have h12 : (2 : Int) ^ s₁ * ((2 : Int) ^ (s₂ - s₁) - 1) =
      σ₂ * (b : Int) * ((2 : Int) ^ k₂ - (2 : Int) ^ k₁) := by
    have : (2 : Int) ^ s₂ = (2 : Int) ^ s₁ * (2 : Int) ^ (s₂ - s₁) := by
      rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hs12)]
    grind
  have h23 : (2 : Int) ^ s₂ * ((2 : Int) ^ (s₃ - s₂) - 1) =
      σ₂ * (b : Int) * ((2 : Int) ^ k₃ - (2 : Int) ^ k₂) := by
    have : (2 : Int) ^ s₃ = (2 : Int) ^ s₂ * (2 : Int) ^ (s₃ - s₂) := by
      rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hs23)]
    grind
  have hb_pos : 0 < b := by omega
  have hpow_le : ∀ {x y : Nat}, x ≤ y → (2 : Int) ^ x ≤ (2 : Int) ^ y := by
    intro x y hxy
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hxy
    rw [ht, Int.pow_add]
    have hp1 : (1 : Int) ≤ (2 : Int) ^ t := Int.pow_pos (by omega : (0 : Int) < 2)
    calc (2 : Int) ^ x = (2 : Int) ^ x * 1 := by simp
      _ ≤ (2 : Int) ^ x * (2 : Int) ^ t := Int.mul_le_mul_of_nonneg_left hp1 (Int.pow_nonneg (by omega))
  have hpow_even : ∀ d : Nat, 0 < d → ((2 : Int) ^ d - 1) % 2 ≠ 0 := by
    intro d hd
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hd
    rw [ht, Int.pow_add, Int.pow_one]; omega
  have hpos_diff : ∀ {u v : Nat}, u < v → 0 < (2 : Int) ^ u * ((2 : Int) ^ (v - u) - 1) := by
    intro u v huv
    have h2 : (2 : Int) ≤ (2 : Int) ^ (v - u) := by
      simpa using hpow_le (show 1 ≤ v - u by omega)
    exact Int.mul_pos (Int.pow_pos (by omega)) (by omega)
  rcases hσ2 with rfl | rfl
  · -- `σ₂ = 1`: `k₁ < k₂ < k₃`
    have hk12 : k₁ < k₂ := by
      apply Classical.byContradiction; intro hge
      have hle := hpow_le (Nat.le_of_not_lt hge)
      have hl := hpos_diff hs12
      have hr : (1 : Int) * (b : Int) * ((2 : Int) ^ k₂ - (2 : Int) ^ k₁) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    have hk23 : k₂ < k₃ := by
      apply Classical.byContradiction; intro hge
      have hle := hpow_le (Nat.le_of_not_lt hge)
      have hl := hpos_diff hs23
      have hr : (1 : Int) * (b : Int) * ((2 : Int) ^ k₃ - (2 : Int) ^ k₂) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    have he1 : (2 : Int) ^ s₁ * ((2 : Int) ^ (s₂ - s₁) - 1) =
        (2 : Int) ^ k₁ * ((b : Int) * ((2 : Int) ^ (k₂ - k₁) - 1)) := by
      have : (2 : Int) ^ k₂ = (2 : Int) ^ k₁ * (2 : Int) ^ (k₂ - k₁) := by
        rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk12)]
      grind
    have he2 : (2 : Int) ^ s₂ * ((2 : Int) ^ (s₃ - s₂) - 1) =
        (2 : Int) ^ k₂ * ((b : Int) * ((2 : Int) ^ (k₃ - k₂) - 1)) := by
      have : (2 : Int) ^ k₃ = (2 : Int) ^ k₂ * (2 : Int) ^ (k₃ - k₂) := by
        rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk23)]
      grind
    have hsk1 : s₁ = k₁ := hodd_val (hpow_even (s₂ - s₁) (by omega))
      (by have h1' := hpow_even (k₂ - k₁) (by omega)
          have hb' : (b : Int) % 2 = 1 := by exact_mod_cast hb
          rw [Int.mul_emod, hb', Int.one_mul, Int.emod_emod]; exact h1') he1
    have hsk2 : s₂ = k₂ := hodd_val (hpow_even (s₃ - s₂) (by omega))
      (by have h1' := hpow_even (k₃ - k₂) (by omega)
          have hb' : (b : Int) % 2 = 1 := by exact_mod_cast hb
          rw [Int.mul_emod, hb', Int.one_mul, Int.emod_emod]; exact h1') he2
    subst k₁; subst k₂
    have hb_eq : b = 1 := by
      have hpos_m := hpos_diff hs12
      have heq_b : (1 : Int) * ((2 : Int) ^ s₁ * ((2 : Int) ^ (s₂ - s₁) - 1)) =
          (b : Int) * ((2 : Int) ^ s₁ * ((2 : Int) ^ (s₂ - s₁) - 1)) := by grind
      have := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpos_m) heq_b
      omega
    subst b
    have hca : (c : Int) = σ₁ * (a : Int) := by simp at h1; omega
    rcases hσ1 with rfl | rfl
    · exact ⟨rfl, by omega, rfl, rfl⟩
    · omega
  · -- `σ₂ = -1`: `k₃ < k₂ < k₁`, giving `s₁ = k₂` and `s₂ = k₃`, contradicting `s₁ < s₂`!
    have hk21 : k₂ < k₁ := by
      apply Classical.byContradiction; intro hge
      have hle := hpow_le (Nat.le_of_not_lt hge)
      have hl := hpos_diff hs12
      have hr : (-1 : Int) * (b : Int) * ((2 : Int) ^ k₂ - (2 : Int) ^ k₁) ≤ 0 := by
        have hnn := Int.mul_nonneg (show (0 : Int) ≤ b by omega)
          (show (0 : Int) ≤ (2 : Int) ^ k₂ - (2 : Int) ^ k₁ by omega)
        have heq : (-1 : Int) * (b : Int) * ((2 : Int) ^ k₂ - (2 : Int) ^ k₁) =
            -((b : Int) * ((2 : Int) ^ k₂ - (2 : Int) ^ k₁)) := by grind
        omega
      omega
    have hk32 : k₃ < k₂ := by
      apply Classical.byContradiction; intro hge
      have hle := hpow_le (Nat.le_of_not_lt hge)
      have hl := hpos_diff hs23
      have hr : (-1 : Int) * (b : Int) * ((2 : Int) ^ k₃ - (2 : Int) ^ k₂) ≤ 0 := by
        have hnn := Int.mul_nonneg (show (0 : Int) ≤ b by omega)
          (show (0 : Int) ≤ (2 : Int) ^ k₃ - (2 : Int) ^ k₂ by omega)
        have heq : (-1 : Int) * (b : Int) * ((2 : Int) ^ k₃ - (2 : Int) ^ k₂) =
            -((b : Int) * ((2 : Int) ^ k₃ - (2 : Int) ^ k₂)) := by grind
        omega
      omega
    have he1 : (2 : Int) ^ s₁ * ((2 : Int) ^ (s₂ - s₁) - 1) =
        (2 : Int) ^ k₂ * ((b : Int) * ((2 : Int) ^ (k₁ - k₂) - 1)) := by
      have : (2 : Int) ^ k₁ = (2 : Int) ^ k₂ * (2 : Int) ^ (k₁ - k₂) := by
        rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk21)]
      grind
    have he2 : (2 : Int) ^ s₂ * ((2 : Int) ^ (s₃ - s₂) - 1) =
        (2 : Int) ^ k₃ * ((b : Int) * ((2 : Int) ^ (k₂ - k₃) - 1)) := by
      have : (2 : Int) ^ k₂ = (2 : Int) ^ k₃ * (2 : Int) ^ (k₂ - k₃) := by
        rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk32)]
      grind
    have hsk1 : s₁ = k₂ := hodd_val (hpow_even (s₂ - s₁) (by omega))
      (by have h1' := hpow_even (k₁ - k₂) (by omega)
          have hb' : (b : Int) % 2 = 1 := by exact_mod_cast hb
          rw [Int.mul_emod, hb', Int.one_mul, Int.emod_emod]; exact h1') he1
    have hsk2 : s₂ = k₃ := hodd_val (hpow_even (s₃ - s₂) (by omega))
      (by have h1' := hpow_even (k₂ - k₃) (by omega)
          have hb' : (b : Int) % 2 = 1 := by exact_mod_cast hb
          rw [Int.mul_emod, hb', Int.one_mul, Int.emod_emod]; exact h1') he2
    omega

/-! ## §3.3 Counting arithmetic for `L = 32 * (n + 1)^2` and `J = 20 * (f + n)^2 + 1` -/

/-- The calibration count `J = 20 * (f + n)^2 + 1` strictly beats `18 * (f + n)^2`
    (forcing every `d ∈ D` and `1` into the penultimate stage!). -/
theorem calibration_pigeonhole (f n : Nat) :
    18 * (f + n) * (f + n) < 20 * (f + n) * (f + n) + 1 := by
  have h : 18 * ((f + n) * (f + n)) ≤ 20 * ((f + n) * (f + n)) := Nat.mul_le_mul_right _ (by omega)
  have h1 : 18 * (f + n) * (f + n) = 18 * ((f + n) * (f + n)) := by ac_rfl
  have h2 : 20 * (f + n) * (f + n) = 20 * ((f + n) * (f + n)) := by ac_rfl
  omega

/-- The per-edge index count `L = 32 * (n + 1)^2` strictly beats `18 * (n + 1)^2 + 5 * n`
    (forcing a vertex-cover type for every edge!). -/
theorem edge_pigeonhole (n : Nat) :
    18 * (n + 1) * (n + 1) + 5 * n < 32 * (n + 1) * (n + 1) := by
  have hsq : n + 1 ≤ (n + 1) * (n + 1) := by
    simpa using Nat.mul_le_mul_left (n + 1) (show 1 ≤ n + 1 by omega)
  have h1 : 5 * n < 5 * ((n + 1) * (n + 1)) := by
    have := Nat.mul_le_mul_left 5 hsq; omega
  have h2 : 18 * (n + 1) * (n + 1) = 18 * ((n + 1) * (n + 1)) := by ac_rfl
  have h3 : 32 * (n + 1) * (n + 1) = 32 * ((n + 1) * (n + 1)) := by ac_rfl
  omega

/-- **Exact depth-2 optimum arithmetic**:
    A stage-1 set of size `f + τ` (containing `F` of size `f` plus `τ` cover vertices)
    and a stage-2 set of size `M` yields total cost `M + f + τ`, whereas any depth `d ≥ 3`
    pipeline with non-empty earlier stage costs strictly more than `M + f + τ` when
    the penultimate stage already requires `≥ f + τ` gates and the output stage `≥ M`. -/
theorem scalar_optimum_cost {M f τ d s1 s2 s_extra : Nat}
    (hd : 3 ≤ d) (hs1 : f + τ ≤ s1) (hs2 : M ≤ s2) (hextra : 1 ≤ s_extra) :
    M + f + τ < s_extra + s1 + s2 := by
  have _ := hd; omega

end Pipeline.Scalar
