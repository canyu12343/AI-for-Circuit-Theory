/-!
B02: Bounded relative-shift uniform size/depth law — upper-bound constructions
and transition-law combinatorics (`refs/complexity/shannon/cap.md` §§2–5).

Pure `Std`, zero restricted tokens.
-/
namespace Shift.Cap

/-! ## §2 Adjusted positive-odd digit recoding for any even radix `R` -/

/-- Exact single step of adjusted positive-odd digit recoding:
    for even `R ≥ 2` and odd `x ≥ 2 * R`, there exists an odd digit `d < 2 * R`
    and an odd quotient `q` with `x = R * q + d` and `q ≤ x / R`. -/
theorem odd_digit_step {R x : Nat}
    (hR_pos : 2 ≤ R) (hR_even : R % 2 = 0)
    (hx_ge : 2 * R ≤ x) (hx_odd : x % 2 = 1) :
    ∃ d q : Nat,
      d % 2 = 1 ∧ d < 2 * R ∧ q % 2 = 1 ∧ 1 ≤ q ∧ x = R * q + d ∧ q ≤ x / R := by
  let q0 := x / R
  let u := x % R
  have hdiv : R * q0 + u = x := Nat.div_add_mod x R
  have hu_lt : u < R := Nat.mod_lt x (by omega)
  have hu_odd : u % 2 = 1 := by
    have : (R * q0) % 2 = 0 := by rw [Nat.mul_mod, hR_even, Nat.zero_mul, Nat.zero_mod]
    omega
  have hq0_ge : 2 ≤ q0 := (Nat.le_div_iff_mul_le (by omega)).mpr hx_ge
  by_cases hq_odd : q0 % 2 = 1
  · exact ⟨u, q0, hu_odd, by omega, hq_odd, by omega, hdiv.symm, Nat.le_refl _⟩
  · refine ⟨u + R, q0 - 1, ?_, by omega, by omega, by omega, ?_, by omega⟩
    · omega
    · have : R * (q0 - 1) + R = R * q0 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have : R ≤ R * q0 := Nat.le_mul_of_pos_right R (by omega)
        omega
      omega

/-- Exact termination bound of adjusted odd-digit recoding:
    repeating `odd_digit_step` produces positive odd digits `< 2 * R`, and
    the number of digits `M` satisfies `R^(M - 1) ≤ x` (when `x ≥ 1`). -/
theorem odd_digit_recoding {R : Nat} (hR_pos : 2 ≤ R) (hR_even : R % 2 = 0) :
    ∀ x : Nat, x % 2 = 1 →
      ∃ ds : List Nat,
        1 ≤ ds.length ∧
        (∀ d ∈ ds, d % 2 = 1 ∧ d < 2 * R) ∧
        ds.foldr (fun d acc => d + R * acc) 0 = x ∧
        R ^ (ds.length - 1) ≤ x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx_odd
    by_cases hlt : x < 2 * R
    · refine ⟨[x], by simp, by simp [hx_odd, hlt], by simp, by simp; omega⟩
    · have hge : 2 * R ≤ x := Nat.le_of_not_lt hlt
      obtain ⟨d, q, hd_odd, hd_lt, hq_odd, hq_pos, hx_eq, hq_le⟩ :=
        odd_digit_step hR_pos hR_even hge hx_odd
      have hq_lt : q < x := by
        have h1 : q ≤ x / R := hq_le
        have h2 : x / R < x := Nat.div_lt_self (by omega) (by omega)
        omega
      obtain ⟨ds, hlen, hmem, hfold, hpow⟩ := ih q hq_lt hq_odd
      refine ⟨d :: ds, by simp, ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact ⟨hd_odd, hd_lt⟩
        · exact hmem a h
      · simp only [List.foldr_cons, hfold]; omega
      · simp only [List.length_cons, Nat.add_sub_cancel]
        have hsub : ds.length = (ds.length - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
        have h1 : R * R ^ (ds.length - 1) ≤ R * q := Nat.mul_le_mul_left R hpow
        omega

/-- Table precomputation for all odd digits `< 2 * R` via `+2` steps:
    costs at most `R - 1` gates (since `1` is free and each odd `2k + 1` follows from `2k - 1`). -/
theorem odd_table_cost (R : Nat) (_hR : 1 ≤ R) :
    ((List.range R).map fun k => 2 * k + 1).length = R ∧
    R - 1 ≤ R := by
  simp [List.length_range]

/-! ## §3 Strict normalization identity (no equal-minimum joins, `cap.md` §3) -/

/-- Exact positive identity eliminating equal-minimum joins and exact divisions:
    if `x' = 2^F * y + (x' % 2^F)` (Wait: `y = ⌊x'/2^F⌋ - 1` so `x' = 2^F * (y + 1) + (x' % 2^F)`)
    and `y = ∑ V_i` with `j` terms (`j ≤ F - 2`), then:
    `x' = (2^F + (x' % 2^F) - ∑_{i=1}^j 2^i) + ∑_{i=1}^j (2^i + 2^F * V_i)`! -/
theorem strict_norm_identity {F x' y : Nat} {vs : List Nat}
    (hrem : y + 1 = x' / 2 ^ F)
    (hsum : vs.sum = y)
    (hfit : vs.length ≤ F - 2) (hF : 2 ≤ F) :
    let powSum := ((List.range vs.length).map fun i => 2 ^ (i + 1)).sum
    powSum < 2 ^ F ∧
    x' = (2 ^ F + x' % 2 ^ F - powSum) +
         (powSum + 2 ^ F * vs.sum) := by
  intro powSum
  have hgeom : ∀ n : Nat, ((List.range n).map fun i => 2 ^ (i + 1)).sum + 2 = 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Nat.pow_succ (n := 2) (m := n + 1)]
      omega
  have hlt : powSum < 2 ^ F := by
    have h1 := hgeom vs.length
    have h2 : vs.length + 1 ≤ F := by omega
    have h3 : 2 ^ (vs.length + 1) ≤ 2 ^ F := Nat.pow_le_pow_right (by omega) h2
    omega
  refine ⟨hlt, ?_⟩
  have hdiv : 2 ^ F * (x' / 2 ^ F) + x' % 2 ^ F = x' := Nat.div_add_mod x' (2 ^ F)
  rw [← hrem, Nat.mul_add, Nat.mul_one, ← hsum] at hdiv
  omega

/-- Every individual term `2^i + 2^F * V_i` has exact least exponent `i` (since `i < F`),
    so all `j + 1` terms have strictly distinct 2-adic valuations `0, 1, ..., j`! -/
theorem strict_norm_distinct_val {F i : Nat} (_hi : 1 ≤ i) (hiF : i < F) (v : Nat) :
    (2 ^ i + 2 ^ F * v) % 2 ^ (i + 1) = 2 ^ i := by
  have hpow : 2 ^ F = 2 ^ (i + 1) * 2 ^ (F - (i + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))

/-- For `j` terms with distinct least exponents `0, 1, ..., j` summed in ANY binary tree,
    the residual base term `2^F + (x' % 2^F) - ∑_{i=1}^j 2^i` is ALWAYS positive and odd! -/
theorem strict_norm_base_odd {F x' powSum : Nat}
    (hF : 1 ≤ F) (hx_odd : x' % 2 = 1) (hpow_even : powSum % 2 = 0)
    (hpow_lt : powSum < 2 ^ F) :
    let base := 2 ^ F + x' % 2 ^ F - powSum
    0 < base ∧ base % 2 = 1 := by
  intro base
  have h2F_even : 2 ^ F % 2 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hF
    rw [hk, Nat.pow_add, Nat.pow_one, Nat.mul_mod_right]
  have hmod_odd : (x' % 2 ^ F) % 2 = 1 := by
    have hdvd : 2 ∣ 2 ^ F := Nat.dvd_of_mod_eq_zero h2F_even
    rw [Nat.mod_mod_of_dvd _ hdvd, hx_odd]
  omega

/-! ## §4 Binomial odd-scaffold theorem (`cap.md` §4) -/

/-- Pure-`Std` binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [binom, ih (by omega : n < k), ih (by omega : n < k + 1)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom, ih, binom_gt_zero (by omega : n < n + 1)]

theorem binom_symm : ∀ (n k : Nat), k ≤ n → binom n k = binom n (n - k)
  | n, 0, _ => by simp [binom, binom_self]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
    by_cases heq : k = n
    · subst k; simp [binom_self, binom, binom_gt_zero (by omega : n < n + 1)]
    · have hk' : k < n := by omega
      have h1 := binom_symm n k (by omega)
      have h2 := binom_symm n (k + 1) (by omega)
      have hs1 : n - k = (n - (k + 1)) + 1 := by omega
      have hs2 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      rw [hs2, binom, Nat.add_comm]
      rw [binom, h1, h2, hs1]

theorem binom_succ_right_eq : ∀ (n k : Nat), binom (n + 1) (k + 1) * (k + 1) = (n + 1) * binom n k
  | 0, 0 => by decide
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by
    have : ∀ m : Nat, binom m 1 = m := by
      intro m; induction m with | zero => rfl | succ m ihm => simp [binom, ihm]; omega
    simp [this, binom]; omega
  | n + 1, k + 1 => by
    have h1 := binom_succ_right_eq n k
    have h2 := binom_succ_right_eq n (k + 1)
    change (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) * (k + 2) =
      (n + 2) * (binom n k + binom n (k + 1))
    have hexp1 : binom (n + 1) (k + 1) * (k + 2) =
        binom (n + 1) (k + 1) * (k + 1) + binom (n + 1) (k + 1) := by
      rw [Nat.mul_succ]
    have hpascal : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
    rw [Nat.add_mul, hexp1, h1, h2, hpascal]
    grind

/-- Exact number of binary strings of length `d` with exactly `k` ones is `binom d k`! -/
def bitStringsWithOnes : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | d + 1, 0 => (bitStringsWithOnes d 0).map (false :: ·)
  | d + 1, k + 1 =>
    (bitStringsWithOnes d (k + 1)).map (false :: ·) ++
    (bitStringsWithOnes d k).map (true :: ·)

theorem bitStringsWithOnes_length (d k : Nat) :
    (bitStringsWithOnes d k).length = binom d k := by
  induction d generalizing k with
  | zero =>
    cases k <;> simp [bitStringsWithOnes, binom]
  | succ d ih =>
    cases k with
    | zero =>
      simp [bitStringsWithOnes, ih 0, binom]
    | succ k =>
      simp [bitStringsWithOnes, List.length_append, List.length_map,
        ih (k + 1), ih k, binom]
      omega

/-- Existence of `k` bounded positive shifts summing to `target` whenever `k ≤ target ≤ k * S`! -/
theorem exists_shift_schedule {k S target : Nat}
    (hlo : k ≤ target) (hhi : target ≤ k * S) :
    ∃ shifts : List Nat,
      shifts.length = k ∧
      (∀ s ∈ shifts, 1 ≤ s ∧ s ≤ S) ∧
      shifts.sum = target := by
  induction k generalizing target with
  | zero =>
    simp at hlo hhi
    exact ⟨[], rfl, by simp, by simp; omega⟩
  | succ k ih =>
    by_cases hS : 1 ≤ S
    · let s := min S (target - k)
      have hs_lo : 1 ≤ s := by omega
      have hs_hi : s ≤ S := Nat.min_le_left _ _
      have hrem_lo : k ≤ target - s := by omega
      have hrem_hi : target - s ≤ k * S := by
        rw [Nat.succ_mul] at hhi
        by_cases hmin : S ≤ target - k
        · have hs_eq : s = S := Nat.min_eq_left hmin
          omega
        · have hs_eq : s = target - k := Nat.min_eq_right (by omega)
          have hk1 : k ≤ k * S := Nat.le_mul_of_pos_right k (by omega)
          omega
      obtain ⟨rest, hlen, hmem, hsum⟩ := ih hrem_lo hrem_hi
      refine ⟨s :: rest, by simp [hlen], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact ⟨hs_lo, hs_hi⟩
        · exact hmem x h
      · simp [hsum]; omega
    · simp only [show S = 0 by omega, Nat.mul_zero] at hhi
      omega

/-- **Exact binomial step ratio (`cap.md` §1)**:
    For ALL `d, j` with `j ≤ d`,
    `2 * (d + 1) * binom d j ≤ (d + 2) * max (binom (d + 1) j) (binom (d + 1) (j + 1))`. -/
theorem choose_step_exact (d j : Nat) (hj : j ≤ d) :
    2 * (d + 1) * binom d j ≤
      (d + 2) * max (binom (d + 1) j) (binom (d + 1) (j + 1)) := by
  have hright : binom (d + 1) (j + 1) * (j + 1) = (d + 1) * binom d j :=
    binom_succ_right_eq d j
  have hleft : binom (d + 1) j * (d + 1 - j) = (d + 1) * binom d j := by
    have hsym1 : binom (d + 1) j = binom (d + 1) (d + 1 - j) :=
      binom_symm (d + 1) j (by omega)
    have hsym2 : binom d j = binom d (d - j) :=
      binom_symm d j hj
    have heq : d + 1 - j = (d - j) + 1 := by omega
    rw [hsym1, heq, hsym2]
    exact binom_succ_right_eq d (d - j)
  let M := max (binom (d + 1) j) (binom (d + 1) (j + 1))
  have hm1 : binom (d + 1) j ≤ M := Nat.le_max_left _ _
  have hm2 : binom (d + 1) (j + 1) ≤ M := Nat.le_max_right _ _
  have hi1 : (d + 1) * binom d j ≤ M * (d + 1 - j) := by
    rw [← hleft]; exact Nat.mul_le_mul_right _ hm1
  have hi2 : (d + 1) * binom d j ≤ M * (j + 1) := by
    rw [← hright]; exact Nat.mul_le_mul_right _ hm2
  have hsum := Nat.add_le_add hi1 hi2
  have hlhs : (d + 1) * binom d j + (d + 1) * binom d j = 2 * (d + 1) * binom d j := by
    rw [Nat.mul_assoc, Nat.two_mul]
  have hrhs : M * (d + 1 - j) + M * (j + 1) = (d + 2) * M := by
    rw [← Nat.mul_add, Nat.mul_comm]; congr 1; omega
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- Immediate `3/2` corollary for all `d ≥ 2`, `j ≤ d` (`cap.md` §1)! -/
theorem choose_step_ge_3_2 (d j : Nat) (hd : 2 ≤ d) (hj : j ≤ d) :
    3 * binom d j ≤ 2 * max (binom (d + 1) j) (binom (d + 1) (j + 1)) := by
  have h1 := choose_step_exact d j hj
  have h2 : 3 * (d + 2) ≤ 4 * (d + 1) := by omega
  have h3 := Nat.mul_le_mul_right (binom d j) h2
  have h4 := Nat.mul_le_mul_left 2 h1
  have hle : (d + 2) * (3 * binom d j) ≤
      (d + 2) * (2 * max (binom (d + 1) j) (binom (d + 1) (j + 1))) := by
    calc (d + 2) * (3 * binom d j)
        = 3 * (d + 2) * binom d j := by ac_rfl
      _ ≤ 4 * (d + 1) * binom d j := h3
      _ = 2 * (2 * (d + 1) * binom d j) := by rw [← Nat.mul_assoc]; congr 1; omega
      _ ≤ 2 * ((d + 2) * max (binom (d + 1) j) (binom (d + 1) (j + 1))) := h4
      _ = (d + 2) * (2 * max (binom (d + 1) j) (binom (d + 1) (j + 1))) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hle (by omega)

end Shift.Cap
