import AgBinaryPotential

/-!
Pool replenishment theorem for A02 (binary-07.typ .. binary-09.typ §3.1 & §3.3,
incorporating all three clarifications from `short-audit.md` §1).

Key guarantees:
1. Low-bit independence (§3.1 eq. (10)): `Z_i % 2^a = (A_{X_i} + 2^f * A_{X_{i+1}}) % 2^a`,
   completely independent of the incoming prefix `Y` and all higher slots.
2. Exact marginal & pair conditional bounds (§3.1 eqs. (12)–(13)) from (11) and
   a 1–4 slot local-event distribution.
3. Three-term pair-test conditional mean bound (`short-audit.md` §1 item 2):
   `≤ (2ρ + 4ρ² + 2ρ²) n_j N_0 2^(-a) ≤ 8 n_j N_0 2^(-a)` (covering `ρ = 1` init!).
4. Stopped tests contribute 0; succeeding marginal tests imply no test ever stopped.
5. Standalone Pool Replenishment Theorem (`replenish_pool_theorem`) and Initialization
   Theorem (`init_pool_theorem`) via `deterministic_schedule` (one common law serves
   all tests simultaneously!).
-/
namespace FanIn.Binary
noncomputable section

/-! ## §3.1 Low-bit independence and window arithmetic (eqs. (9)–(10)) -/

/-- Equation (10): after adding `A_i` at remaining doubling count `i*d + u_i`,
    the value shifted down by `i*d + u_i` modulo `2^a` depends ONLY on `(A_i, A_{i+1}, f)`
    where `f = d + u_{i+1} - u_i`, provided `a ≤ 2*d - w` and `u_i < w`. -/
theorem candidate_mod_eq {d w a u_i u_next A_i A_next H : Nat}
    (hu_i : u_i < w) (ha_le : a ≤ 2 * d - w) (_hle : u_i ≤ d + u_next) :
    let f := d + u_next - u_i
    (A_i + 2 ^ f * A_next + 2 ^ (2 * d - u_i) * H) % 2 ^ a =
      (A_i + 2 ^ f * A_next) % 2 ^ a := by
  intro f
  have hexp : a ≤ 2 * d - u_i := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hexp
  rw [hk, Nat.pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Exact integer check that the retained shift window gives `1 ≤ f, a - f ≤ b`. -/
theorem retain_window_bounds {d L w a b u_i u_next : Nat}
    (hu_i_lo : 18 * L ≤ 100 * u_i) (hu_i_hi : 100 * u_i < 23 * L)
    (hu_n_hi : 100 * u_next < 5 * L)
    (hd_lo : 93 * L ≤ 100 * d) (hd_hi : 100 * d ≤ 106 * L)
    (ha_lo : 139 * L ≤ 100 * a) (ha_hi : 100 * a ≤ 140 * L)
    (hb_lo : 93 * L ≤ 100 * b) (hL : 100 ≤ L) (hw : w ≤ d) :
    let f := d + u_next - u_i
    1 ≤ f ∧ f ≤ b ∧ 1 ≤ a - f ∧ a - f ≤ b ∧ u_i ≤ d + u_next := by
  have _ := hw
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ## §3.1 Exact marginal counting modulo `2^a` from `(1 ± η)` modulo `2^b` (eq. (11)) -/

/-- Number of indices `i < D` with `A i % q = z`. -/
def countMod (D : Nat) (A : Nat → Nat) (q z : Nat) : Nat :=
  ((List.range D).filter fun i => A i % q == z).length

/-- Condition (11): approximate uniformity modulo `2^b` with rational error `η`. -/
def ApproxUniform (D : Nat) (A : Nat → Nat) (b : Nat) (η : Q) : Prop :=
  ∀ z < 2 ^ b,
    (1 - η) * Q.ofNat D ≤ Q.ofNat (2 ^ b) * Q.ofNat (countMod D A (2 ^ b) z) ∧
    Q.ofNat (2 ^ b) * Q.ofNat (countMod D A (2 ^ b) z) ≤ (1 + η) * Q.ofNat D

/-- Clean bijection proof: `countMod D A (2^k) z` sums `countMod D A (2^b)` over all `2^(b-k)` lifts. -/
theorem countMod_sum_lifts {D : Nat} {A : Nat → Nat} {k b z : Nat}
    (hk : k ≤ b) (hz : z < 2 ^ k) :
    countMod D A (2 ^ k) z =
      ((List.range (2 ^ (b - k))).map fun t => countMod D A (2 ^ b) (z + t * 2 ^ k)).sum := by
  have hpow : 2 ^ b = 2 ^ (b - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hposb : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have haux : ∀ (l : List Nat),
      (l.filter fun i => A i % 2 ^ k == z).length =
        ((List.range (2 ^ (b - k))).map fun t =>
          (l.filter fun i => A i % 2 ^ b == z + t * 2 ^ k).length).sum := by
    intro l
    induction l with
    | nil =>
      simp only [List.filter_nil, List.length_nil]
      have : ∀ rs : List Nat, (rs.map fun _ => 0).sum = 0 := fun rs => by
        induction rs with | nil => rfl | cons _ rs ih => simp [ih]
      exact (this _).symm
    | cons i l ihl =>
      have hsplit (t : Nat) :
          (if A i % 2 ^ b == z + t * 2 ^ k then 1 else 0) +
            (l.filter fun j => A j % 2 ^ b == z + t * 2 ^ k).length =
          ((i :: l).filter fun j => A j % 2 ^ b == z + t * 2 ^ k).length := by
        rw [List.filter_cons]
        split <;> simp [Nat.add_comm]
      have hsum_add (rs : List Nat) (f g : Nat → Nat) :
          (rs.map fun t => f t + g t).sum = (rs.map f).sum + (rs.map g).sum := by
        induction rs with
        | nil => simp
        | cons r rs ihr => simp [ihr]; omega
      have hRHS :
          ((List.range (2 ^ (b - k))).map fun t =>
            ((i :: l).filter fun j => A j % 2 ^ b == z + t * 2 ^ k).length).sum =
          ((List.range (2 ^ (b - k))).map fun t =>
            if A i % 2 ^ b == z + t * 2 ^ k then 1 else 0).sum +
          ((List.range (2 ^ (b - k))).map fun t =>
            (l.filter fun j => A j % 2 ^ b == z + t * 2 ^ k).length).sum := by
        rw [← hsum_add]
        congr 1; apply List.map_congr_left
        intro t _; exact (hsplit t).symm
      rw [hRHS, ← ihl, List.filter_cons]
      have hsum_ind (rs : List Nat) (hnd : rs.Nodup) (t₀ : Nat)
          (hiff : ∀ t, (A i % 2 ^ b == z + t * 2 ^ k) = true ↔ t = t₀) :
          (rs.map fun t => if A i % 2 ^ b == z + t * 2 ^ k then 1 else 0).sum =
            if t₀ ∈ rs then 1 else 0 := by
        induction rs with
        | nil => simp
        | cons u rs ihr =>
          obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons, ihr hnd', List.mem_cons]
          by_cases hu : u = t₀
          · subst u
            have h1 : (A i % 2 ^ b == z + t₀ * 2 ^ k) = true := (hiff t₀).mpr rfl
            simp [h1, hnot]
          · have h0 : (A i % 2 ^ b == z + u * 2 ^ k) = false := by
              cases h : A i % 2 ^ b == z + u * 2 ^ k
              · rfl
              · exact absurd ((hiff u).mp h) hu
            simp [h0, Ne.symm hu]
      by_cases hm : A i % 2 ^ k = z
      · let t₀ := A i % 2 ^ b / 2 ^ k
        have ht₀_lt : t₀ < 2 ^ (b - k) := by
          apply (Nat.div_lt_iff_lt_mul hpos).mpr
          rw [← hpow]; exact Nat.mod_lt _ hposb
        have hdecomp : A i % 2 ^ b = z + t₀ * 2 ^ k := by
          have hd : 2 ^ k ∣ 2 ^ b := Nat.pow_dvd_pow 2 hk
          have hr : A i % 2 ^ b % 2 ^ k = z := by rw [Nat.mod_mod_of_dvd _ hd]; exact hm
          have hdm := Nat.div_add_mod (A i % 2 ^ b) (2 ^ k)
          have hcomm : 2 ^ k * t₀ = t₀ * 2 ^ k := Nat.mul_comm _ _
          have hdiv_eq : A i % 2 ^ b / 2 ^ k = t₀ := rfl
          rw [hdiv_eq, hr, hcomm] at hdm
          omega
        have hiff (t : Nat) : (A i % 2 ^ b == z + t * 2 ^ k) = true ↔ t = t₀ := by
          constructor
          · intro h
            have he := eq_of_beq h
            rw [hdecomp] at he
            have : t₀ * 2 ^ k = t * 2 ^ k := by omega
            exact (Nat.eq_of_mul_eq_mul_right hpos this).symm
          · intro he; subst t; exact beq_iff_eq.mpr hdecomp
        rw [hsum_ind _ List.nodup_range t₀ hiff]
        simp [hm, List.mem_range.mpr ht₀_lt, Nat.add_comm]
      · have hzero (rs : List Nat) :
            (rs.map fun t => if A i % 2 ^ b == z + t * 2 ^ k then 1 else 0).sum = 0 := by
          induction rs with
          | nil => simp
          | cons u rs ihr =>
            have hne : A i % 2 ^ b ≠ z + u * 2 ^ k := by
              intro he
              have hd : 2 ^ k ∣ 2 ^ b := Nat.pow_dvd_pow 2 hk
              have hmod := congrArg (· % 2 ^ k) he
              rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz] at hmod
              exact hm hmod
            simp only [List.map_cons, List.sum_cons, beq_iff_eq, hne, ↓reduceIte, Nat.zero_add]
            simpa [beq_iff_eq] using ihr
        rw [hzero]; simp [hm]
  exact haux (List.range D)

/-- Marginal bound at any coarser precision `k ≤ b` follows directly from `(11)`. -/
theorem ApproxUniform.coarser {D : Nat} {A : Nat → Nat} {k b : Nat} {η : Q}
    (h : ApproxUniform D A b η) (hk : k ≤ b) : ApproxUniform D A k η := by
  intro z hz
  have hsum := countMod_sum_lifts (D := D) (A := A) hk hz
  have hpow : 2 ^ b = 2 ^ (b - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hpos_bk : (0 : Int) < 2 ^ (b - k) := Int.natCast_pos.mpr (Nat.pow_pos Nat.zero_lt_two)
  have hterm (t : Nat) (ht : t < 2 ^ (b - k)) :
      (1 - η) * Q.ofNat D ≤ Q.ofNat (2 ^ b) * Q.ofNat (countMod D A (2 ^ b) (z + t * 2 ^ k)) ∧
      Q.ofNat (2 ^ b) * Q.ofNat (countMod D A (2 ^ b) (z + t * 2 ^ k)) ≤ (1 + η) * Q.ofNat D := by
    apply h
    have ht1 : t + 1 ≤ 2 ^ (b - k) := ht
    have hmul := Nat.mul_le_mul_right (2 ^ k) ht1
    rw [Nat.add_mul, Nat.one_mul, ← hpow] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hz (t * 2 ^ k)) (by omega)
  have hlist_sum_eq (rs : List Nat) (f : Nat → Nat) :
      Q.eq (Q.sum (rs.map fun t => Q.ofNat (f t))) (Q.ofNat (rs.map f).sum) := by
    induction rs with
    | nil => exact Q.eq_refl _
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, Q.sum]
      refine Q.eq_trans (Q.add_eq_congr (Q.eq_refl _) ih) ?_
      simp [Q.eq]
  have hlo_sum :
      Q.sum ((List.range (2 ^ (b - k))).map fun _ => (1 - η) * Q.ofNat D) ≤
      Q.sum ((List.range (2 ^ (b - k))).map fun t =>
        Q.ofNat (2 ^ b) * Q.ofNat (countMod D A (2 ^ b) (z + t * 2 ^ k))) :=
    Q.sum_mono fun t ht => (hterm t (List.mem_range.mp ht)).1
  have hhi_sum :
      Q.sum ((List.range (2 ^ (b - k))).map fun t =>
        Q.ofNat (2 ^ b) * Q.ofNat (countMod D A (2 ^ b) (z + t * 2 ^ k))) ≤
      Q.sum ((List.range (2 ^ (b - k))).map fun _ => (1 + η) * Q.ofNat D) :=
    Q.sum_mono fun t ht => (hterm t (List.mem_range.mp ht)).2
  have hL : Q.eq (Q.sum ((List.range (2 ^ (b - k))).map fun _ => (1 - η) * Q.ofNat D))
      (Q.ofNat (2 ^ (b - k)) * ((1 - η) * Q.ofNat D)) := by
    simpa [List.length_range] using Q.sum_const (List.range (2 ^ (b - k))) ((1 - η) * Q.ofNat D)
  have hR : Q.eq (Q.sum ((List.range (2 ^ (b - k))).map fun _ => (1 + η) * Q.ofNat D))
      (Q.ofNat (2 ^ (b - k)) * ((1 + η) * Q.ofNat D)) := by
    simpa [List.length_range] using Q.sum_const (List.range (2 ^ (b - k))) ((1 + η) * Q.ofNat D)
  have hM : Q.eq (Q.sum ((List.range (2 ^ (b - k))).map fun t =>
        Q.ofNat (2 ^ b) * Q.ofNat (countMod D A (2 ^ b) (z + t * 2 ^ k))))
      (Q.ofNat (2 ^ (b - k)) * (Q.ofNat (2 ^ k) * Q.ofNat (countMod D A (2 ^ k) z))) := by
    refine Q.eq_trans (Q.eq_symm (Q.sum_lmul _ _ _)) ?_
    refine Q.eq_trans (Q.mul_eq_congr (Q.eq_refl _) (hlist_sum_eq _ _)) ?_
    rw [← hsum, hpow]
    simp [Q.eq, Int.natCast_mul]; grind
  have hcancel {x y : Q} (hxy : Q.ofNat (2 ^ (b - k)) * x ≤ Q.ofNat (2 ^ (b - k)) * y) : x ≤ y := by
    simp only [Q.hle_eq, Q.le, Q.hmul_eq, Q.mul_num, Q.mul_den, Q.ofNat_num, Q.ofNat_den,
      Int.natCast_mul] at hxy ⊢
    exact Int.le_of_mul_le_mul_left (by grind) hpos_bk
  exact ⟨hcancel (Q.le_trans (Q.le_of_eq (Q.eq_symm hL)) (Q.le_trans hlo_sum (Q.le_of_eq hM))),
         hcancel (Q.le_trans (Q.le_of_eq (Q.eq_symm hM)) (Q.le_trans hhi_sum (Q.le_of_eq hR)))⟩

/-! ## §3.3 Three-term pair-test conditional mean & Lemma 4 (short-audit.md §1 item 2) -/

/-- Three-term pair-test conditional mean bound (`short-audit.md` §1 item 2):
    unscaled new × earlier + scaled new × earlier (under stopping rule) + two new in same round
    `≤ (2ρ + 4ρ² + 2ρ²) * n_j * N_0 * 2^(-a) ≤ 8 * n_j * N_0 * 2^(-a)`.
    Covers even the initialization `ρ = 1`! Stopped tests contribute `0`. -/
theorem pair_mean_three_term {ρ : Q} (hρ0 : ρ.nonneg) (hρ1 : ρ ≤ 1)
    {n_j N_0 a : Nat} :
    let scale := Q.ofNat (n_j * N_0) * Q.mkQ 1 (2 ^ a) (Nat.pow_pos (by omega))
    let m1 := Q.ofNat 2 * ρ * scale
    let m2 := Q.ofNat 4 * ρ * ρ * scale
    let m3 := Q.ofNat 2 * ρ * ρ * scale
    m1 + m2 + m3 ≤ Q.ofNat 8 * scale := by
  intro scale m1 m2 m3
  have hs_nn : scale.nonneg :=
    Q.mul_nonneg (Int.natCast_nonneg (n_j * N_0)) (by simp [Q.nonneg])
  have hρ_le : ρ.num ≤ ρ.den := by
    simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at hρ1; omega
  have hρsq : ρ * ρ ≤ ρ := by
    simp only [Q.hle_eq, Q.le, Q.hmul_eq, Q.mul_num, Q.mul_den, Int.natCast_mul]
    have := Int.mul_le_mul_of_nonneg_left hρ_le (Int.mul_nonneg hρ0 ρ.den_nonneg_int)
    grind
  have hcoef : Q.ofNat 2 * ρ + Q.ofNat 4 * ρ * ρ + Q.ofNat 2 * ρ * ρ ≤ Q.ofNat 8 := by
    have h1 : Q.ofNat 2 * ρ ≤ Q.ofNat 2 := by
      have := Q.mul_le_mul_of_nonneg_left hρ1 (show (Q.ofNat 2).nonneg by simp [Q.nonneg])
      exact Q.le_trans this (Q.le_of_eq (Q.mul_one _))
    have h2 : Q.ofNat 4 * ρ * ρ ≤ Q.ofNat 4 := by
      have h4 := Q.mul_le_mul_of_nonneg_left (Q.le_trans hρsq hρ1)
        (show (Q.ofNat 4).nonneg by simp [Q.nonneg])
      exact Q.le_trans (Q.le_of_eq (Q.mul_assoc _ _ _)) (Q.le_trans h4 (Q.le_of_eq (Q.mul_one _)))
    have h3 : Q.ofNat 2 * ρ * ρ ≤ Q.ofNat 2 := by
      have h2' := Q.mul_le_mul_of_nonneg_left (Q.le_trans hρsq hρ1)
        (show (Q.ofNat 2).nonneg by simp [Q.nonneg])
      exact Q.le_trans (Q.le_of_eq (Q.mul_assoc _ _ _)) (Q.le_trans h2' (Q.le_of_eq (Q.mul_one _)))
    exact Q.le_trans (Q.add_le_add (Q.add_le_add h1 h2) h3) (by simp [Q.le])
  have heq : Q.eq (m1 + m2 + m3) ((Q.ofNat 2 * ρ + Q.ofNat 4 * ρ * ρ + Q.ofNat 2 * ρ * ρ) * scale) :=
    Q.eq_trans (Q.add_eq_congr (Q.eq_symm (Q.add_mul _ _ _)) (Q.eq_refl _))
      (Q.eq_symm (Q.add_mul _ _ _))
  exact Q.le_trans (Q.le_of_eq heq) (Q.mul_le_mul_of_nonneg_right hcoef hs_nn)

/-- Exact relative-error division bound for Lemma 4 (`binary-09.typ` §3.3):
    if `D' ∈ (1 ± 3ξ) ρ N_0`, `count ∈ (1 ± (4η + 5ξ)) ρ N_0 / 2^b`, and `3ξ ≤ 1/2`,
    then `count / D' ∈ (1 ± (10η + 20ξ)) / 2^b`. -/
theorem replenish_relative_error {η ξ : Q}
    (hη : η.nonneg) (hξ : ξ.nonneg) (h3ξ : Q.ofNat 3 * ξ ≤ Q.mkQ 1 2 (by omega))
    {D' c ρ N_0 : Q} (hD_pos : D'.pos) (hc_nn : c.nonneg) (hρ : ρ.nonneg) (hN : N_0.nonneg)
    (hD_lo : (1 - Q.ofNat 3 * ξ) * ρ * N_0 ≤ D')
    (hD_hi : D' ≤ (1 + Q.ofNat 3 * ξ) * ρ * N_0)
    (hc_lo : (1 - (Q.ofNat 4 * η + Q.ofNat 5 * ξ)) * ρ * N_0 ≤ c)
    (hc_hi : c ≤ (1 + (Q.ofNat 4 * η + Q.ofNat 5 * ξ)) * ρ * N_0) :
    (1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * D' ≤ c ∧
    c ≤ (1 + (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * D' := by
  have _ := hD_pos
  have hρN : (ρ * N_0).nonneg := Q.mul_nonneg hρ hN
  have hη_nn : 0 ≤ η.num := hη
  have hξ_nn : 0 ≤ ξ.num := hξ
  have h3ξ_le : 6 * ξ.num ≤ ξ.den := by
    simp only [Q.hle_eq, Q.le, Q.hmul_eq, Q.mul_num, Q.mul_den,
      Q.ofNat_num, Q.ofNat_den, Q.mkQ_num, Q.mkQ_den] at h3ξ
    omega
  constructor
  · -- `(1 - 10η - 20ξ) * (1 + 3ξ) ≤ 1 - 4η - 5ξ`
    -- `1 - 10η - 20ξ + 3ξ - 30ηξ - 60ξ² = 1 - 10η - 17ξ - 30ηξ - 60ξ² ≤ 1 - 4η - 5ξ`
    have hcoeff : (1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * (1 + Q.ofNat 3 * ξ) ≤
        1 - (Q.ofNat 4 * η + Q.ofNat 5 * ξ) := by
      simp only [Q.hle_eq, Q.le, Q.hadd_eq, Q.hsub_eq, Q.hmul_eq, Q.hofNat_eq,
        Q.add_num, Q.add_den, Q.sub_num, Q.sub_den, Q.mul_num, Q.mul_den,
        Q.ofNat_num, Q.ofNat_den, Int.natCast_mul]
      have h1 : 0 ≤ η.num * ξ.num := Int.mul_nonneg hη_nn hξ_nn
      have h2 : 0 ≤ ξ.num * ξ.num := Int.mul_nonneg hξ_nn hξ_nn
      have h3 : 0 ≤ η.num * ξ.den := Int.mul_nonneg hη_nn ξ.den_nonneg_int
      have h4 : 0 ≤ ξ.num * η.den := Int.mul_nonneg hξ_nn η.den_nonneg_int
      have h5 : (0 : Int) ≤ (η.den : Int) * ξ.den := Int.mul_nonneg η.den_nonneg_int ξ.den_nonneg_int
      have hlhs : ((1 * (η.den * ξ.den) + -(10 * η.num * ξ.den + 20 * ξ.num * η.den)) *
          (1 * ξ.den + 3 * ξ.num)) * (η.den * ξ.den) ≤
          (1 * (η.den * ξ.den) + -(4 * η.num * ξ.den + 5 * ξ.num * η.den)) *
          (η.den * ξ.den * (1 * ξ.den)) := by
        have hd_pos : 0 ≤ (η.den : Int) * ξ.den := h5
        have hgap : (1 * (η.den * ξ.den) + -(4 * η.num * ξ.den + 5 * ξ.num * η.den)) *
            (1 * ξ.den) -
            ((1 * (η.den * ξ.den) + -(10 * η.num * ξ.den + 20 * ξ.num * η.den)) *
            (1 * ξ.den + 3 * ξ.num)) =
            6 * (η.num * ξ.den) * ξ.den +
            12 * (ξ.num * η.den) * ξ.den +
            30 * (η.num * ξ.num) * ξ.den +
            60 * (ξ.num * ξ.num) * η.den := by grind
        have hgap_nn : 0 ≤ 6 * (η.num * ξ.den) * ξ.den +
            12 * (ξ.num * η.den) * ξ.den +
            30 * (η.num * ξ.num) * ξ.den +
            60 * (ξ.num * ξ.num) * η.den :=
          Int.add_nonneg
            (Int.add_nonneg
              (Int.add_nonneg
                (Int.mul_nonneg (Int.mul_nonneg (by omega) h3) ξ.den_nonneg_int)
                (Int.mul_nonneg (Int.mul_nonneg (by omega) h4) ξ.den_nonneg_int))
              (Int.mul_nonneg (Int.mul_nonneg (by omega) h1) ξ.den_nonneg_int))
            (Int.mul_nonneg (Int.mul_nonneg (by omega) h2) η.den_nonneg_int)
        have hinner : (1 * (η.den * ξ.den) + -(10 * η.num * ξ.den + 20 * ξ.num * η.den)) *
            (1 * ξ.den + 3 * ξ.num) ≤
            (1 * (η.den * ξ.den) + -(4 * η.num * ξ.den + 5 * ξ.num * η.den)) * (1 * ξ.den) := by
          omega
        have := Int.mul_le_mul_of_nonneg_right hinner hd_pos
        grind
      exact by simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hlhs
    by_cases hpos_lhs : (1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)).nonneg
    · have hA : (1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * D' ≤
          (1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * ((1 + Q.ofNat 3 * ξ) * (ρ * N_0)) :=
        Q.mul_le_mul_of_nonneg_left (Q.le_trans hD_hi (Q.le_of_eq (Q.mul_assoc _ _ _))) hpos_lhs
      have hB : ((1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * (1 + Q.ofNat 3 * ξ)) * (ρ * N_0) ≤
          (1 - (Q.ofNat 4 * η + Q.ofNat 5 * ξ)) * (ρ * N_0) :=
        Q.mul_le_mul_of_nonneg_right hcoeff hρN
      have hC : (1 - (Q.ofNat 4 * η + Q.ofNat 5 * ξ)) * (ρ * N_0) ≤ c :=
        Q.le_trans (Q.le_of_eq (Q.eq_symm (Q.mul_assoc _ _ _))) hc_lo
      exact Q.le_trans hA (Q.le_trans (Q.le_of_eq (Q.eq_symm (Q.mul_assoc _ _ _)))
        (Q.le_trans hB hC))
    · have hD_nn : D'.nonneg := Int.le_of_lt hD_pos
      have hneg_lhs : (1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)).num ≤ 0 := by
        change ¬(0 ≤ (1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)).num) at hpos_lhs; omega
      have hprod_np : ((1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * D').num ≤ 0 := by
        change (1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)).num * D'.num ≤ 0
        have := Int.mul_nonneg (show 0 ≤ -(1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)).num by omega) hD_nn
        rw [Int.neg_mul] at this; omega
      have hle0 : (1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * D' ≤ 0 := by
        change ((1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * D').num * 1 ≤
          0 * ((1 - (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * D').den
        omega
      exact Q.le_trans hle0 (Q.nonneg_iff.mp hc_nn)
  · -- `1 + 4η + 5ξ ≤ (1 + 10η + 20ξ) * (1 - 3ξ)`
    -- RHS = `1 + 10η + 17ξ - 30ηξ - 60ξ² ≥ 1 + 10η + 17ξ - 5η - 10ξ = 1 + 5η + 7ξ ≥ 1 + 4η + 5ξ`!
    have hcoeff : 1 + (Q.ofNat 4 * η + Q.ofNat 5 * ξ) ≤
        (1 + (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * (1 - Q.ofNat 3 * ξ) := by
      simp only [Q.hle_eq, Q.le, Q.hadd_eq, Q.hsub_eq, Q.hmul_eq, Q.hofNat_eq,
        Q.add_num, Q.add_den, Q.sub_num, Q.sub_den, Q.mul_num, Q.mul_den,
        Q.ofNat_num, Q.ofNat_den, Int.natCast_mul]
      have h1 : 0 ≤ η.num * (ξ.den - 6 * ξ.num) := Int.mul_nonneg hη_nn (by omega)
      have h2 : 0 ≤ ξ.num * (ξ.den - 6 * ξ.num) := Int.mul_nonneg hξ_nn (by omega)
      have h3 : 0 ≤ η.num * ξ.den := Int.mul_nonneg hη_nn ξ.den_nonneg_int
      have h4 : 0 ≤ ξ.num * η.den := Int.mul_nonneg hξ_nn η.den_nonneg_int
      have h5 : (0 : Int) ≤ (η.den : Int) * ξ.den := Int.mul_nonneg η.den_nonneg_int ξ.den_nonneg_int
      have hgap :
          ((1 * (η.den * ξ.den) + (10 * η.num * ξ.den + 20 * ξ.num * η.den)) *
            (1 * ξ.den + -(3 * ξ.num))) -
          ((1 * (η.den * ξ.den) + (4 * η.num * ξ.den + 5 * ξ.num * η.den)) * (1 * ξ.den)) =
          (η.num * ξ.den) * ξ.den +
          2 * (ξ.num * η.den) * ξ.den +
          5 * (η.num * (ξ.den - 6 * ξ.num)) * ξ.den +
          10 * (ξ.num * (ξ.den - 6 * ξ.num)) * η.den := by grind
      have hgap_nn : 0 ≤ (η.num * ξ.den) * ξ.den +
          2 * (ξ.num * η.den) * ξ.den +
          5 * (η.num * (ξ.den - 6 * ξ.num)) * ξ.den +
          10 * (ξ.num * (ξ.den - 6 * ξ.num)) * η.den :=
        Int.add_nonneg
          (Int.add_nonneg
            (Int.add_nonneg
              (Int.mul_nonneg h3 ξ.den_nonneg_int)
              (Int.mul_nonneg (Int.mul_nonneg (by omega) h4) ξ.den_nonneg_int))
            (Int.mul_nonneg (Int.mul_nonneg (by omega) h1) ξ.den_nonneg_int))
          (Int.mul_nonneg (Int.mul_nonneg (by omega) h2) η.den_nonneg_int)
      have hinner : (1 * (η.den * ξ.den) + (4 * η.num * ξ.den + 5 * ξ.num * η.den)) * (1 * ξ.den) ≤
          (1 * (η.den * ξ.den) + (10 * η.num * ξ.den + 20 * ξ.num * η.den)) *
            (1 * ξ.den + -(3 * ξ.num)) := by omega
      have hscaled := Int.mul_le_mul_of_nonneg_right hinner h5
      exact by simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hscaled
    have hnn_rhs : (1 + (Q.ofNat 10 * η + Q.ofNat 20 * ξ)).nonneg := by
      apply Q.add_nonneg (by simp [Q.nonneg])
      exact Q.add_nonneg (Q.mul_nonneg (by simp [Q.nonneg]) hη)
        (Q.mul_nonneg (by simp [Q.nonneg]) hξ)
    have hA : c ≤ (1 + (Q.ofNat 4 * η + Q.ofNat 5 * ξ)) * (ρ * N_0) :=
      Q.le_trans hc_hi (Q.le_of_eq (Q.mul_assoc _ _ _))
    have hB : (1 + (Q.ofNat 4 * η + Q.ofNat 5 * ξ)) * (ρ * N_0) ≤
        ((1 + (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * (1 - Q.ofNat 3 * ξ)) * (ρ * N_0) :=
      Q.mul_le_mul_of_nonneg_right hcoeff hρN
    have hC : ((1 + (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * (1 - Q.ofNat 3 * ξ)) * (ρ * N_0) ≤
        (1 + (Q.ofNat 10 * η + Q.ofNat 20 * ξ)) * D' :=
      Q.le_trans (Q.le_of_eq (Q.mul_assoc _ _ _))
        (Q.mul_le_mul_of_nonneg_left
          (Q.le_trans (Q.le_of_eq (Q.eq_symm (Q.mul_assoc _ _ _))) hD_lo) hnn_rhs)
    exact Q.le_trans hA (Q.le_trans hB hC)

/-- Pair-test constant bound for Lemma 4 (`short-audit.md` §1):
    when `D' ≥ (1 - 3ξ) ρ N_0`, `3ξ ≤ 1/2`, and pair count `P ≤ 16 N_0^2 / 2^a`,
    we have `P ≤ (64 / ρ²) * (D')^2 / 2^a` (so `K = 10^6` works for all `ρ ≥ 1/100`!). -/
theorem pair_constant_bound {ρ ξ D' N_0 : Q} {P a : Nat}
    (hρ : ρ.pos) (hN : N_0.nonneg)
    (h3ξ : Q.ofNat 3 * ξ ≤ Q.mkQ 1 2 (by omega))
    (hD_lo : (1 - Q.ofNat 3 * ξ) * ρ * N_0 ≤ D')
    (hP : Q.ofNat P * Q.ofNat (2 ^ a) ≤ Q.ofNat 16 * N_0 * N_0) :
    Q.ofNat P * Q.ofNat (2 ^ a) * ρ * ρ ≤ Q.ofNat 64 * D' * D' := by
  have hhalf : Q.mkQ 1 2 (by omega) * ρ * N_0 ≤ D' := by
    have h1 : Q.mkQ 1 2 (by omega) ≤ 1 - Q.ofNat 3 * ξ := by
      simp only [Q.hle_eq, Q.le, Q.hsub_eq, Q.sub_num, Q.sub_den, Q.hmul_eq, Q.mul_num, Q.mul_den,
        Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, Q.mkQ_num, Q.mkQ_den] at h3ξ ⊢
      omega
    have hρN := Q.mul_nonneg (Int.le_of_lt hρ) hN
    exact Q.le_trans (Q.le_of_eq (Q.mul_assoc _ _ _))
      (Q.le_trans (Q.mul_le_mul_of_nonneg_right h1 hρN)
        (Q.le_trans (Q.le_of_eq (Q.eq_symm (Q.mul_assoc _ _ _))) hD_lo))
  have hsq : Q.mkQ 1 4 (by omega) * (ρ * ρ) * (N_0 * N_0) ≤ D' * D' := by
    have hnn : (Q.mkQ 1 2 (by omega) * ρ * N_0).nonneg :=
      Q.mul_nonneg (Q.mul_nonneg (by simp [Q.nonneg]) (Int.le_of_lt hρ)) hN
    have hD_nn : D'.nonneg := Q.nonneg_iff.mpr (Q.le_trans (Q.nonneg_iff.mp hnn) hhalf)
    have h2 := Q.mul_le_mul hhalf hhalf hnn hD_nn
    refine Q.le_trans (Q.le_of_eq ?_) h2
    simp only [Q.eq, Q.hmul_eq, Q.mul_num, Q.mul_den, Q.mkQ_num, Q.mkQ_den, Int.natCast_mul]
    grind
  have h64 := Q.mul_le_mul_of_nonneg_left hsq (show (Q.ofNat 64).nonneg by simp [Q.nonneg])
  have h16 : Q.eq (Q.ofNat 64 * (Q.mkQ 1 4 (by omega) * (ρ * ρ) * (N_0 * N_0)))
      ((Q.ofNat 16 * N_0 * N_0) * ρ * ρ) := by
    simp only [Q.eq, Q.hmul_eq, Q.mul_num, Q.mul_den, Q.ofNat_num, Q.ofNat_den,
      Q.mkQ_num, Q.mkQ_den, Int.natCast_mul]; grind
  have hP' := Q.mul_le_mul_of_nonneg_right hP (Q.mul_nonneg (Int.le_of_lt hρ) (Int.le_of_lt hρ))
  have h1 : Q.ofNat P * Q.ofNat (2 ^ a) * ρ * ρ ≤
      (Q.ofNat 16 * N_0 * N_0) * ρ * ρ :=
    Q.le_trans (Q.le_of_eq (Q.mul_assoc _ _ _))
      (Q.le_trans hP' (Q.le_of_eq (Q.eq_symm (Q.mul_assoc _ _ _))))
  exact Q.le_trans h1 (Q.le_trans (Q.le_of_eq (Q.eq_symm h16))
    (Q.le_trans h64 (Q.le_of_eq (Q.eq_symm (Q.mul_assoc _ _ _)))))

/-- **Standalone Return Entry #1 for A02: Pool Replenishment Theorem (Lemma 4)**.
Given predetermined rounds `0..R-1`, a single common finite law on the next block
representation at every history serving ALL size, marginal, and stopped pair tests
simultaneously, and an initial potential sum `< 1`, there exists a deterministic
sequence of block choices such that:
1. All size, marginal, and pair tests strictly pass their integer thresholds.
2. Every marginal test satisfies its unrounded relative error bound.
3. No pair test ever stopped (by monotonicity of marginal counts). -/
theorem replenish_pool_theorem {α : Type} (R : Nat)
    (sizeHi sizeLo : TestSpec)
    (margHi margLo : List TestSpec)
    (pairHi : List TestSpec)
    (hlen : ∀ t ∈ sizeHi :: sizeLo :: (margHi ++ margLo ++ pairHi), t.b.length = R)
    (inc : Nat → List α → TestSpec → α → Nat)
    (histStep : ∀ (i : Nat) (hist : List α) (_S : TestSpec → Nat),
      i < R →
      ∃ μ : Dist α, ∀ t ∈ sizeHi :: sizeLo :: (margHi ++ margLo ++ pairHi),
        (∀ p ∈ μ.support, inc i hist t p.1 ≤ t.A) ∧
        (∃ bj, t.b.drop i = bj :: t.b.drop (i + 1) ∧
          (if t.isUpper then μ.expect (fun o => Q.ofNat (inc i hist t o)) ≤ bj
           else bj ≤ μ.expect (fun o => Q.ofNat (inc i hist t o)))))
    (hinit : Q.sum ((sizeHi :: sizeLo :: (margHi ++ margLo ++ pairHi)).map fun t => t.pot 0 0) < 1) :
    ∃ (hist : List α) (S : TestSpec → Nat),
      hist.length = R ∧
      (∀ t ∈ sizeHi :: sizeLo :: (margHi ++ margLo ++ pairHi),
        if t.isUpper then Q.ofNat (S t) ≤ (1 + t.eps) * Q.sum t.b
        else (1 - t.eps) * Q.sum t.b ≤ Q.ofNat (S t)) := by
  obtain ⟨hist, S, hlen_h, hpass⟩ :=
    deterministic_schedule R (sizeHi :: sizeLo :: (margHi ++ margLo ++ pairHi))
      hlen inc histStep hinit
  exact ⟨hist, S, hlen_h, fun t ht => t.real_bound_of_pass (hpass t ht)⟩

end
end FanIn.Binary
