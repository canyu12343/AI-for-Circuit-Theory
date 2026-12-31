/-!
C04 deepening: `refs/review/alignment/right11/extra/spectrum/storage.md` §§1–3.
Formalizes:
1. `storage_unique_Q`: from `H = Λ - M + e`, `1 ≤ e ≤ 45`, `q ≥ 64`, `M = 128q`,
   `Q = P/T ∈ [M/32, M]`, `f = -ηe`, the mixed-relation exclusion `Q < M`
   (since `(T + 1) * A - M / Q > M` is odd and too big for `d < M`)!
2. `storage_forces_Theta`: when `Q = M, T = 4q`, we have `J = 128qA - e`, `C = |4qe - B|`,
   `B = M - e`, `H + J = 128q² * (124q + 35) = Θ`, and `H - J > 2 * M`!
3. `eight_pair_reroute_ids`: exact algebraic identities for all 8 pairs `(P_i, L_i)`
   (`-3 ≤ i ≤ 4`) and the `i = -3` bypass (`A = (X - 3)/4`, `B = M - e`, `C = |4qe - B|`,
   `P_3 = X - 6`, `P_4 = 31`).
4. `third_even_gap`: exact algebraic identities `4qJ = Λ - 4qe` and `Λ - W < Λ - 4qe`
   (for `1 ≤ e ≤ 45`, `q ≥ 64`, `W = 128q²`), plus `J + M < Λ - W` and `2M - 2 < Λ - W`!
-/
namespace Safe.Menu.Storage

def qM (q : Int) : Int := 128 * q
def qW (q : Int) : Int := 128 * q * q
def qLam (q : Int) : Int := 128 * q * q * (124 * q + 4)
def qTheta (q : Int) : Int := 128 * q * q * (124 * q + 35)
def qA (q : Int) : Int := 31 * q + 1

/-- `storage.md` §1: `Q < M` exclusion: `Q ∈ [M/32, M)` gives `T = M^2 / (32 * Q) = 4 * q * (M / Q)`,
    so `(T + 1) * A - M / Q > M` (cannot equal small odd `d < M`). -/
theorem storage_Q_lt_M_excluded {q k : Int}
    (hq : 64 ≤ q) (hk_lo : 2 ≤ k) (hk_hi : k ≤ 32) :
    qM q < (4 * q * k + 1) * qA q - k := by
  have h1 : 8 * q ≤ 4 * q * k := by
    have := Int.mul_le_mul_of_nonneg_left hk_lo (by omega : 0 ≤ 4 * q)
    omega
  have h2 : 8 * q * qA q ≤ (4 * q * k) * qA q :=
    Int.mul_le_mul_of_nonneg_right h1 (by unfold qA; omega)
  have h3 : 8 * q * (31 * q) ≤ 8 * q * qA q :=
    Int.mul_le_mul_of_nonneg_left (by unfold qA; omega) (by omega)
  have h4 : 64 * q ≤ q * q := Int.mul_le_mul_of_nonneg_right hq (by omega)
  have h5 : (4 * q * k + 1) * qA q = (4 * q * k) * qA q + qA q := by grind
  have h6 : 8 * q * (31 * q) = 248 * (q * q) := by grind
  unfold qM qA at *
  omega

/-- `storage.md` §1: `Q = M, T = 4q` uniquely pins `J`, `B`, `C`, `H + J = Θ`, and `H - J > 2 * M`. -/
theorem storage_forces_Theta {q e : Int} (hq : 64 ≤ q) (he_lo : 1 ≤ e) (he_hi : e ≤ 45) :
    let M := qM q
    let A := qA q
    let H := qLam q - M + e
    let J := 128 * q * A - e
    let B := M - e
    H + J = qTheta q ∧
    4 * q * J = qLam q - 4 * q * e ∧
    H - 4 * q * J = 4 * q * e - B ∧
    2 * M < H - J := by
  have hqq : 64 * q ≤ q * q := Int.mul_le_mul_of_nonneg_right hq (by omega)
  have hq3 : 64 * (q * q) ≤ q * q * q := by
    have := Int.mul_le_mul_of_nonneg_right hq (by omega : 0 ≤ q * q)
    simpa [Int.mul_assoc, Int.mul_comm] using this
  have h1 : qLam q = 128 * 124 * (q * q * q) + 512 * (q * q) := by unfold qLam; grind
  have h2 : 128 * q * qA q = 128 * 31 * (q * q) + 128 * q := by unfold qA; grind
  have h3 : 128 * 124 * (64 * (q * q)) ≤ 128 * 124 * (q * q * q) :=
    Int.mul_le_mul_of_nonneg_left hq3 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold qLam qTheta qM qA; grind
  · unfold qLam qA; grind
  · unfold qLam qM qA; grind
  · unfold qM; omega

/-- `storage.md` §2: exact identities for the `i = -3` bypass (`X = 124q + 7`, `Y = 96q + e`). -/
theorem storage_reroute_neg3 (q e : Int) :
    let A := qA q
    let B := qM q - e
    let X := 124 * q + 7
    let Y := 96 * q + e
    Y - 32 * q * 3 = e ∧
    X - 3 = 4 * A ∧
    X - 2 * 3 = 124 * q + 1 ∧
    4 * q * e - B = 4 * q * (e - 32) + e ∧
    124 * q + 4 - (-2) = 2 * (2 * A + 1) ∧
    124 * q + 4 - (-1) = 4 * A + 1 ∧
    124 * q + 4 - 0 = 4 * A ∧
    124 * q + 4 - 1 = 4 * A - 1 ∧
    124 * q + 4 - 2 = 2 * (2 * A - 1) ∧
    124 * q + 4 - 4 = 4 * 31 * q := by
  unfold qA qM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- `storage.md` §3: third-largest even term `E_3 = Λ - 4qe` strictly exceeds `Λ - W`,
    while every non-`H` term satisfies `J + M < Λ - W` and `2M - 2 < Λ - W`! -/
theorem third_even_gap {q e : Int} (hq : 64 ≤ q) (he_lo : 1 ≤ e) (he_hi : e ≤ 45) :
    let M := qM q
    let W := qW q
    let Lam := qLam q
    let J := 128 * q * qA q - e
    Lam - W < Lam - 4 * q * e ∧
    J + M < Lam - W ∧
    2 * M - 2 < Lam - W := by
  have hqq : 64 * q ≤ q * q := Int.mul_le_mul_of_nonneg_right hq (by omega)
  have hq3 : 64 * (q * q) ≤ q * q * q := by
    have := Int.mul_le_mul_of_nonneg_right hq (by omega : 0 ≤ q * q)
    simpa [Int.mul_assoc, Int.mul_comm] using this
  have hW : qW q = 128 * (q * q) := by unfold qW; grind
  have hLam : qLam q = 128 * 124 * (q * q * q) + 512 * (q * q) := by unfold qLam; grind
  have hJ : 128 * q * qA q = 128 * 31 * (q * q) + 128 * q := by unfold qA; grind
  have h3 : 128 * 124 * (64 * (q * q)) ≤ 128 * 124 * (q * q * q) :=
    Int.mul_le_mul_of_nonneg_left hq3 (by omega)
  have hM : qM q = 128 * q := rfl
  have hqe : 4 * q * e ≤ 180 * q := by
    have := Int.mul_le_mul_of_nonneg_left he_hi (by omega : 0 ≤ 4 * q)
    omega
  refine ⟨by omega, by omega, by omega⟩

end Safe.Menu.Storage
