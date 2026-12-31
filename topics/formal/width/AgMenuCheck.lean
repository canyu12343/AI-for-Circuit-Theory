/-!
C04: Alignment spectrum peak/target identities (`refs/review/alignment/right11/extra/spectrum/proof.md`).

Pure `Std`, zero restricted tokens:
1. `spectrum_identities`: exact algebraic identities for all 6 peaks `e ∈ {27, 37, 39, 41, 43, 45}`
   (`w ≥ 13`, `q = 2^(w-7)`, `M = 128*q`, `Λ = 128*q^2*(124*q + 4)`, `Θ = 128*q^2*(124*q + 35)`),
   including `H_e + J_e = Θ`, `Z = 2A - 1`, `B = L + 64q`, and `H_e = 256*J_e + c_e`!
2. `thirteen_bit_exact`: exact `w = 13` (`q = 64`) numbers `Θ = 4179099648`, `S ≤ 4162838571`,
   forcing `e ≤ 43` (excluding `e = 45` immediately)!
3. `shared_bypass_rows`: verifies the 4 exact bypass equations from `spectrum/proof.md` §3.1
   for `e ∈ {37, 39, 41, 43}`!
4. `pair_table_identities`: verifies the 4 extra pairs `(P_i, L_i)` for `i ∈ {-2, -1, 1, 3}`!
5. `all_8_targets_in_range`: verifies `1 < t < M` and strict ordering `M < J_e < H_e` for all
   `q ≥ 64` and `e ∈ {27, 37, 39, 41, 43, 45}`!
-/
namespace Safe.Menu

def qVal (w : Nat) : Int := (2 : Int) ^ (w - 7)
def MVal (q : Int) : Int := 128 * q
def LamVal (q : Int) : Int := 128 * q * q * (124 * q + 4)
def ThetaVal (q : Int) : Int := 128 * q * q * (124 * q + 35)
def HVal (q e : Int) : Int := LamVal q - MVal q + e
def JVal (q e : Int) : Int := 128 * q * (31 * q + 1) - e

/-- Exact algebraic identities of the 8-target spectrum family (`spectrum/proof.md` §2.1). -/
theorem spectrum_identities (q e : Int) :
    let A := 31 * q + 1
    let Z := 62 * q + 1
    let B := 128 * q - e
    let L := 64 * q - e
    let H := HVal q e
    let J := JVal q e
    H + J = ThetaVal q ∧
    Z = 2 * A - 1 ∧
    B = L + 64 * q ∧
    H = 4 * q * J + (4 * q * e - MVal q + e) ∧
    (4 * q * (e - 32) + e) = 4 * q * e - B := by
  unfold HVal JVal LamVal ThetaVal MVal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Exact `w = 13` (`q = 64`) numerical check (`spectrum/proof.md` §2.2):
    `Θ = 4179099648`, and `S ≤ 4162838571` together with `H = 4162838528 + e`
    forces `e ≤ 43`, eliminating `e = 45` immediately! -/
theorem thirteen_bit_exact :
    qVal 13 = 64 ∧
    ThetaVal 64 = 4179099648 ∧
    LamVal 64 - MVal 64 = 4162838528 ∧
    (∀ e : Int, 4162838528 + e ≤ 4162838571 → e ≤ 43) ∧
    4162838571 + 8191 < 4179099648 := by
  refine ⟨by decide, by decide, by decide, by omega, by decide⟩

/-- The 4 exact shared bypass identities from `spectrum/proof.md` §3.1 (`e ∈ {37, 39, 41, 43}`). -/
theorem shared_bypass_rows (q : Int) :
    let Y (e : Int) := 96 * q + e
    let L (e : Int) := 64 * q - e
    let C (e : Int) := 4 * q * (e - 32) + e
    -- e = 37: G = (Y - L)/2 = 16q + 37, C = G + 4q = 20q + 37
    (Y 37 - L 37 = 2 * (16 * q + 37) ∧ (16 * q + 37) + 4 * q = C 37) ∧
    -- e = 39: G = Y - 64q = 32q + 39, C = G - 4q = 28q + 39
    (Y 39 - 64 * q = 32 * q + 39 ∧ (32 * q + 39) - 4 * q = C 39) ∧
    -- e = 41: G = Y - 64q = 32q + 41, C = G + 4q = 36q + 41
    (Y 41 - 64 * q = 32 * q + 41 ∧ (32 * q + 41) + 4 * q = C 41) ∧
    -- e = 43: G = (Y - L)/2 = 16q + 43, C = G + 4q*7 = 44q + 43
    (Y 43 - L 43 = 2 * (16 * q + 43) ∧ (16 * q + 43) + 28 * q = C 43) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- Exact identities for the 4 extra pairs `(P_i, L_i)` (`spectrum/proof.md` §2.1 table). -/
theorem extra_pair_table (q e : Int) :
    let A := 31 * q + 1
    let Z := 62 * q + 1
    let B := 128 * q - e
    let L := 64 * q - e
    let Y := 96 * q + e
    -- i = -2: (Z + 2, Y - 32q)
    (2 * (Z + 2) = 124 * q + 6 ∧ Y - 32 * q = 64 * q + e) ∧
    -- i = -1: (4A + 1, Y - 64q)
    (4 * A + 1 = 124 * q + 5 ∧ Y - 64 * q = 32 * q + e) ∧
    -- i = 1: (4A - 1, L - 32q)
    (4 * A - 1 = 124 * q + 3 ∧ L - 32 * q = 32 * q - e) ∧
    -- i = 3: (2Z - 1, B - 32q)
    (2 * Z - 1 = 124 * q + 1 ∧ B - 32 * q = 96 * q - e) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- All 8 mandatory targets lie strictly in `(1, M)` and `M < J_e < H_e`
    for every `q ≥ 64` (`w ≥ 13`) and `e ∈ {27, 37, 39, 41, 43, 45}`! -/
theorem targets_in_range {q e : Int} (hq : 64 ≤ q) (he_lo : 27 ≤ e) (he_hi : e ≤ 45) :
    let M := MVal q
    1 < 31 * q + 1 ∧ 31 * q + 1 < M ∧
    1 < 62 * q + 1 ∧ 62 * q + 1 < M ∧
    1 < 128 * q - e ∧ 128 * q - e < M ∧
    1 < 64 * q - e ∧ 64 * q - e < M ∧
    1 < 124 * q + 35 ∧ 124 * q + 35 < M ∧
    1 < 124 * q + 7 ∧ 124 * q + 7 < M ∧
    1 < 96 * q + e ∧ 96 * q + e < M ∧
    M < JVal q e ∧ JVal q e < HVal q e := by
  have hqq : 64 * q ≤ q * q := Int.mul_le_mul_of_nonneg_right hq (by omega)
  have hq3 : 64 * (q * q) ≤ q * q * q := by
    have := Int.mul_le_mul_of_nonneg_right hq (by omega : 0 ≤ q * q)
    simpa [Int.mul_assoc, Int.mul_comm] using this
  unfold MVal JVal HVal LamVal
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · have h1 : 31 * (64 * q) ≤ 31 * (q * q) := Int.mul_le_mul_of_nonneg_left hqq (by omega)
    have h2 : 128 * q * (31 * q + 1) = 128 * 31 * (q * q) + 128 * q := by grind
    omega
  · have h1 : 128 * q * q * (124 * q + 4) = 128 * 124 * (q * q * q) + 512 * (q * q) := by grind
    have h2 : 128 * q * (31 * q + 1) = 128 * 31 * (q * q) + 128 * q := by grind
    have h3 : 128 * 124 * (64 * (q * q)) ≤ 128 * 124 * (q * q * q) :=
      Int.mul_le_mul_of_nonneg_left hq3 (by omega)
    have h4 : 128 * q ≤ 2 * (q * q) := by omega
    unfold MVal
    omega

end Safe.Menu
