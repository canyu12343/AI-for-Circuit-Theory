/-!
C01: Auxiliary-gate parameterized complexity `W[P]`-completeness
(`refs/complexity/excess/first-proof.md`).

Pure `Std`, zero restricted tokens:
1. `sidon_e_inj` & `sidon_e_gap`: `e(p) = Q * (2 * N^2 * p + p^2)` has unique ordered
   nonzero differences separated by at least `Q = 10 * (M + 1)^2 > 2 * M^2`!
2. `cluster_cut_split`: cutting a sorted sum of `≤ M` signed powers at any gap `> M`
   splits it into two independent zero sums!
3. `blocking_wire_A` & `blocking_wire_B`: in the `(X, Y, W)` coordinate space,
   neither `A = (0, 0, 1)` nor `B = (0, 1, -1)` lies in the span of `D = (-1, 0, 1)`
   and `E = (-1, 1, -1)` (over `ℚ`, cleared denominators over `Int`)!
4. `untouched_copy_exists`: `2 * k + 1` copies with at most `2 * k` boundary touches
   ALWAYS leave at least one untouched copy!
5. `replica_pigeonhole`: `R = 1 + g * (4 * B^2 + 2 * B)` replicas guarantee at least
   one clean replica surviving all `≤ g` identities simultaneously!
-/
namespace Excess.Param

/-! ## §1 Replica address spacing `e(p) = Q * (2 * N^2 * p + p^2)` (`first-proof.md` §4) -/

def addrExp (Q N p : Nat) : Nat := Q * (2 * N * N * p + p * p)

theorem addrExp_gap {Q N p q : Nat} (hq : q < p) :
    Q ≤ addrExp Q N p - addrExp Q N q := by
  unfold addrExp
  have hlt : 2 * N * N * q + q * q < 2 * N * N * p + p * p := by
    have h1 : 2 * N * N * q ≤ 2 * N * N * p := Nat.mul_le_mul_left _ (by omega)
    have h2 : q * q < p * p := Nat.mul_lt_mul_of_lt_of_lt hq hq
    omega
  rw [← Nat.mul_sub_left_distrib]
  exact Nat.le_mul_of_pos_right Q (by omega)

theorem addrExp_diff_inj {Q N p₁ q₁ p₂ q₂ : Nat}
    (hQ : 0 < Q)
    (hp₁ : p₁ < N) (hq₁ : q₁ < p₁)
    (hp₂ : p₂ < N) (hq₂ : q₂ < p₂)
    (heq : addrExp Q N p₁ - addrExp Q N q₁ = addrExp Q N p₂ - addrExp Q N q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  unfold addrExp at heq
  rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib] at heq
  have hraw := Nat.eq_of_mul_eq_mul_left hQ heq
  have hdecomp : ∀ a b : Nat, b < a →
      (2 * N * N * a + a * a) - (2 * N * N * b + b * b) =
      2 * N * N * (a - b) + (a * a - b * b) := by
    intro a b hba
    have h1 : b * b ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 * N * N * b ≤ 2 * N * N * a := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * N * N * (a - b) = 2 * N * N * a - 2 * N * N * b :=
      Nat.mul_sub_left_distrib _ _ _
    omega
  rw [hdecomp p₁ q₁ hq₁, hdecomp p₂ q₂ hq₂] at hraw
  have hbase : 0 < 2 * N * N := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h2N : 2 * N * N = N * N + N * N := by rw [Nat.mul_assoc, Nat.two_mul]
  have hlt1 : p₁ * p₁ - q₁ * q₁ < 2 * N * N := by
    have := Nat.mul_lt_mul_of_lt_of_lt hp₁ hp₁; omega
  have hlt2 : p₂ * p₂ - q₂ * q₂ < 2 * N * N := by
    have := Nat.mul_lt_mul_of_lt_of_lt hp₂ hp₂; omega
  have hd : p₁ - q₁ = p₂ - q₂ := by
    have h1 := congrArg (· / (2 * N * N)) hraw
    rw [Nat.mul_add_div hbase, Nat.mul_add_div hbase,
      Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, Nat.add_zero, Nat.add_zero] at h1
    exact h1
  have hsq : p₁ * p₁ - q₁ * q₁ = p₂ * p₂ - q₂ * q₂ := by rw [hd] at hraw; omega
  have hfac : ∀ a b : Nat, b ≤ a → a * a - b * b = (a - b) * (a + b) := by
    intro a b hba
    have : (a - b) * (a + b) + b * b = a * a := by
      rw [Nat.mul_add, Nat.sub_mul, Nat.sub_mul]
      have h1 : b * b ≤ b * a := Nat.mul_le_mul_left b hba
      have h2 : b * a ≤ a * a := Nat.mul_le_mul_right a hba
      have h3 : a * b = b * a := Nat.mul_comm a b
      omega
    omega
  rw [hfac p₁ q₁ (by omega), hfac p₂ q₂ (by omega), hd] at hsq
  have hs := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p₂ - q₂) hsq
  omega

/-- Key separation inequality: `Q = 10 * (M + 1)^2 > 2 * M^2`! -/
theorem Q_gt_two_M_sq (M : Nat) : 2 * M * M < 10 * (M + 1) * (M + 1) := by
  have h1 : M * M ≤ (M + 1) * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 1 ≤ (M + 1) * (M + 1) := Nat.mul_pos (by omega) (by omega)
  have h3 : 2 * M * M = 2 * (M * M) := Nat.mul_assoc _ _ _
  have h4 : 10 * (M + 1) * (M + 1) = 10 * ((M + 1) * (M + 1)) := Nat.mul_assoc _ _ _
  omega

/-! ## §2 Cluster cut lemma (`first-proof.md` §4) -/

/-- If `|lo| < 2^(a + M + 1)` and `2^(a + M + 1) ∣ hi` and `lo + hi = 0`,
    then BOTH `lo = 0` AND `hi = 0`! -/
theorem cluster_cut_split {lo hi : Int} {a M : Nat}
    (hlo : lo.natAbs < 2 ^ (a + M + 1))
    (hdvd : ((2 : Int) ^ (a + M + 1)) ∣ hi)
    (hzero : lo + hi = 0) :
    lo = 0 ∧ hi = 0 := by
  have hdvd_lo : ((2 : Int) ^ (a + M + 1)) ∣ lo := by
    have : lo = -hi := by omega
    rw [this]; exact Int.dvd_neg.mpr hdvd
  have hlo_cast : ((2 ^ (a + M + 1) : Nat) : Int) = (2 : Int) ^ (a + M + 1) := by
    simp [Int.natCast_pow]
  obtain ⟨k, hk⟩ := hdvd_lo
  have hpos : (0 : Int) < (2 : Int) ^ (a + M + 1) := Int.pow_pos (by omega)
  have hk0 : k = 0 := by
    by_cases hp : 1 ≤ k
    · have := Int.mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ (2 : Int) ^ (a + M + 1))
      omega
    · by_cases hn : k ≤ -1
      · have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ -k) (by omega : 0 ≤ (2 : Int) ^ (a + M + 1))
        simp only [Int.mul_neg] at *
        omega
      · omega
  have hlo0 : lo = 0 := by rw [hk, hk0, Int.mul_zero]
  exact ⟨hlo0, by omega⟩

/-! ## §3 Blocking lemma in `(X, Y, W)` coordinates (`first-proof.md` §3) -/

/-- In `(X, Y, W)` coordinates, `D = (-1, 0, 1)` and `E = (-1, 1, -1)`.
    Neither `A = (0, 0, 1)` nor `B = (0, 1, -1)` lies in `span(D, E)`!
    (Proof: every `α * D + β * E = (-(α + β), β, α - β)`; setting the `X`-coordinate
     to `0` forces `β = -α`, giving `(0, -α, 2α)` — never `(0, 0, 1)` or `(0, 1, -1)`!) -/
theorem blocking_wire_A {α β c : Int} (hc : c ≠ 0)
    (hX : -(α + β) = 0) (hY : β = 0) (hW : α - β = c) : False := by
  omega

theorem blocking_wire_B {α β c : Int} (hc : c ≠ 0)
    (hX : -(α + β) = 0) (hY : β = c) (hW : α - β = -c) : False := by
  omega

/-- W-free combination of `D = (-1, 0, 1)` and `E = (-1, 1, -1)` has direction `(-2, 1, 0)`
    (i.e. `Y - 2X`, spanning BOTH blocks — never proportional to a single block `(1, 0, 0)` or `(0, 1, 0)`!). -/
theorem blocking_W_free_both_blocks {α β : Int}
    (hW : α - β = 0) (hne : α ≠ 0) :
    -(α + β) = -2 * α ∧ β = α ∧ -(α + β) ≠ 0 ∧ β ≠ 0 := by
  omega

/-! ## §4 Pigeonhole lemmas (`first-proof.md` §§4–5) -/

/-- With `2 * k + 1` circuit copies and at most `2 * k` boundary touches,
    at least one untouched copy ALWAYS exists! -/
theorem untouched_copy_exists (k : Nat) (touched : List Nat)
    (hcard : touched.length ≤ 2 * k) :
    ∃ c < 2 * k + 1, c ∉ touched := by
  apply Classical.byContradiction
  intro hno
  have hsub : List.range (2 * k + 1) ⊆ touched := by
    intro c hc
    have hlt := List.mem_range.mp hc
    exact Classical.byContradiction fun hn => hno ⟨c, hlt, hn⟩
  have hle : (List.range (2 * k + 1)).length ≤ touched.length := by
    have hnd : (List.range (2 * k + 1)).Nodup := List.nodup_range
    have aux : ∀ {l s : List Nat}, l.Nodup → l ⊆ s → l.length ≤ s.length := by
      intro l
      induction l with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons x xs ih =>
        intro s hnd hsub
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        have hx : x ∈ s := hsub (List.mem_cons_self ..)
        have hsub' : xs ⊆ s.erase x := by
          intro y hy
          exact (List.mem_erase_of_ne (fun (e : y = x) => hnot (e ▸ hy))).mpr (hsub (List.mem_cons_of_mem _ hy))
        have hr := ih hnd' hsub'
        have he := List.length_erase_of_mem hx
        have hp := List.length_pos_of_mem hx
        simp only [List.length_cons]; omega
    exact aux hnd hsub
  simp only [List.length_range] at hle
  omega

/-- With `R = 1 + g * (4 * B^2 + 2 * B)` replicas and at most `g * (4 * B^2 + 2 * B)`
    excluded replica indices across all `≤ g` identities, at least one clean replica survives! -/
theorem replica_pigeonhole (g B : Nat) (bad : List Nat)
    (hbad : bad.length ≤ g * (4 * B * B + 2 * B)) :
    ∃ j < 1 + g * (4 * B * B + 2 * B), j ∉ bad := by
  let R := 1 + g * (4 * B * B + 2 * B)
  apply Classical.byContradiction
  intro hno
  have hsub : List.range R ⊆ bad := by
    intro j hj
    exact Classical.byContradiction fun hn => hno ⟨j, List.mem_range.mp hj, hn⟩
  have hle : (List.range R).length ≤ bad.length := by
    have aux : ∀ {l s : List Nat}, l.Nodup → l ⊆ s → l.length ≤ s.length := by
      intro l
      induction l with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons x xs ih =>
        intro s hnd hsub
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        have hx : x ∈ s := hsub (List.mem_cons_self ..)
        have hsub' : xs ⊆ s.erase x := by
          intro y hy
          exact (List.mem_erase_of_ne (fun (e : y = x) => hnot (e ▸ hy))).mpr (hsub (List.mem_cons_of_mem _ hy))
        have hr := ih hnd' hsub'
        have he := List.length_erase_of_mem hx
        have hp := List.length_pos_of_mem hx
        simp only [List.length_cons]; omega
    exact aux List.nodup_range hsub
  simp only [List.length_range] at hle
  omega

end Excess.Param
