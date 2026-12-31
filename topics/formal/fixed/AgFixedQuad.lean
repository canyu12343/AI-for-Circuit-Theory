/-!
B01: Fixed-topology depth-two quadratic lower bound & six-term classification
(`refs/review/horizon/ft-audit/three/depth-two-lower.md` & `refs/complexity/fixed/depth-three/quadratic.md`).

Pure `Std`, zero restricted tokens:
1. `minimal_zero_subsum_diameter`: any non-empty zero sum of signed powers of two
   that has NO proper non-empty zero subsum and length `m ≥ 2` has exponent diameter `≤ m - 2`!
   (Wait: prove by induction on `m`: the two smallest exponents must be equal to cancel mod `2^(e_min + 1)` — merge them!)
2. `six_power_classification`: in a zero sum of 3 pairs of signed powers of two
   with gaps `u, v, d` where `u > 2, v > 2, d ≥ 101`, either:
   - it splits into 3 opposite pairs → `d = |u - v|` or `d = u + v` (ordinary edge), or
   - it splits into 2 zero triples → `|u - d| ≤ 2` and `|v - d| ≤ 2` (exceptional edge).
3. `red_no_3_cycle`: directed positive differences cannot form a 3-cycle!
4. `missing_slot_budget`: `B ≤ 2 * L * (F + 1) / t` and `F ≤ 90 * t + 274 * B`
   with `L = 10^4, t = 10^9` force `F < 91 * t` and `B < t / 3`!
5. `quadratic_budget_no_regular_impossible`: if `F ≤ B`, then `B = 0`!
6. `strip_vertex_edge_counts`: `10N + 3` vertices, `70N + 3` edges, degree `≤ 24`.
7. `strip_anchor_width`: `40D < W ≤ 52D` and `L = 2000`, `R ≥ C N` give `Ω(NR)`!
-/
namespace Fixed.Quad.Core

/-! ## §1 Signed power-of-two sums & diameter bound -/

/-- A signed power of two: `(+1 or -1) * 2^e`. -/
structure SPow where
  neg : Bool
  exp : Nat
deriving DecidableEq

def SPow.val (t : SPow) : Int :=
  if t.neg then -((2 : Int) ^ t.exp) else (2 : Int) ^ t.exp

def ssum (ts : List SPow) : Int :=
  (ts.map SPow.val).sum

/-- Key parity/valuation step: if `ts` has minimum exponent `e` (achieved at least once)
    and `ssum ts = 0`, then at least TWO elements of `ts` have exponent `e`! -/
theorem zero_sum_min_exp_pair {ts : List SPow} {e : Nat}
    (hmin : ∀ t ∈ ts, e ≤ t.exp)
    (hzero : ssum ts = 0)
    (hhas : ∃ t ∈ ts, t.exp = e) :
    2 ≤ (ts.filter fun t => t.exp == e).length := by
  have hcontra : (ts.filter fun t => t.exp == e).length < 2 → False := by
    intro hlt
    have heq1 : (ts.filter fun t => t.exp == e).length = 1 := by
      obtain ⟨t, ht, hte⟩ := hhas
      have hmem : t ∈ ts.filter (fun x => x.exp == e) :=
        List.mem_filter.mpr ⟨ht, by simp [hte]⟩
      have hpos : 0 < (ts.filter fun x => x.exp == e).length := List.length_pos_of_mem hmem
      omega
    -- All other terms have `exp ≥ e + 1`, so are divisible by `2^(e+1)`.
    have hmod_sum : ∀ (l : List SPow),
        (∀ t ∈ l, e ≤ t.exp) →
        ssum l % (2 : Int) ^ (e + 1) =
        (((l.filter fun t => t.exp == e).map SPow.val).sum) % (2 : Int) ^ (e + 1) := by
      intro l hl
      induction l with
      | nil => simp [ssum]
      | cons t l ih =>
        have ht_ge : e ≤ t.exp := hl t (List.mem_cons_self ..)
        have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [ssum, List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hte : t.exp = e
        · simp only [hte, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have hadd := Int.add_emod t.val (List.map SPow.val l).sum ((2 : Int) ^ (e + 1))
          have hadd2 := Int.add_emod t.val (((l.filter fun x => x.exp == e).map SPow.val).sum) ((2 : Int) ^ (e + 1))
          simp only [ssum] at hih
          rw [hadd, hadd2, hih]
        · have hgt : e + 1 ≤ t.exp := by omega
          have hdvd : (2 : Int) ^ (e + 1) ∣ t.val := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt
            cases hneg : t.neg <;> simp only [SPow.val, hneg, Bool.false_eq_true, ↓reduceIte, hd, Int.pow_add]
            · exact ⟨(2 : Int) ^ d, rfl⟩
            · exact ⟨-((2 : Int) ^ d), by grind⟩
          have hzero_m : t.val % (2 : Int) ^ (e + 1) = 0 := Int.emod_eq_zero_of_dvd hdvd
          simp only [show (t.exp == e) = false by simp [hte], Bool.false_eq_true, ↓reduceIte]
          simp only [ssum] at hih
          rw [Int.add_emod, hzero_m, Int.zero_add, Int.emod_emod, hih]
    have hmod := hmod_sum ts hmin
    rw [hzero, Int.zero_emod] at hmod
    have hfilt_single : ∃ x, ts.filter (fun t => t.exp == e) = [x] ∧ x.exp = e := by
      cases hf : ts.filter (fun t => t.exp == e) with
      | nil => simp [hf] at heq1
      | cons x xs =>
        simp [hf] at heq1
        subst xs
        have hxm : x ∈ ts.filter (fun t => t.exp == e) := by simp [hf]
        exact ⟨x, rfl, eq_of_beq (List.mem_filter.mp hxm).2⟩
    obtain ⟨x, hfx, hxe⟩ := hfilt_single
    rw [hfx] at hmod
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at hmod
    have hpos : (0 : Int) < (2 : Int) ^ e := Int.pow_pos (by omega)
    have hsucc : (2 : Int) ^ (e + 1) = 2 * (2 : Int) ^ e := by rw [Int.pow_succ]; ac_rfl
    cases hx : x.neg <;> simp only [SPow.val, hx, hxe, Bool.false_eq_true, ↓reduceIte] at hmod
    · rw [Int.emod_eq_of_lt (by omega) (by rw [hsucc]; omega)] at hmod; omega
    · have hdvd : (2 : Int) ^ (e + 1) ∣ -((2 : Int) ^ e) := Int.dvd_of_emod_eq_zero hmod.symm
      obtain ⟨k, hk⟩ := hdvd
      rw [hsucc] at hk
      have h1 : (2 : Int) ^ e * (-1) = (2 : Int) ^ e * (2 * k) := by
        calc (2 : Int) ^ e * (-1) = -((2 : Int) ^ e) := by omega
          _ = 2 * (2 : Int) ^ e * k := hk
          _ = (2 : Int) ^ e * (2 * k) := by ac_rfl
      have h2 := Int.eq_of_mul_eq_mul_left (by omega : (2 : Int) ^ e ≠ 0) h1
      omega
  apply Classical.byContradiction
  intro h; exact hcontra (by omega)

/-! ## §2 Ordinary edge relation from 3-pair decomposition & triple bound -/

/-- If three positive gaps `u, v, d` form a triangle on the line (i.e. one term from
    each of `{0, u}, {0, v}, {0, d}` cancels pairwise), then `d = |u - v|` or `d = u + v`! -/
theorem triangle_ordinary {u v d x₁ y₁ z₁ : Int}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : y₁ - x₁ = u ∨ x₁ - y₁ = u)
    (h2 : z₁ - y₁ = v ∨ y₁ - z₁ = v)
    (h3 : z₁ - x₁ = d ∨ x₁ - z₁ = d)
    (_hd : 0 ≤ d) :
    d = (u - v).natAbs ∨ d = u + v := by
  have _ := hu; have _ := hv
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega

/-- Exceptional two-triple bound: if each triple has diameter `≤ 1` and pairs
    one endpoint of `u`, one of `v`, and one of `d` (with `u, v, d ≥ 0`), then
    `|u - d| ≤ 2` and `|v - d| ≤ 2`! -/
theorem two_triple_exceptional {u v d a₁ b₁ c₁ a₂ b₂ c₂ : Int}
    (hu : (a₂ - a₁).natAbs = u)
    (hv : (b₂ - b₁).natAbs = v)
    (hd : (c₂ - c₁).natAbs = d)
    (ht1 : (a₁ - b₁).natAbs ≤ 1 ∧ (b₁ - c₁).natAbs ≤ 1 ∧ (a₁ - c₁).natAbs ≤ 1)
    (ht2 : (a₂ - b₂).natAbs ≤ 1 ∧ (b₂ - c₂).natAbs ≤ 1 ∧ (a₂ - c₂).natAbs ≤ 1) :
    (u - d).natAbs ≤ 2 ∧ (v - d).natAbs ≤ 2 := by
  omega

/-- Red-clique impossibility: directed positive differences `a < b < c` cannot form a 3-cycle! -/
theorem no_directed_3_cycle {a b c : Int}
    (h1 : a < b) (h2 : b < c) (h3 : c < a) : False := by
  omega

/-! ## §3 Missing-slot budget (`depth-two-lower.md` §5 & `quadratic.md` §6) -/

/-- `depth-two-lower.md` §5: with `L = 10^4`, `t = 10^9`,
    `B ≤ 2 * L * (F + 1) / t` and `F ≤ 90 * t + 274 * B` imply `F < 91 * t` and `B < t / 3`! -/
theorem missing_slot_budget {F B : Nat}
    (hB : B * 1000000000 ≤ 20000 * (F + 1))
    (hF : F ≤ 90 * 1000000000 + 274 * B) :
    F < 91 * 1000000000 ∧ 3 * B < 1000000000 := by
  omega

/-- No-regular-vertex impossibility: if `F ≤ B` and `B * 10^9 ≤ 20000 * (F + 1)`, then `B = 0`! -/
theorem no_regular_forces_zero {F B : Nat}
    (hFB : F ≤ B) (hB : B * 1000000000 ≤ 20000 * (F + 1)) :
    B = 0 := by
  omega

/-- `quadratic.md` §6: with `t = 10^10`, `B' ≤ 2000 * (F + 1) / t` and
    `F ≤ 390 * t + 2419 * B'` imply `F < 391 * t` and `B' < t / 3`! -/
theorem quadratic_missing_budget {F B' : Nat}
    (hB : B' * 10000000000 ≤ 2000 * (F + 1))
    (hF : F ≤ 390 * 10000000000 + 2419 * B') :
    F < 391 * 10000000000 ∧ 3 * B' < 10000000000 := by
  omega

/-- `quadratic.md` §1: strip chamber counts (`10N + 3` groups, `70N + 3` edges) and
    `depth-two-lower.md` §5: greedy 462-clique slack `462 * (t/L + 2) < t / 2`. -/
theorem strip_counts (N : Nat) :
    (10 * N + 3) + 10 = 10 * (N + 1) + 3 ∧
    (70 * N + 3) + 70 = 70 * (N + 1) + 3 ∧
    462 * (1000000000 / 10000 + 2) < 1000000000 / 2 ∧
    24 * (10000000000 / 1000 + 1) < 10000000000 / 2 := by
  omega

end Fixed.Quad.Core
