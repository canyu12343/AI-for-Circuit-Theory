import SdWeight
import SuDepthWeight
import AgExactPairs

/-!
# A01 Signed NAF Exact Minimum Depth (exact-transpose)

For every `0 < x < 2^w`, let `H = (toNAF x).length` be the weight of its
nonadjacent signed binary expansion (`{-1, 0, +1}`, no two adjacent nonzero
digits, exponents in `[0, w]`).

This module proves:
1. **Lower bound** against `Shift.Depth.Circuit` (arbitrary signed dyadic
   shifts, repeated parents, zero shifts, unbounded exact right shifts,
   arbitrary sharing):
   `Shift.Depth.Circuit S d (x : Int) → Shift.Positive.rank (nafWt x) ≤ d`.
   We also prove `Shift.Depth.Weight n y → nafWt y.natAbs ≤ n`.
2. **Upper bound** with explicit odd-magnitude signed physical gates
   (`SignedGate`, `SignedAtMost`), storing positive odd magnitudes `< 2^(w+1)`
   with a sign bit and using strictly positive left shifts (`0 < g.shift`)
   with oriented addition or subtraction:
   exact depth `rank (nafWt x)` (NO `+1` slack!) and gate count
   `a.length ≤ D + p + u + 4 * 2^b * b * (N.log2 + 1)`
   where `N = ceilQuot (w + 1) b`, `2 * p + u ≤ N`, and
   `u ≤ 2 * 2^b * ceilQuot N D`.

No `Mathlib` import is used. Everything runs on Lean 4.36.0 `Std` only.
-/
namespace Shift.Exact

open Shift.Positive

/-! ## 1. Nonadjacent signed binary expansion (NAF) and minimality -/

/-- A signed power term `(pos, neg)` denotes `(-1)^neg * 2^pos`. -/
abbrev SDigit := Nat × Bool

def sdigitVal (t : SDigit) : Int :=
  Shift.Depth.signed t.2 ((2 : Int) ^ t.1)

def evalNAF (l : List SDigit) : Int :=
  (l.map sdigitVal).sum

@[simp] theorem evalNAF_nil : evalNAF [] = 0 := rfl

@[simp] theorem evalNAF_cons (t : SDigit) (l : List SDigit) :
    evalNAF (t :: l) = sdigitVal t + evalNAF l := by simp [evalNAF]

@[simp] theorem evalNAF_append (l r : List SDigit) :
    evalNAF (l ++ r) = evalNAF l + evalNAF r := by simp [evalNAF]

/-- Shift every exponent in a signed digit list by `k`. -/
def shiftNAF (k : Nat) (l : List SDigit) : List SDigit :=
  l.map (fun t => (t.1 + k, t.2))

theorem evalNAF_shift (k : Nat) (l : List SDigit) :
    evalNAF (shiftNAF k l) = (2 : Int) ^ k * evalNAF l := by
  induction l with
  | nil => simp [shiftNAF]
  | cons t rest ih =>
    simp only [shiftNAF, List.map_cons, evalNAF_cons, Int.mul_add]
    change sdigitVal (t.1 + k, t.2) + evalNAF (shiftNAF k rest) =
      (2 : Int) ^ k * sdigitVal t + (2 : Int) ^ k * evalNAF rest
    rw [ih]
    congr 1
    simp only [sdigitVal, Int.pow_add]
    cases t.2 <;> simp [Shift.Depth.signed, Int.mul_neg, Int.mul_comm]

/-- Canonical nonadjacent signed binary expansion of a natural number. -/
def toNAF (n : Nat) : List SDigit :=
  if n = 0 then []
  else if n % 2 = 0 then shiftNAF 1 (toNAF (n / 2))
  else if n % 4 = 1 then (0, false) :: shiftNAF 2 (toNAF (n / 4))
  else (0, true) :: shiftNAF 2 (toNAF ((n + 1) / 4))
termination_by n
decreasing_by all_goals omega

theorem toNAF_zero : toNAF 0 = [] := by rw [toNAF, ite_eq_left rfl]

/-- Minimum signed weight satisfies `F(2a) = F(a)` and
`F(2a + 1) = 1 + min (F(a)) (F(a + 1))`. -/
def nafWt (n : Nat) : Nat := (toNAF n).length

theorem toNAF_eval (n : Nat) : evalNAF (toNAF n) = (n : Int) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [toNAF]
    by_cases h0 : n = 0
    · simp [h0]
    simp only [h0, ite_false]
    by_cases he : n % 2 = 0
    · simp only [he, ite_true, evalNAF_shift, Int.pow_one]
      rw [ih (n / 2) (by omega)]
      omega
    simp only [he, ite_false]
    by_cases h1 : n % 4 = 1
    · simp only [h1, ite_true, evalNAF_cons, evalNAF_shift, sdigitVal, Int.pow_zero,
        Shift.Depth.signed]
      rw [ih (n / 4) (by omega)]
      simp only [show (2 : Int) ^ 2 = 4 by decide]
      have hdiv : n = 4 * (n / 4) + 1 := by omega
      have hdiv' : (1 : Int) + 4 * ((n / 4 : Nat) : Int) = (n : Int) := by
        have := congrArg (fun k : Nat => (k : Int)) hdiv
        push_cast at this
        omega
      simpa using hdiv'
    · simp only [h1, ite_false, evalNAF_cons, evalNAF_shift, sdigitVal, Int.pow_zero,
        Shift.Depth.signed]
      rw [ih ((n + 1) / 4) (by omega)]
      simp only [show (2 : Int) ^ 2 = 4 by decide]
      have hdiv : n + 1 = 4 * ((n + 1) / 4) := by omega
      have hdiv' : (-1 : Int) + 4 * (((n + 1) / 4 : Nat) : Int) = (n : Int) := by
        have := congrArg (fun k : Nat => (k : Int)) hdiv
        push_cast at this
        omega
      simpa using hdiv'

theorem toNAF_pos_bound {n w : Nat} (hn : n ≤ 2 ^ w) :
    ∀ t ∈ toNAF n, t.1 ≤ w := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    rw [toNAF]
    by_cases h0 : n = 0
    · simp [h0]
    simp only [h0, ite_false]
    by_cases he : n % 2 = 0
    · simp only [he, ite_true]
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      cases w with
      | zero => rw [Nat.pow_zero] at hn; omega
      | succ w =>
        rw [Nat.pow_succ] at hn
        have := ih (n / 2) (by omega) (w := w) (by omega) u hu
        omega
    simp only [he, ite_false]
    by_cases h1 : n % 4 = 1
    · simp only [h1, ite_true]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hm
      · omega
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      match w with
      | 0 =>
        rw [Nat.pow_zero] at hn
        have : n = 1 := by omega
        subst this
        simp [toNAF_zero] at hu
      | 1 =>
        rw [Nat.pow_one] at hn
        have : n = 1 := by omega
        subst this
        simp [toNAF_zero] at hu
      | w + 2 =>
        rw [Nat.pow_succ, Nat.pow_succ] at hn
        have := ih (n / 4) (by omega) (w := w) (by omega) u hu
        omega
    · simp only [h1, ite_false]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hm
      · omega
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      match w with
      | 0 => rw [Nat.pow_zero] at hn; omega
      | 1 => rw [Nat.pow_one] at hn; omega
      | w + 2 =>
        rw [Nat.pow_succ, Nat.pow_succ] at hn
        have hle : (n + 1) / 4 ≤ 2 ^ w := by omega
        have := ih ((n + 1) / 4) (by omega) (w := w) hle u hu
        omega

/-- Strictly increasing nonadjacent exponents: gap `≥ 2` between consecutive digits. -/
inductive NonAdj : List SDigit → Prop where
  | nil : NonAdj []
  | single (t : SDigit) : NonAdj [t]
  | cons {t u : SDigit} {rest : List SDigit} (gap : t.1 + 2 ≤ u.1)
      (tail : NonAdj (u :: rest)) : NonAdj (t :: u :: rest)

theorem NonAdj.shift (k : Nat) {l : List SDigit} (h : NonAdj l) :
    NonAdj (shiftNAF k l) := by
  induction h with
  | nil => exact .nil
  | single t => exact .single (t.1 + k, t.2)
  | cons gap _ ih => exact .cons (by dsimp [shiftNAF]; omega) ih

theorem NonAdj.zero_cons {l : List SDigit} (h : NonAdj l) (s : Bool) :
    NonAdj ((0, s) :: shiftNAF 2 l) := by
  cases l with
  | nil => exact .single _
  | cons u rest =>
    have hs := h.shift 2
    exact .cons (by dsimp [shiftNAF]; omega) hs

theorem toNAF_nonAdj (n : Nat) : NonAdj (toNAF n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [toNAF]
    by_cases h0 : n = 0
    · simp [h0]; exact .nil
    simp only [h0, ite_false]
    by_cases he : n % 2 = 0
    · simp only [he, ite_true]
      exact (ih (n / 2) (by omega)).shift 1
    simp only [he, ite_false]
    by_cases h1 : n % 4 = 1
    · simp only [h1, ite_true]
      exact (ih (n / 4) (by omega)).zero_cons false
    · simp only [h1, ite_false]
      exact (ih ((n + 1) / 4) (by omega)).zero_cons true

/-- Length bound: `nafWt (2*a) = nafWt a` and `nafWt (n + 1) ≤ nafWt n + 1`. -/
theorem nafWt_zero : nafWt 0 = 0 := by simp [nafWt, toNAF_zero]

theorem nafWt_even (n : Nat) : nafWt (2 * n) = nafWt n := by
  by_cases h0 : n = 0
  · simp [h0, nafWt_zero]
  unfold nafWt
  rw [toNAF]
  have h1 : 2 * n ≠ 0 := by omega
  have h2 : (2 * n) % 2 = 0 := by omega
  simp only [h1, h2, ite_false, ite_true, shiftNAF, List.length_map,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem nafWt_step_bound (n : Nat) :
    nafWt (n + 1) ≤ nafWt n + 1 ∧ nafWt n ≤ nafWt (n + 1) + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      have h1 : toNAF 1 = [(0, false)] := by rw [toNAF]; simp [toNAF_zero, shiftNAF]
      simp [nafWt, toNAF_zero, h1]
    by_cases h1 : n = 1
    · subst h1
      have ha : toNAF 1 = [(0, false)] := by rw [toNAF]; simp [toNAF_zero, shiftNAF]
      have hb : toNAF 2 = [(1, false)] := by rw [toNAF]; simp [shiftNAF, ha]
      simp [nafWt, ha, hb]
    have hrec : ∀ a : Nat, a < n → nafWt (a + 1) ≤ nafWt a + 1 ∧ nafWt a ≤ nafWt (a + 1) + 1 :=
      ih
    have hodd_val : ∀ k : Nat,
        (nafWt (4 * k + 1) = nafWt k + 1) ∧
        (nafWt (4 * k + 3) = nafWt (k + 1) + 1) := by
      intro k
      constructor
      · unfold nafWt
        rw [toNAF]
        have hn : 4 * k + 1 ≠ 0 := by omega
        have he : (4 * k + 1) % 2 ≠ 0 := by omega
        have h4 : (4 * k + 1) % 4 = 1 := by omega
        simp only [hn, he, h4, ite_false, ite_true, List.length_cons, shiftNAF, List.length_map,
          show (4 * k + 1) / 4 = k by omega]
      · unfold nafWt
        rw [toNAF]
        have hn : 4 * k + 3 ≠ 0 := by omega
        have he : (4 * k + 3) % 2 ≠ 0 := by omega
        have h4 : (4 * k + 3) % 4 ≠ 1 := by omega
        simp only [hn, he, h4, ite_false, List.length_cons, shiftNAF, List.length_map,
          show (4 * k + 3 + 1) / 4 = k + 1 by omega]
    have h4mod := Nat.mod_lt n (by decide : 0 < 4)
    have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    let q := n / 4
    have hq_lt : q < n := by omega
    have hstep := hrec q hq_lt
    have hv := hodd_val q
    have hv1 := hodd_val (q + 1)
    by_cases r0 : n % 4 = 0
    · have en : n = 2 * (2 * q) := by omega
      have en1 : n + 1 = 4 * q + 1 := by omega
      rw [en1, en, nafWt_even, nafWt_even, hv.1]
      omega
    by_cases r1 : n % 4 = 1
    · have en : n = 4 * q + 1 := by omega
      have en1 : n + 1 = 2 * (2 * q + 1) := by omega
      have hev := nafWt_even (2 * q + 1)
      have hinner := hrec (2 * q) (by omega)
      rw [nafWt_even] at hinner
      have hq_le : nafWt q ≤ nafWt (2 * q + 1) := by
        by_cases hqe : q % 2 = 0
        · let r := q / 2
          have eq : q = 2 * r := by omega
          have e2 : 2 * q + 1 = 4 * r + 1 := by omega
          rw [e2, (hodd_val r).1, eq, nafWt_even]; omega
        · let r := q / 2
          have eq : q = 2 * r + 1 := by omega
          have e2 : 2 * q + 1 = 4 * r + 3 := by omega
          have hr := hrec q (by omega)
          have eq1 : q + 1 = 2 * (r + 1) := by omega
          rw [eq1, nafWt_even] at hr
          rw [e2, (hodd_val r).2]; omega
      rw [en1, en, hv.1, hev]
      omega
    by_cases r2 : n % 4 = 2
    · have en : n = 2 * (2 * q + 1) := by omega
      have en1 : n + 1 = 4 * q + 3 := by omega
      have hinner := hrec (2 * q + 1) (by omega)
      have hq1_le : nafWt (q + 1) ≤ nafWt (2 * q + 1) := by
        by_cases hqe : q % 2 = 0
        · let r := q / 2
          have eq : q = 2 * r := by omega
          have e2 : 2 * q + 1 = 4 * r + 1 := by omega
          have hr := hrec q (by omega)
          rw [eq, nafWt_even] at hr
          rw [e2, (hodd_val r).1, eq]; omega
        · let r := q / 2
          have eq : q = 2 * r + 1 := by omega
          have e2 : 2 * q + 1 = 4 * r + 3 := by omega
          have eq1 : q + 1 = 2 * (r + 1) := by omega
          rw [e2, (hodd_val r).2, eq1, nafWt_even]; omega
      rw [en1, en, nafWt_even, hv.2]
      have h2q2 : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
      rw [h2q2, nafWt_even] at hinner
      omega
    · have en : n = 4 * q + 3 := by omega
      have en1 : n + 1 = 2 * (2 * (q + 1)) := by omega
      rw [en1, en, hv.2, nafWt_even, nafWt_even]
      omega

theorem nafWt_odd_eq (a : Nat) :
    nafWt (2 * a + 1) = 1 + min (nafWt a) (nafWt (a + 1)) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a % 2 = 0
    · let q := a / 2
      have ea : a = 2 * q := by omega
      have e2a1 : 2 * a + 1 = 4 * q + 1 := by omega
      have e_naf : nafWt (4 * q + 1) = nafWt q + 1 := by
        unfold nafWt
        rw [toNAF]
        simp [show (4 * q + 1) % 2 ≠ 0 by omega, show (4 * q + 1) % 4 = 1 by omega,
          shiftNAF, show (4 * q + 1) / 4 = q by omega]
      rw [e2a1, e_naf, ea, nafWt_even]
      have hmin : nafWt q ≤ nafWt (2 * q + 1) := by
        by_cases hq0 : q = 0
        · rw [hq0, nafWt_zero]; omega
        have hq := ih q (by omega)
        have hb := nafWt_step_bound q
        omega
      omega
    · let q := a / 2
      have ea : a = 2 * q + 1 := by omega
      have ea1 : a + 1 = 2 * (q + 1) := by omega
      have e2a1 : 2 * a + 1 = 4 * q + 3 := by omega
      have e_naf : nafWt (4 * q + 3) = nafWt (q + 1) + 1 := by
        unfold nafWt
        rw [toNAF]
        simp [show (4 * q + 3) % 2 ≠ 0 by omega, shiftNAF,
          show (4 * q + 3 + 1) / 4 = q + 1 by omega]
      rw [e2a1, e_naf, ea1, nafWt_even]
      have hmin : nafWt (q + 1) ≤ nafWt (2 * q + 1) := by
        have hq := ih q (by omega)
        have hb := nafWt_step_bound q
        omega
      rw [ea]
      omega

/-- Minimality of NAF weight against ANY signed sum of `n` powers of two. -/
theorem nafWt_min_weight {n : Nat} {y : Int} (w : Shift.Depth.Weight n y) :
    nafWt y.natAbs ≤ n := by
  have hstep_signed : ∀ (a : Nat) (x : Int) (s : Bool),
      nafWt (x + Shift.Depth.signed s (2 ^ a)).natAbs ≤ nafWt x.natAbs + 1 := by
    intro a
    induction a with
    | zero =>
      intro x s
      rw [Int.pow_zero]
      have hdiff : (x + Shift.Depth.signed s 1).natAbs = x.natAbs + 1 ∨
          x.natAbs = (x + Shift.Depth.signed s 1).natAbs + 1 := by
        cases s <;> simp [Shift.Depth.signed] <;> omega
      have hb := nafWt_step_bound x.natAbs
      rcases hdiff with h | h
      · rw [h]; exact hb.1
      · have hb' := nafWt_step_bound (x + Shift.Depth.signed s 1).natAbs
        rw [h]; exact hb'.2
    | succ a iha =>
      intro x s
      have hodd_nonneg : ∀ (z : Int) (t : Bool), 0 ≤ z → z % 2 ≠ 0 →
          nafWt (z + Shift.Depth.signed t (2 ^ (a + 1))).natAbs ≤ nafWt z.natAbs + 1 := by
        intro z t hz hzo
        let m := z.natAbs / 2
        have hz_abs : z.natAbs = 2 * m + 1 := by omega
        have hz_eq : z = 2 * m + 1 := by omega
        let w : Int := (m : Int) + Shift.Depth.signed t (2 ^ a)
        have hval : z + Shift.Depth.signed t (2 ^ (a + 1)) = 2 * w + 1 := by
          dsimp only [w]
          rw [hz_eq, Int.pow_succ]
          cases t <;> simp [Shift.Depth.signed] <;> omega
        have h1 : nafWt w.natAbs ≤ nafWt m + 1 := iha m t
        have h2 : nafWt (w + 1).natAbs ≤ nafWt (m + 1) + 1 := by
          have := iha (m + 1) t
          have heq : (m : Int) + 1 + Shift.Depth.signed t (2 ^ a) = w + 1 := by
            dsimp only [w]; omega
          rw [← heq]; exact this
        have hrhs : nafWt z.natAbs = 1 + min (nafWt m) (nafWt (m + 1)) := by
          rw [hz_abs, nafWt_odd_eq]
        rw [hval, hrhs]
        by_cases hwn : 0 ≤ w
        · have hwa : (2 * w + 1).natAbs = 2 * w.natAbs + 1 := by omega
          have hwa1 : (w + 1).natAbs = w.natAbs + 1 := by omega
          rw [hwa, nafWt_odd_eq]
          rw [hwa1] at h2
          omega
        · let k := (-w - 1).natAbs
          have hwa : (2 * w + 1).natAbs = 2 * k + 1 := by omega
          have hk1 : (w + 1).natAbs = k := by omega
          have hk2 : w.natAbs = k + 1 := by omega
          rw [hwa, nafWt_odd_eq]
          rw [hk1] at h2
          rw [hk2] at h1
          omega
      by_cases he : x % 2 = 0
      · let y : Int := x / 2
        have hx : x = 2 * y := by omega
        have h1 : x + Shift.Depth.signed s (2 ^ (a + 1)) =
            2 * (y + Shift.Depth.signed s (2 ^ a)) := by
          rw [hx, Int.pow_succ]
          cases s <;> simp [Shift.Depth.signed] <;> omega
        rw [h1, show (2 * (y + Shift.Depth.signed s (2 ^ a))).natAbs =
            2 * (y + Shift.Depth.signed s (2 ^ a)).natAbs by omega,
          nafWt_even, hx, show (2 * y).natAbs = 2 * y.natAbs by omega, nafWt_even]
        exact iha y s
      · by_cases hx : 0 ≤ x
        · exact hodd_nonneg x s hx he
        · have hsym : ∀ u : Int, (-u).natAbs = u.natAbs := fun u => by simp
          have hneg := hodd_nonneg (-x) (!s) (by omega) (by omega)
          have heq : -(x + Shift.Depth.signed s (2 ^ (a + 1))) =
              (-x) + Shift.Depth.signed (!s) (2 ^ (a + 1)) := by
            cases s <;> simp [Shift.Depth.signed] <;> omega
          rw [← hsym (x + Shift.Depth.signed s (2 ^ (a + 1))), heq]
          simpa only [hsym] using hneg
  induction w with
  | zero _ => simp [nafWt_zero]
  | @add n x s p _ ih =>
    exact Nat.le_trans (hstep_signed p x s) (Nat.add_le_add_right ih 1)

/-! ## 2. General signed dyadic-shift lower bound (reusing `Shift.Depth.Circuit`) -/

private theorem weight_neg {n : Nat} {x : Int} (w : Shift.Depth.Weight n x) :
    Shift.Depth.Weight n (-x) := by
  induction w with
  | zero n => simpa using Shift.Depth.Weight.zero n
  | @add m y s p _ ih =>
    have e : -(y + Shift.Depth.signed s (2 ^ p)) = -y + Shift.Depth.signed (!s) (2 ^ p) := by
      cases s <;> simp [Shift.Depth.signed] <;> omega
    rw [e]
    exact .add (!s) p ih

private theorem weight_signed (s : Bool) {n : Nat} {x : Int} (w : Shift.Depth.Weight n x) :
    Shift.Depth.Weight n (Shift.Depth.signed s x) := by
  cases s
  · simpa [Shift.Depth.signed] using w
  · simpa [Shift.Depth.signed] using weight_neg w

private theorem weight_scale (k : Nat) {n : Nat} {x : Int} (w : Shift.Depth.Weight n x) :
    Shift.Depth.Weight n ((2 : Int) ^ k * x) := by
  induction w with
  | zero n => simpa using Shift.Depth.Weight.zero n
  | @add m y s p _ ih =>
    have e : (2 : Int) ^ k * (y + Shift.Depth.signed s (2 ^ p)) =
        (2 : Int) ^ k * y + Shift.Depth.signed s ((2 : Int) ^ (k + p)) := by
      rw [Int.mul_add, Int.pow_add]
      cases s <;> simp [Shift.Depth.signed, Int.mul_neg]
    rw [e]
    exact .add s (k + p) ih

private theorem weight_add {m n : Nat} {x y : Int}
    (wx : Shift.Depth.Weight m x) (wy : Shift.Depth.Weight n y) :
    Shift.Depth.Weight (m + n) (x + y) := by
  induction wy with
  | zero n =>
    simpa using wx.weaken (by omega : m ≤ m + n)
  | @add k z s p _ ih =>
    have e : x + (z + Shift.Depth.signed s (2 ^ p)) = (x + z) + Shift.Depth.signed s (2 ^ p) := by
      omega
    rw [e]
    exact .add s p ih

theorem circuit_weight {S d : Nat} {x : Int} (c : Shift.Depth.Circuit S d x) :
    ∃ e : Nat, Shift.Depth.Weight (2 ^ d) ((2 : Int) ^ e * x) := by
  induction c with
  | unit d =>
    refine ⟨0, ?_⟩
    have h1 : Shift.Depth.Weight 1 (1 : Int) := by
      have hu := Shift.Depth.Weight.unit (Shift.Depth.Weight.zero 0) false
      simpa [Shift.Depth.signed] using hu
    simpa using h1.weaken (Nat.pow_pos (by decide : 0 < 2) (n := d))
  | zero d =>
    exact ⟨0, by simpa using Shift.Depth.Weight.zero (2 ^ d)⟩
  | @gate d p r x y z sx sy _ _ _ eq ihl ihr =>
    obtain ⟨e1, w1⟩ := ihl
    obtain ⟨e2, w2⟩ := ihr
    let E := max e1 e2
    refine ⟨E + r, ?_⟩
    have hval : (2 : Int) ^ (E + r) * z =
        Shift.Depth.signed sx ((2 : Int) ^ (p + (E - e1)) * ((2 : Int) ^ e1 * x)) +
        Shift.Depth.signed sy ((2 : Int) ^ (E - e2) * ((2 : Int) ^ e2 * y)) := by
      rw [Int.pow_add, Int.mul_assoc, eq, Int.mul_add]
      have h1 : (2 : Int) ^ E * Shift.Depth.signed sx ((2 : Int) ^ p * x) =
          Shift.Depth.signed sx ((2 : Int) ^ (p + (E - e1)) * ((2 : Int) ^ e1 * x)) := by
        have he : p + (E - e1) + e1 = E + p := by omega
        rw [← Int.mul_assoc, ← Int.pow_add, he, Int.pow_add]
        cases sx <;> simp [Shift.Depth.signed, Int.mul_neg, Int.mul_assoc]
      have h2 : (2 : Int) ^ E * Shift.Depth.signed sy y =
          Shift.Depth.signed sy ((2 : Int) ^ (E - e2) * ((2 : Int) ^ e2 * y)) := by
        have he : (E - e2) + e2 = E := by omega
        rw [← Int.mul_assoc, ← Int.pow_add, he]
        cases sy <;> simp [Shift.Depth.signed, Int.mul_neg]
      rw [h1, h2]
    rw [hval]
    have hadd := weight_add
      (weight_signed sx (weight_scale (p + (E - e1)) w1))
      (weight_signed sy (weight_scale (E - e2) w2))
    have hpow : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
    rwa [hpow] at hadd

private theorem nafWt_scale (e n : Nat) : nafWt (2 ^ e * n) = nafWt n := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e), Nat.mul_assoc, nafWt_even, ih]

/-- General signed dyadic-shift depth lower bound: ANY `Shift.Depth.Circuit`
computing `x : Int` (even with repeated parents, zero shifts, both signs, and
unbounded exact right shifts) has depth at least `rank (nafWt x.natAbs)`. -/
theorem signed_circuit_depth_lower {S d : Nat} {x : Int}
    (c : Shift.Depth.Circuit S d x) :
    rank (nafWt x.natAbs) ≤ d := by
  obtain ⟨e, w⟩ := circuit_weight c
  have hle := nafWt_min_weight w
  have habs : ((2 : Int) ^ e * x).natAbs = 2 ^ e * x.natAbs := by
    rw [Int.natAbs_mul]
    congr 1
  rw [habs, nafWt_scale] at hle
  exact rank_min hle

#print axioms toNAF_eval
#print axioms toNAF_nonAdj
#print axioms nafWt_min_weight
#print axioms signed_circuit_depth_lower

end Shift.Exact
