import AgExactPairs
import AgExactUnsigned
import AgExactSigned

/-!
# A01 Signed NAF Exact Minimum Depth — Physical Upper Bound (exact-transpose)

For every `0 < x < 2^w`, let `W = w + 1` and `H = nafWt x = (toNAF x).length`.
This module defines the odd-magnitude signed physical circuit model
(`SignedGate`, `SignedPlan`, `SignedTimed`, `SignedReady`, `SignedAtMost`):
- Every wire stores a positive odd magnitude `u < cap` (with `cap = 2^W`), a sign
  bit `neg : Bool`, and its exact arrival depth `d : Nat`.
- Every gate takes two earlier (or unit `1`) operands at depth `≤ d`, applies a
  **strictly positive** left shift `0 < g.shift` to the second operand, and
  computes either `u + 2^s * v` or `|u - 2^s * v|` (oriented sign bit), with
  stored odd magnitude `< cap` and aligned operand `2^s * v < cap`.
- Every `SignedAtMost` witness embeds directly into `Shift.Depth.Circuit`
  (from `SdGates.lean`), so it immediately inherits the general rational-shift
  lower bound `rank (nafWt x) ≤ d`.

Using `AgExactPairs` and the exact-transpose construction, we prove:
- **`exact_signed`**: for every `0 < x < 2^w` and any `b > 0, D > 0`, there is
  a signed physical circuit of **exact** minimum depth `rank (nafWt x)` (no `+1`
  slack!) and gate count
  `a.length ≤ D + p + u + 4 * 2^b * b * (N.log2 + 1)`,
  where `N = ceilQuot (w + 1) b`, `2 * p + u ≤ N`, and
  `u ≤ 2 * 2^b * ceilQuot N D`.
- **`exact_signed_tight`**: pairs `exact_signed` with the general lower bound
  `∀ S d, Shift.Depth.Circuit S d (x : Int) → rank (nafWt x) ≤ d`.

No `Mathlib` import is used. Everything runs on Lean 4.36.0 `Std` only.
-/
namespace Shift.Exact

open Shift.Positive

/-! ## 1. Signed odd-magnitude physical circuit model -/

/-- A signed physical gate with strictly positive left shift `shift > 0`.
`sub = false` computes `low + 2^shift * high`;
`sub = true` computes `|low - 2^shift * high|`. -/
structure SignedGate where
  low : Nat
  high : Nat
  shift : Nat
  sub : Bool
deriving Repr, DecidableEq

def SignedGate.val (g : SignedGate) : Nat :=
  if g.sub then
    if 2 ^ g.shift * g.high ≤ g.low then g.low - 2 ^ g.shift * g.high
    else 2 ^ g.shift * g.high - g.low
  else g.low + 2 ^ g.shift * g.high

def SignedGate.outNeg (g : SignedGate) (sLo sHi : Bool) : Bool :=
  if g.sub then
    if 2 ^ g.shift * g.high ≤ g.low then sLo else sHi
  else sLo

theorem signed_odd_join (u v s : Nat) (sub : Bool) (ho : u % 2 = 1) (hs : 0 < s) :
    (SignedGate.mk u v s sub).val % 2 = 1 := by
  cases s with
  | zero => omega
  | succ s =>
    have hev : (2 ^ (s + 1) * v) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, Nat.mul_assoc]
      omega
    unfold SignedGate.val
    cases sub <;> dsimp only
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true]; split <;> omega

theorem SignedGate.eval_int (g : SignedGate) (sLo sHi : Bool)
    (halign : g.sub = false → sLo = sHi) (hdiff : g.sub = true → sLo ≠ sHi) :
    Shift.Depth.signed (g.outNeg sLo sHi) (g.val : Int) =
      Shift.Depth.signed sLo (g.low : Int) +
      Shift.Depth.signed sHi ((2 : Int) ^ g.shift * (g.high : Int)) := by
  unfold SignedGate.outNeg SignedGate.val
  have hpow : ((2 ^ g.shift * g.high : Nat) : Int) = (2 : Int) ^ g.shift * (g.high : Int) := by
    push_cast; rfl
  cases hs : g.sub
  · have he := halign hs
    subst he
    simp only [Bool.false_eq_true, ite_false]
    cases sLo <;> simp [Shift.Depth.signed, hpow] <;> omega
  · have hd := hdiff hs
    simp only [ite_true]
    split
    · case isTrue hle =>
      have hle' : (2 : Int) ^ g.shift * (g.high : Int) ≤ (g.low : Int) := by
        rw [← hpow]; exact_mod_cast hle
      cases sLo <;> cases sHi <;> simp [Shift.Depth.signed] at hd ⊢ <;> omega
    · case isFalse hlt =>
      have hlt' : (g.low : Int) < (2 : Int) ^ g.shift * (g.high : Int) := by
        rw [← hpow]; exact_mod_cast Nat.lt_of_not_le hlt
      cases sLo <;> cases sHi <;> simp [Shift.Depth.signed] at hd ⊢ <;> omega

/-- Each entry records `(gate, depth)`. Positive odd magnitudes are stored on
wires; signs are carried along outgoing gate edges (`scalar.md` §3). -/
abbrev SignedPlan := List (SignedGate × Nat)

def SignedReady (a : SignedPlan) (u : Nat) (d : Nat) : Prop :=
  u % 2 = 1 ∧ (u = 1 ∨ ∃ row ∈ a, row.1.val = u ∧ row.2 ≤ d)

inductive SignedTimed (cap : Nat) : SignedPlan → Prop where
  | empty : SignedTimed cap []
  | step {a : SignedPlan} {g : SignedGate} {d : Nat}
      (h : SignedTimed cap a)
      (lo : SignedReady a g.low d)
      (hi : SignedReady a g.high d)
      (pos : 0 < g.shift)
      (boundVal : g.val < cap)
      (boundLow : g.low < cap)
      (boundShift : 2 ^ g.shift * g.high < cap) :
      SignedTimed cap ((g, d + 1) :: a)

theorem SignedReady.unit (a : SignedPlan) (d : Nat) : SignedReady a 1 d :=
  ⟨rfl, Or.inl rfl⟩

theorem SignedReady.mono {a c : SignedPlan} {u : Nat} {d : Nat}
    (h : SignedReady a u d) (sub : a ⊆ c) : SignedReady c u d := by
  rcases h with ⟨odd, e | ⟨r, hr, ev, le⟩⟩
  · exact ⟨odd, Or.inl e⟩
  · exact ⟨odd, Or.inr ⟨r, sub hr, ev, le⟩⟩

theorem SignedReady.later {a : SignedPlan} {u : Nat} {d e : Nat}
    (h : SignedReady a u d) (de : d ≤ e) : SignedReady a u e := by
  rcases h with ⟨odd, eq | ⟨r, hr, ev, le⟩⟩
  · exact ⟨odd, Or.inl eq⟩
  · exact ⟨odd, Or.inr ⟨r, hr, ev, Nat.le_trans le de⟩⟩

theorem SignedReady.head {a : SignedPlan} {g : SignedGate} {d : Nat}
    (ho : g.val % 2 = 1) : SignedReady ((g, d) :: a) g.val d :=
  ⟨ho, Or.inr ⟨(g, d), List.mem_cons_self .., rfl, Nat.le_refl _⟩⟩

/-- Physical signed circuit with exact output `x` at depth `≤ D`
and all stored/aligned odd magnitudes strictly below `cap`. -/
def SignedAtMost (cap D x : Nat) (a : SignedPlan) : Prop :=
  SignedTimed cap a ∧ SignedReady a x D ∧ ∀ row ∈ a, row.2 ≤ D

/-- Every `SignedTimed` wire embeds into `Shift.Depth.Circuit cap d (u : Int)`
with zero depth overhead (signs are placed on gate edges). -/
theorem SignedTimed.to_circuit {cap : Nat} {a : SignedPlan} (ok : SignedTimed cap a)
    {u : Nat} {d : Nat} (r : SignedReady a u d) :
    Shift.Depth.Circuit cap d (u : Int) := by
  induction ok generalizing u d with
  | empty =>
    rcases r.2 with rfl | ⟨_, h, _⟩
    · simpa using Shift.Depth.Circuit.unit (S := cap) d
    · cases h
  | @step a g m _ lo hi pos bVal _ bShift ih =>
    rcases r.2 with rfl | ⟨row, mem, ev, le⟩
    · simpa using Shift.Depth.Circuit.unit (S := cap) d
    rcases List.mem_cons.mp mem with rfl | tail
    · have cLo := ih lo
      have cHi := ih hi
      have hcap : g.shift ≤ cap := by
        have h1 : 1 ≤ g.high := by have := hi.1; omega
        have h2 : 2 ^ g.shift ≤ 2 ^ g.shift * g.high := Nat.le_mul_of_pos_right _ h1
        have h3 : g.shift < 2 ^ g.shift := Nat.lt_two_pow_self
        omega
      have hgate : Shift.Depth.Circuit cap (m + 1) (g.val : Int) := by
        unfold SignedGate.val
        cases g.sub
        · refine .gate (p := g.shift) (r := 0) false false cHi cLo hcap ?_
          simp only [Bool.false_eq_true, ite_false, Int.pow_zero, Int.one_mul, Shift.Depth.signed]
          push_cast; omega
        · by_cases hle : 2 ^ g.shift * g.high ≤ g.low
          · refine .gate (p := g.shift) (r := 0) true false cHi cLo hcap ?_
            simp only [ite_true, hle, Int.pow_zero, Int.one_mul, Shift.Depth.signed]
            have hsub : ((g.low - 2 ^ g.shift * g.high : Nat) : Int) =
                (g.low : Int) - ((2 ^ g.shift * g.high : Nat) : Int) := by
              exact Int.ofNat_sub hle
            rw [hsub]
            push_cast
            omega
          · refine .gate (p := g.shift) (r := 0) false true cHi cLo hcap ?_
            simp only [ite_true, hle, ite_false, Int.pow_zero, Int.one_mul, Shift.Depth.signed]
            have hsub : ((2 ^ g.shift * g.high - g.low : Nat) : Int) =
                ((2 ^ g.shift * g.high : Nat) : Int) - (g.low : Int) := by
              exact Int.ofNat_sub (Nat.le_of_not_le hle)
            rw [hsub]
            push_cast
            omega
      exact (ev ▸ hgate).weaken le
    · exact ih ⟨r.1, Or.inr ⟨row, tail, ev, le⟩⟩

/-- Any `SignedAtMost` witness satisfies the general rational-shift lower bound. -/
theorem SignedAtMost.minimum {cap D x : Nat} {a : SignedPlan} (h : SignedAtMost cap D x a) :
    rank (nafWt x) ≤ D := by
  have hc := h.1.to_circuit h.2.1
  have := signed_circuit_depth_lower hc
  simpa using this

/-- Trim a signed schedule at depth `d`. -/
def signedClip (d : Nat) (a : SignedPlan) : SignedPlan :=
  a.filter (fun z => decide (z.2 ≤ d))

theorem SignedReady.clip {a : SignedPlan} {u d t : Nat}
    (h : SignedReady a u d) (ht : d ≤ t) : SignedReady (signedClip t a) u d := by
  rcases h with ⟨odd, e | ⟨r, hr, ev, le⟩⟩
  · exact ⟨odd, Or.inl e⟩
  · exact ⟨odd, Or.inr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true (Nat.le_trans le ht)⟩, ev, le⟩⟩

theorem SignedTimed.clip {a : SignedPlan} {cap : Nat} (h : SignedTimed cap a) (t : Nat) :
    SignedTimed cap (signedClip t a) := by
  induction h with
  | empty => exact .empty
  | @step a g d _ lo hi p bv bl bs ih =>
    by_cases ht : d + 1 ≤ t
    · have dt : d ≤ t := by omega
      simpa [signedClip, ht] using SignedTimed.step ih (lo.clip dt) (hi.clip dt) p bv bl bs
    · simpa [signedClip, ht] using ih

theorem signed_trim {cap d x : Nat} {a : SignedPlan}
    (ok : SignedTimed cap a) (h : SignedReady a x d) :
    SignedAtMost cap d x (signedClip d a) ∧ (signedClip d a).length ≤ a.length :=
  ⟨⟨ok.clip d, h.clip (Nat.le_refl d), fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2⟩,
    List.length_filter_le _ _⟩

/-! ## 2. Signed packet combine helper (width `< cap` from nonadjacency) -/

/-- Combine two signed odd-magnitude wires at distinct exponents `p ≠ q`
whose aligned operands and sum magnitude are strictly below `cap`. -/
theorem signed_combine {cap p q u v d : Nat} {sU sV : Bool} {x y : Int} {a : SignedPlan}
    (ok : SignedTimed cap a)
    (hu : SignedReady a u d) (hv : SignedReady a v d)
    (ex : x = Shift.Depth.signed sU ((2 : Int) ^ p * (u : Int)))
    (ey : y = Shift.Depth.signed sV ((2 : Int) ^ q * (v : Int)))
    (ne : p ≠ q)
    (hsum_lt : (x + y).natAbs / 2 ^ min p q < cap)
    (hu_lt : u < cap) (hv_lt : v < cap)
    (hal_lt : if p < q then 2 ^ (q - p) * v < cap else 2 ^ (p - q) * u < cap) :
    ∃ (g : SignedGate) (sOut : Bool),
      SignedTimed cap ((g, d + 1) :: a) ∧
      SignedReady ((g, d + 1) :: a) g.val (d + 1) ∧
      x + y = Shift.Depth.signed sOut ((2 : Int) ^ min p q * (g.val : Int)) := by
  have hput : ∀ {p1 p2 u1 u2 : Nat} {s1 s2 : Bool} {z1 z2 : Int},
      SignedReady a u1 d → SignedReady a u2 d →
      z1 = Shift.Depth.signed s1 ((2 : Int) ^ p1 * (u1 : Int)) →
      z2 = Shift.Depth.signed s2 ((2 : Int) ^ p2 * (u2 : Int)) →
      p1 < p2 →
      (z1 + z2).natAbs / 2 ^ p1 < cap →
      u1 < cap → 2 ^ (p2 - p1) * u2 < cap →
      ∃ (g : SignedGate) (sOut : Bool),
        SignedTimed cap ((g, d + 1) :: a) ∧
        SignedReady ((g, d + 1) :: a) g.val (d + 1) ∧
        z1 + z2 = Shift.Depth.signed sOut ((2 : Int) ^ p1 * (g.val : Int)) := by
    intro p1 p2 u1 u2 s1 s2 z1 z2 h1 h2 ez1 ez2 hlt hbd hu1 hsh
    let sub := s1 != s2
    let g : SignedGate := ⟨u1, u2, p2 - p1, sub⟩
    have hpos : 0 < g.shift := Nat.sub_pos_of_lt hlt
    have hsame : g.sub = false → s1 = s2 := by
      intro h; cases s1 <;> cases s2 <;> simp [g, sub] at h ⊢
    have hdiff : g.sub = true → s1 ≠ s2 := by
      intro h; cases s1 <;> cases s2 <;> simp [g, sub] at h ⊢
    have heval : z1 + z2 = Shift.Depth.signed (g.outNeg s1 s2) ((2 : Int) ^ p1 * (g.val : Int)) := by
      rw [ez1, ez2]
      have hfac : Shift.Depth.signed s1 ((2 : Int) ^ p1 * (u1 : Int)) +
          Shift.Depth.signed s2 ((2 : Int) ^ p2 * (u2 : Int)) =
          (2 : Int) ^ p1 * (Shift.Depth.signed s1 (u1 : Int) +
            Shift.Depth.signed s2 ((2 : Int) ^ (p2 - p1) * (u2 : Int))) := by
        rw [Int.mul_add]
        have hp2 : (2 : Int) ^ p1 * (2 : Int) ^ (p2 - p1) = (2 : Int) ^ p2 := by
          rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        congr 1
        · cases s1 <;> simp [Shift.Depth.signed, Int.mul_neg]
        · rw [← hp2]
          cases s2 <;> simp [Shift.Depth.signed, Int.mul_neg, Int.mul_assoc]
      rw [hfac, ← g.eval_int s1 s2 hsame hdiff]
      cases g.outNeg s1 s2 <;> simp [Shift.Depth.signed, Int.mul_neg]
    have hg_eq : g.val = (z1 + z2).natAbs / 2 ^ p1 := by
      have habs : (z1 + z2).natAbs = 2 ^ p1 * g.val := by
        rw [heval]
        cases g.outNeg s1 s2 <;> simp [Shift.Depth.signed, Int.natAbs_mul]
      rw [habs, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
    have hbv : g.val < cap := by rw [hg_eq]; exact hbd
    have hok' : SignedTimed cap ((g, d + 1) :: a) :=
      .step ok h1 h2 hpos hbv hu1 hsh
    exact ⟨g, g.outNeg s1 s2, hok', SignedReady.head (signed_odd_join _ _ _ _ h1.1 hpos), heval⟩
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · rw [Nat.min_eq_left (Nat.le_of_lt h)] at hsum_lt ⊢
    simp only [h, ite_true] at hal_lt
    exact hput hu hv ex ey h hsum_lt hu_lt hal_lt
  · rw [Nat.min_eq_right (Nat.le_of_lt h)] at hsum_lt ⊢
    rw [Int.add_comm x y] at hsum_lt ⊢
    have hnlt : ¬ p < q := by omega
    simp only [hnlt, ite_false] at hal_lt
    exact hput hv hu ey ex h hsum_lt hv_lt hal_lt

/-! ## 3. Embedding positive `Shift.Positive.Plan` into `SignedPlan` -/

theorem embed_ready {a : Plan} {u d : Nat} (h : Ready a u d) :
    SignedReady (a.map (fun r => (⟨r.1.low, r.1.high, r.1.shift, false⟩, r.2))) u d := by
  rcases h with ⟨odd, rfl | ⟨r, hr, ev, le⟩⟩
  · exact ⟨odd, Or.inl rfl⟩
  · exact ⟨odd, Or.inr ⟨(⟨r.1.low, r.1.high, r.1.shift, false⟩, r.2),
      List.mem_map_of_mem hr, by dsimp [SignedGate.val, Gate.val] at ev ⊢; exact ev, le⟩⟩

theorem embed_timed {x cap : Nat} {a : Plan} (ok : Timed x a) (hx : x < cap) :
    SignedTimed cap (a.map (fun r => (⟨r.1.low, r.1.high, r.1.shift, false⟩, r.2))) := by
  induction ok with
  | empty => exact .empty
  | @step a g d _ lo hi p bd ih =>
    have hlow_le : g.low ≤ x := Nat.le_trans (Nat.le_add_right _ _) bd
    have hsh_le : 2 ^ g.shift * g.high ≤ x := Nat.le_trans (Nat.le_add_left _ _) bd
    refine .step ih (embed_ready lo) (embed_ready hi) p
      (by dsimp [SignedGate.val, Gate.val] at bd ⊢; omega)
      (by dsimp only; omega) (by dsimp only; omega)

/-! ## 4. Nonadjacent subsets `SubNAF` and exact magnitude bounds -/

/-- A list of distinct nonadjacent signed digits with all exponents `< W`.
Closed under permutation and under taking disjoint subsets of `toNAF x`. -/
def SubNAF (W : Nat) (l : List SDigit) : Prop :=
  (∀ t ∈ l, t.1 < W) ∧
  (l.map Prod.fst).Nodup ∧
  ∀ t ∈ l, ∀ u ∈ l, t ≠ u → (t.1 + 2 ≤ u.1 ∨ u.1 + 2 ≤ t.1)

theorem SubNAF.nil (W : Nat) : SubNAF W [] := ⟨by simp, by simp, by simp⟩

theorem SubNAF.perm {W : Nat} {l r : List SDigit} (h : SubNAF W l) (p : l.Perm r) :
    SubNAF W r :=
  ⟨fun t ht => h.1 t (p.mem_iff.mpr ht),
    (p.map Prod.fst).nodup h.2.1,
    fun t ht u hu hne => h.2.2 t (p.mem_iff.mpr ht) u (p.mem_iff.mpr hu) hne⟩

/-- Every `SubNAF W` list satisfies `(evalNAF l).natAbs < 2^W` (in fact `< (2/3) * 2^W`). -/
theorem SubNAF.abs_lt_pow {W : Nat} {l : List SDigit} (h : SubNAF W l) :
    (evalNAF l).natAbs < 2 ^ W := by
  -- Prove the sharper `3 * |evalNAF l| < 2^(W + 1)` by strong induction on `W`.
  suffices sharp : ∀ (M : Nat) (ls : List SDigit), SubNAF M ls →
      3 * (evalNAF ls).natAbs < 2 ^ (M + 1) by
    have hs := sharp W l h
    rw [Nat.pow_succ] at hs
    omega
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro ls hls
    by_cases hempty : ls = []
    · subst hempty; simp [evalNAF]; exact Nat.pow_pos (by decide)
    -- Extract a maximum-exponent element `mx`
    have hex_max : ∃ mx ∈ ls, ∀ u ∈ ls, u.1 ≤ mx.1 := by
      clear ih hls
      induction ls with
      | nil => contradiction
      | cons a rest ihr =>
        cases rest with
        | nil => exact ⟨a, List.mem_cons_self .., by simp⟩
        | cons b rr =>
          obtain ⟨m, hm, hle⟩ := ihr (by simp)
          by_cases hab : m.1 ≤ a.1
          · refine ⟨a, List.mem_cons_self .., fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Nat.le_refl _
            · exact Nat.le_trans (hle u hu') hab
          · refine ⟨m, List.mem_cons_of_mem _ hm, fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · omega
            · exact hle u hu'
    obtain ⟨mx, hmx_mem, hmx_max⟩ := hex_max
    obtain ⟨s1, s2, heq_ls⟩ := List.mem_iff_append.mp hmx_mem
    let rest := s1 ++ s2
    have hperm : ls.Perm (mx :: rest) := by rw [heq_ls]; exact List.perm_middle
    have heval_eq : evalNAF ls = sdigitVal mx + evalNAF rest := by
      have hp : (ls.map sdigitVal).Perm ((mx :: rest).map sdigitVal) := hperm.map sdigitVal
      have hsum : ∀ {x y : List Int}, x.Perm y → x.sum = y.sum := by
        intro x y p
        induction p with
        | nil => rfl
        | cons _ _ ihp => simp only [List.sum_cons, ihp]
        | swap _ _ _ => simp only [List.sum_cons]; omega
        | trans _ _ i j => exact i.trans j
      have := hsum hp
      simpa [evalNAF] using this
    have hmx_lt : mx.1 < M := hls.1 mx hmx_mem
    have hmx_abs : (sdigitVal mx).natAbs = 2 ^ mx.1 := by
      unfold sdigitVal
      cases mx.2 <;> simp [Shift.Depth.signed]
    have hrest_sub : ∀ u ∈ rest, u.1 + 2 ≤ mx.1 := by
      intro u hu
      have hu_mem : u ∈ ls := hperm.mem_iff.mpr (List.mem_cons_of_mem _ hu)
      have hne : u ≠ mx := by
        intro heq
        have hnd := (hperm.map Prod.fst).nodup hls.2.1
        rw [List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (by rw [← heq]; exact List.mem_map_of_mem hu)
      have hgap := hls.2.2 u hu_mem mx hmx_mem hne
      have hle := hmx_max u hu_mem
      omega
    by_cases hsmall : mx.1 ≤ 1
    · have hrest_nil : rest = [] := by
        cases hrr : rest with
        | nil => rfl
        | cons u _ =>
          have := hrest_sub u (by rw [hrr]; exact List.mem_cons_self ..)
          omega
      rw [heval_eq, hrest_nil, evalNAF_nil, Int.add_zero, hmx_abs]
      have hpos : 0 < 2 ^ mx.1 := Nat.pow_pos (by decide)
      have h2 : 2 ^ (mx.1 + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (mx.1 + 1) = 2 * 2 ^ mx.1 := by rw [Nat.pow_succ]; omega
      have h4 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ]; omega
      omega
    · have hrest_naf : SubNAF (mx.1 - 1) rest := by
        refine ⟨fun u hu => by have := hrest_sub u hu; omega, ?_, ?_⟩
        · have hnd := (hperm.map Prod.fst).nodup hls.2.1
          rw [List.map_cons, List.nodup_cons] at hnd
          exact hnd.2
        · intro u hu v hv hne
          exact hls.2.2 u (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hu))
            v (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hv)) hne
      have hrec := ih (mx.1 - 1) (by omega) rest hrest_naf
      have htri : (evalNAF ls).natAbs ≤ (sdigitVal mx).natAbs + (evalNAF rest).natAbs := by
        rw [heval_eq]; omega
      have hpow_mx : 2 ^ (mx.1 - 1 + 1) = 2 ^ mx.1 := by
        congr 1; omega
      rw [hpow_mx] at hrec
      have hpow_M : 2 ^ (mx.1 + 2) ≤ 2 ^ (M + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_exp : 2 ^ (mx.1 + 2) = 4 * 2 ^ mx.1 := by
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      omega

/-- Every nonempty `SubNAF W` list has a unique minimum exponent `p < W` and
evaluates to `signed s (2^p * u)` with `u` odd and `0 < u < 2^W`. -/
theorem SubNAF.valuation {W : Nat} {l : List SDigit} (h : SubNAF W l) (ne : l ≠ []) :
    ∃ (p u : Nat) (s : Bool),
      p < W ∧ u % 2 = 1 ∧ 0 < u ∧ u < 2 ^ W ∧
      (∀ t ∈ l, p ≤ t.1) ∧
      evalNAF l = Shift.Depth.signed s ((2 : Int) ^ p * (u : Int)) := by
  have hex_min : ∃ mn ∈ l, ∀ u ∈ l, mn.1 ≤ u.1 := by
    clear h
    induction l with
    | nil => contradiction
    | cons a rest ih =>
      cases rest with
      | nil => exact ⟨a, List.mem_cons_self .., by simp⟩
      | cons b rr =>
        obtain ⟨m, hm, hle⟩ := ih (by simp)
        by_cases hab : a.1 ≤ m.1
        · refine ⟨a, List.mem_cons_self .., fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Nat.le_refl _
          · exact Nat.le_trans hab (hle u hu')
        · refine ⟨m, List.mem_cons_of_mem _ hm, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · exact hle u hu'
  obtain ⟨mn, hmn_mem, hmn_min⟩ := hex_min
  obtain ⟨s1, s2, heq_l⟩ := List.mem_iff_append.mp hmn_mem
  let rest := s1 ++ s2
  have hperm : l.Perm (mn :: rest) := by rw [heq_l]; exact List.perm_middle
  have hsum : ∀ {x y : List Int}, x.Perm y → x.sum = y.sum := by
    intro x y p
    induction p with
    | nil => rfl
    | cons _ _ ihp => simp only [List.sum_cons, ihp]
    | swap _ _ _ => simp only [List.sum_cons]; omega
    | trans _ _ i j => exact i.trans j
  have heval_eq : evalNAF l = sdigitVal mn + evalNAF rest := by
    have := hsum (hperm.map sdigitVal)
    simpa [evalNAF] using this
  -- Factor `2^(mn.1 + 1)` out of `evalNAF rest`.
  have hdvd_rest : ∃ q : Int, evalNAF rest = (2 : Int) ^ (mn.1 + 1) * q := by
    have hgt_rest : ∀ u ∈ rest, mn.1 + 1 ≤ u.1 := by
      intro u hu
      have hu_mem : u ∈ l := hperm.mem_iff.mpr (List.mem_cons_of_mem _ hu)
      have hne : u ≠ mn := by
        intro heq
        have hnd := (hperm.map Prod.fst).nodup h.2.1
        rw [List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (by rw [← heq]; exact List.mem_map_of_mem hu)
      have hgap := h.2.2 u hu_mem mn hmn_mem hne
      have hle := hmn_min u hu_mem
      omega
    have haux : ∀ ls : List SDigit, (∀ u ∈ ls, mn.1 + 1 ≤ u.1) →
        ∃ q : Int, evalNAF ls = (2 : Int) ^ (mn.1 + 1) * q := by
      intro ls
      induction ls with
      | nil => intro _; exact ⟨0, by simp [evalNAF]⟩
      | cons u rr ihr =>
        intro hgt
        obtain ⟨q, hq⟩ := ihr (fun x hx => hgt x (List.mem_cons_of_mem _ hx))
        have hge := hgt u (List.mem_cons_self ..)
        have hpow : (2 : Int) ^ u.1 = (2 : Int) ^ (mn.1 + 1) * (2 : Int) ^ (u.1 - (mn.1 + 1)) := by
          rw [← Int.pow_add, Nat.add_sub_of_le hge]
        refine ⟨Shift.Depth.signed u.2 ((2 : Int) ^ (u.1 - (mn.1 + 1))) + q, ?_⟩
        rw [evalNAF_cons, hq, Int.mul_add]
        congr 1
        unfold sdigitVal
        rw [hpow]
        cases u.2 <;> simp [Shift.Depth.signed, Int.mul_neg]
    exact haux rest hgt_rest
  obtain ⟨q, hq⟩ := hdvd_rest
  let k : Int := 1 + Shift.Depth.signed mn.2 (2 * q)
  have hk_odd : k.natAbs % 2 = 1 := by
    dsimp only [k]
    cases mn.2 <;> simp [Shift.Depth.signed] <;> omega
  have heval_k : evalNAF l = Shift.Depth.signed mn.2 ((2 : Int) ^ mn.1 * k) := by
    rw [heval_eq, hq, Int.pow_succ]
    dsimp only [sdigitVal, k]
    cases mn.2 <;> simp [Shift.Depth.signed, Int.mul_add, Int.mul_neg, Int.mul_assoc] <;> omega
  let sOut := if 0 ≤ k then mn.2 else !mn.2
  have heval_out : evalNAF l = Shift.Depth.signed sOut ((2 : Int) ^ mn.1 * (k.natAbs : Int)) := by
    rw [heval_k]
    dsimp only [sOut]
    by_cases hk : 0 ≤ k
    · simp only [hk, ite_true]
      congr 2; omega
    · simp only [hk, ite_false]
      have hk_neg : (k.natAbs : Int) = -k := by omega
      rw [hk_neg]
      cases mn.2 <;> simp [Shift.Depth.signed, Int.mul_neg]
  have habs_lt : (evalNAF l).natAbs < 2 ^ W := h.abs_lt_pow
  have hu_lt : k.natAbs < 2 ^ W := by
    have heq_abs : (evalNAF l).natAbs = 2 ^ mn.1 * k.natAbs := by
      rw [heval_out]
      cases sOut <;> simp [Shift.Depth.signed, Int.natAbs_mul]
    have hle : k.natAbs ≤ 2 ^ mn.1 * k.natAbs :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
    omega
  exact ⟨mn.1, k.natAbs, sOut, h.1 mn hmn_mem, hk_odd, by omega, hu_lt, hmn_min, heval_out⟩

/-! ## 5. Signed bit packets and exact dyadic prefix merge -/

structure SBitPacket where
  bit : Nat
  raw : Int
  level : Nat
  supp : List SDigit

def SBitPacket.room (p : SBitPacket) : Nat := 2 ^ p.level

def sbitCash (f : SBitPacket → Nat) (l : List SBitPacket) : Nat := (l.map f).sum

def sbitSum (l : List SBitPacket) : Int := (l.map SBitPacket.raw).sum

@[simp] theorem sbitCash_nil (f : SBitPacket → Nat) : sbitCash f [] = 0 := rfl
@[simp] theorem sbitCash_cons (f : SBitPacket → Nat) (p : SBitPacket) (l : List SBitPacket) :
    sbitCash f (p :: l) = f p + sbitCash f l := by simp [sbitCash]
@[simp] theorem sbitCash_append (f : SBitPacket → Nat) (l r : List SBitPacket) :
    sbitCash f (l ++ r) = sbitCash f l + sbitCash f r := by simp [sbitCash]
@[simp] theorem sbitSum_nil : sbitSum [] = 0 := rfl
@[simp] theorem sbitSum_cons (p : SBitPacket) (l : List SBitPacket) :
    sbitSum (p :: l) = p.raw + sbitSum l := by simp [sbitSum]
@[simp] theorem sbitSum_append (l r : List SBitPacket) :
    sbitSum (l ++ r) = sbitSum l + sbitSum r := by simp [sbitSum]

theorem sbitCash_perm {l r : List SBitPacket} (f : SBitPacket → Nat) (p : l.Perm r) :
    sbitCash f l = sbitCash f r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sbitCash_cons, ih]
  | swap _ _ _ => simp only [sbitCash_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem sbitSum_perm {l r : List SBitPacket} (p : l.Perm r) :
    sbitSum l = sbitSum r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sbitSum_cons, ih]
  | swap _ _ _ => simp only [sbitSum_cons]; omega
  | trans _ _ i j => exact i.trans j

/-- A signed bit packet is valid when its wire computes `raw = evalNAF supp`
at depth `level` with `supp` nonempty and `bit` its minimum exponent. -/
def SBitServes (W : Nat) (a : SignedPlan) (p : SBitPacket) : Prop :=
  p.supp ≠ [] ∧
  evalNAF p.supp = p.raw ∧
  (∀ t ∈ p.supp, p.bit ≤ t.1) ∧
  ∃ u s, u % 2 = 1 ∧ u < 2 ^ W ∧ SignedReady a u p.level ∧
    p.raw = Shift.Depth.signed s ((2 : Int) ^ p.bit * (u : Int))

theorem SBitServes.mono {W : Nat} {a c : SignedPlan} {p : SBitPacket}
    (h : SBitServes W a p) (sub : a ⊆ c) : SBitServes W c p := by
  obtain ⟨hne, hev, hmin, u, s, ho, hlt, hr, eq⟩ := h
  exact ⟨hne, hev, hmin, u, s, ho, hlt, hr.mono sub, eq⟩

def SBitBin (W : Nat) (a : SignedPlan) (l : List SBitPacket) : Prop :=
  ∀ p ∈ l, SBitServes W a p

theorem SBitBin.mono {W : Nat} {a c : SignedPlan} {l : List SBitPacket}
    (h : SBitBin W a l) (sub : a ⊆ c) : SBitBin W c l :=
  fun p hp => (h p hp).mono sub

private theorem join_sbit_packets {W : Nat} {a : SignedPlan} {p q : SBitPacket}
    (ok : SignedTimed (2 ^ W) a) (hp : SBitServes W a p) (hq : SBitServes W a q)
    (hne : p.bit ≠ q.bit)
    (hsub : SubNAF W (p.supp ++ q.supp)) :
    ∃ (z : SBitPacket) (row : SignedGate × Nat),
      SignedTimed (2 ^ W) (row :: a) ∧ SBitServes W (row :: a) z ∧
      z.raw = p.raw + q.raw ∧ z.level = max p.level q.level + 1 ∧
      z.supp = p.supp ++ q.supp ∧ (z.bit = p.bit ∨ z.bit = q.bit) := by
  obtain ⟨hp_ne, hp_ev, hp_min, u, sU, hu_odd, hu_lt, hu_r, hp_eq⟩ := hp
  obtain ⟨hq_ne, hq_ev, hq_min, v, sV, hv_odd, hv_lt, hv_r, hq_eq⟩ := hq
  have _ := hu_odd
  have _ := hv_odd
  let d := max p.level q.level
  have hsum_ev : evalNAF (p.supp ++ q.supp) = p.raw + q.raw := by
    rw [evalNAF_append, hp_ev, hq_ev]
  have hsum_abs_lt : (p.raw + q.raw).natAbs < 2 ^ W := by
    rw [← hsum_ev]; exact hsub.abs_lt_pow
  have hsum_div_lt : (p.raw + q.raw).natAbs / 2 ^ min p.bit q.bit < 2 ^ W :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hsum_abs_lt
  have hq_abs : q.raw.natAbs = 2 ^ q.bit * v := by
    rw [hq_eq]; cases sV <;> simp [Shift.Depth.signed, Int.natAbs_mul]
  have hp_abs : p.raw.natAbs = 2 ^ p.bit * u := by
    rw [hp_eq]; cases sU <;> simp [Shift.Depth.signed, Int.natAbs_mul]
  have hp_sub : SubNAF W p.supp :=
    ⟨fun t ht => hsub.1 t (List.mem_append_left _ ht),
      (List.nodup_append.mp (by rw [← List.map_append]; exact hsub.2.1)).1,
      fun t ht x hx => hsub.2.2 t (List.mem_append_left _ ht) x (List.mem_append_left _ hx)⟩
  have hq_sub : SubNAF W q.supp :=
    ⟨fun t ht => hsub.1 t (List.mem_append_right _ ht),
      (List.nodup_append.mp (by rw [← List.map_append]; exact hsub.2.1)).2.1,
      fun t ht x hx => hsub.2.2 t (List.mem_append_right _ ht) x (List.mem_append_right _ hx)⟩
  have hal_lt : if p.bit < q.bit then 2 ^ (q.bit - p.bit) * v < 2 ^ W
      else 2 ^ (p.bit - q.bit) * u < 2 ^ W := by
    split
    · case isTrue hlt =>
      have hq_lt : q.raw.natAbs < 2 ^ W := by rw [← hq_ev]; exact hq_sub.abs_lt_pow
      rw [hq_abs] at hq_lt
      have hle : 2 ^ (q.bit - p.bit) * v ≤ 2 ^ q.bit * v :=
        Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    · case isFalse _ =>
      have hp_lt : p.raw.natAbs < 2 ^ W := by rw [← hp_ev]; exact hp_sub.abs_lt_pow
      rw [hp_abs] at hp_lt
      have hle : 2 ^ (p.bit - q.bit) * u ≤ 2 ^ p.bit * u :=
        Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) (by omega))
      omega
  obtain ⟨g, sOut, hok, hr, heq⟩ := signed_combine (d := d) ok
    (hu_r.later (Nat.le_max_left _ _)) (hv_r.later (Nat.le_max_right _ _))
    hp_eq hq_eq hne hsum_div_lt hu_lt hv_lt hal_lt
  have hmin_all : ∀ t ∈ p.supp ++ q.supp, min p.bit q.bit ≤ t.1 := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact Nat.le_trans (Nat.min_le_left _ _) (hp_min t h)
    · exact Nat.le_trans (Nat.min_le_right _ _) (hq_min t h)
  have hg_lt : g.val < 2 ^ W := by
    have habs : (p.raw + q.raw).natAbs = 2 ^ min p.bit q.bit * g.val := by
      rw [heq]; cases sOut <;> simp [Shift.Depth.signed, Int.natAbs_mul]
    have hle : g.val ≤ 2 ^ min p.bit q.bit * g.val :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
    omega
  have hg_odd : g.val % 2 = 1 := hr.1
  let z : SBitPacket := ⟨min p.bit q.bit, p.raw + q.raw, d + 1, p.supp ++ q.supp⟩
  have hz_serves : SBitServes W ((g, d + 1) :: a) z :=
    ⟨by change p.supp ++ q.supp ≠ []; simp [hp_ne], hsum_ev, hmin_all, g.val, sOut, hg_odd, hg_lt, hr, heq⟩
  have hbit_or : z.bit = p.bit ∨ z.bit = q.bit := by
    dsimp only [z]
    by_cases hlt : p.bit ≤ q.bit
    · exact Or.inl (Nat.min_eq_left hlt)
    · exact Or.inr (Nat.min_eq_right (by omega))
  exact ⟨z, (g, d + 1), hok, hz_serves, rfl, rfl, rfl, hbit_or⟩

private theorem least_sbit {l : List SBitPacket} (ne : l ≠ []) :
    ∃ p r, l.Perm (p :: r) ∧ ∀ q ∈ r, p.level ≤ q.level := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    by_cases hl : l = []
    · subst l; exact ⟨p, [], .refl _, by simp⟩
    obtain ⟨q, r, perm, min⟩ := ih hl
    by_cases h : p.level ≤ q.level
    · refine ⟨p, q :: r, perm.cons p, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hr
      · exact h
      · exact Nat.le_trans h (min _ hr)
    · refine ⟨q, p :: r, (perm.cons p).trans (List.Perm.swap _ _ _), fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hr
      · omega
      · exact min _ hr

private theorem divides_sbit {n : Nat} {l : List SBitPacket}
    (le : ∀ p ∈ l, n ≤ p.level) : 2 ^ n ∣ sbitCash SBitPacket.room l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [sbitCash_cons]
    exact Nat.dvd_add (Nat.pow_dvd_pow _ (le p (List.mem_cons_self ..)))
      (ih (fun q hq => le _ (List.mem_cons_of_mem _ hq)))

private theorem budget_step_sbit {d : Nat} {p q z : SBitPacket} {r : List SBitPacket}
    (h : sbitCash SBitPacket.room (p :: q :: r) ≤ 2 ^ d)
    (min1 : p.level ≤ q.level) (min2 : ∀ x ∈ r, q.level ≤ x.level)
    (eq : z.level = max p.level q.level + 1) :
    sbitCash SBitPacket.room (z :: r) ≤ 2 ^ d := by
  have pos : 0 < 2 ^ p.level := Nat.pow_pos (by decide)
  simp only [sbitCash_cons, SBitPacket.room] at h ⊢
  rw [eq, Nat.max_eq_right min1, Nat.pow_succ]
  have le : q.level ≤ d :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  obtain ⟨m, hm⟩ := divides_sbit min2
  obtain ⟨n, hn⟩ := Nat.pow_dvd_pow 2 le
  have less : m + 1 < n := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ q.level)
    rw [Nat.mul_succ]; omega
  have enough := Nat.mul_le_mul_left (2 ^ q.level) (show m + 2 ≤ n by omega)
  rw [Nat.mul_add] at enough
  omega

private theorem finish_sbits_aux {W d : Nat} {a : SignedPlan} {l : List SBitPacket}
    (fuel : Nat) (hf : l.length ≤ fuel)
    (ok : SignedTimed (2 ^ W) a) (all : SBitBin W a l)
    (dist : (l.map SBitPacket.bit).Nodup)
    (hsub : SubNAF W (l.flatMap SBitPacket.supp))
    (hpos : 0 < sbitSum l) (hodd : (sbitSum l).natAbs % 2 = 1)
    (budget : sbitCash SBitPacket.room l ≤ 2 ^ d) :
    ∃ c : SignedPlan, SignedTimed (2 ^ W) c ∧
      SignedReady c (sbitSum l).natAbs d ∧
      c.length + 1 ≤ a.length + l.length := by
  induction fuel generalizing a l with
  | zero =>
    have : l = [] := by simpa using hf
    simp [this] at hpos
  | succ n ih =>
    have neu : l ≠ [] := by intro h; simp [h] at hpos
    obtain ⟨p, s, perm, min1⟩ := least_sbit neu
    by_cases last : s = []
    · subst s
      have av := all p (perm.mem_iff.mpr (List.mem_cons_self ..))
      have val : sbitSum l = p.raw := by rw [sbitSum_perm perm]; simp
      have room : sbitCash SBitPacket.room l = 2 ^ p.level := by
        rw [sbitCash_perm _ perm]; simp [SBitPacket.room]
      rw [room] at budget
      obtain ⟨_, _, _, u, sP, _, _, hr, peq⟩ := av
      rw [val] at hpos hodd ⊢
      have hp_abs : p.raw.natAbs = 2 ^ p.bit * u := by
        rw [peq]; cases sP <;> simp [Shift.Depth.signed, Int.natAbs_mul]
      have hbit0 : p.bit = 0 := by
        cases hpb : p.bit with
        | zero => rfl
        | succ k =>
          rw [hpb, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc] at hp_abs
          omega
      have hu_eq : p.raw.natAbs = u := by rw [hp_abs, hbit0]; simp
      rw [hu_eq]
      have count := perm.length_eq
      exact ⟨a, ok, hr.later ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp budget),
        by rw [count]; simp⟩
    obtain ⟨q, r, rest, min2⟩ := least_sbit last
    have pair := perm.trans (rest.cons p)
    have pq := min1 q (rest.mem_iff.mpr (List.mem_cons_self ..))
    have nd := (pair.map SBitPacket.bit).nodup dist
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd
    have vals := sbitSum_perm pair
    simp only [sbitSum_cons] at vals
    have first := all p (pair.mem_iff.mpr (List.mem_cons_self ..))
    have second := all q (pair.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hperm_supp : ((p.supp ++ q.supp) ++ r.flatMap SBitPacket.supp).Perm
        (l.flatMap SBitPacket.supp) := by
      have hp_f : ((p :: q :: r).flatMap SBitPacket.supp).Perm (l.flatMap SBitPacket.supp) := by
        have haux : ∀ {l1 l2 : List SBitPacket}, l1.Perm l2 →
            (l1.flatMap SBitPacket.supp).Perm (l2.flatMap SBitPacket.supp) := by
          intro l1 l2 pm
          induction pm with
          | nil => exact .refl _
          | cons a _ ihp => exact ihp.append_left a.supp
          | swap a b rr =>
            simp only [List.flatMap_cons]
            have h1 : (b.supp ++ (a.supp ++ rr.flatMap SBitPacket.supp)).Perm
                ((b.supp ++ a.supp) ++ rr.flatMap SBitPacket.supp) := by
              simp only [List.append_assoc]; exact .refl _
            have h2 : (a.supp ++ (b.supp ++ rr.flatMap SBitPacket.supp)).Perm
                ((a.supp ++ b.supp) ++ rr.flatMap SBitPacket.supp) := by
              simp only [List.append_assoc]; exact .refl _
            exact h1.trans ((List.perm_append_comm.append_right _).trans h2.symm)
          | trans _ _ i j => exact i.trans j
        exact haux pair.symm
      simpa only [List.flatMap_cons, List.append_assoc] using hp_f
    have hsub_all := hsub.perm hperm_supp.symm
    have hsub_pq : SubNAF W (p.supp ++ q.supp) := by
      refine ⟨fun t ht => hsub_all.1 t (List.mem_append_left _ ht),
        (List.nodup_append.mp (by rw [← List.map_append]; exact hsub_all.2.1)).1,
        fun t ht x hx => hsub_all.2.2 t (List.mem_append_left _ ht) x (List.mem_append_left _ hx)⟩
    obtain ⟨z, row, h, bz, val, lev, zsupp, pos⟩ := join_sbit_packets ok first second nd.1.1 hsub_pq
    have bin : SBitBin W (row :: a) (z :: r) := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hr
      · exact bz
      · exact (all _ (pair.mem_iff.mpr (by simp [hr]))).mono (fun _ hu => List.mem_cons_of_mem _ hu)
    have nd' : ((z :: r).map SBitPacket.bit).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      exact ⟨by rcases pos with e | e <;> rw [e]; exact nd.1.2; exact nd.2.1, nd.2.2⟩
    have val' : sbitSum (z :: r) = sbitSum l := by rw [sbitSum_cons]; omega
    have hsub' : SubNAF W ((z :: r).flatMap SBitPacket.supp) := by
      simpa only [List.flatMap_cons, zsupp] using hsub_all
    have size := pair.length_eq
    simp only [List.length_cons] at size
    rw [sbitCash_perm _ pair] at budget
    obtain ⟨c, okc, ready, price⟩ := ih (l := z :: r) (by rw [List.length_cons]; omega)
      h bin nd' hsub' (by rw [val']; exact hpos) (by rw [val']; exact hodd)
      (budget_step_sbit budget pq min2 lev)
    rw [val'] at ready
    simp only [List.length_cons] at price
    exact ⟨c, okc, ready, by omega⟩

theorem finish_sbits {W d : Nat} {a : SignedPlan} {l : List SBitPacket}
    (ok : SignedTimed (2 ^ W) a) (all : SBitBin W a l)
    (dist : (l.map SBitPacket.bit).Nodup)
    (hsub : SubNAF W (l.flatMap SBitPacket.supp))
    (hpos : 0 < sbitSum l) (hodd : (sbitSum l).natAbs % 2 = 1)
    (budget : sbitCash SBitPacket.room l ≤ 2 ^ d) :
    ∃ c : SignedPlan, SignedTimed (2 ^ W) c ∧
      SignedReady c (sbitSum l).natAbs d ∧
      c.length + 1 ≤ a.length + l.length :=
  finish_sbits_aux l.length (Nat.le_refl _) ok all dist hsub hpos hodd budget

/-! ## 6. Nonadjacent pattern enumeration & exact block decomposition -/

/-- All nonadjacent signed digit patterns inside `[0, b)`.
Count satisfies `(nafPatterns b).length ≤ 2^(b+1)`. -/
def nafPatterns : Nat → List (List SDigit)
  | 0 => [[]]
  | 1 => [[], [(0, false)], [(0, true)]]
  | b + 2 =>
    (nafPatterns (b + 1)).map (shiftNAF 1) ++
    (nafPatterns b).map (fun p => (0, false) :: shiftNAF 2 p) ++
    (nafPatterns b).map (fun p => (0, true) :: shiftNAF 2 p)

theorem nafPatterns_length_le (b : Nat) : (nafPatterns b).length ≤ 2 ^ (b + 1) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    match b with
    | 0 => simp [nafPatterns]
    | 1 => simp [nafPatterns]
    | b + 2 =>
      rw [nafPatterns, List.length_append, List.length_append,
        List.length_map, List.length_map, List.length_map]
      have h1 := ih (b + 1) (by omega)
      have h2 := ih b (by omega)
      have hp : 2 ^ (b + 2 + 1) = 2 ^ (b + 1 + 1) + 2 * 2 ^ (b + 1) := by
        have e1 : 2 ^ (b + 2 + 1) = 2 * 2 ^ (b + 2) := by rw [Nat.pow_succ]; omega
        have e2 : 2 ^ (b + 1 + 1) = 2 * 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
        rw [e1, show b + 2 = b + 1 + 1 by omega, e2]; omega
      omega

theorem mem_nafPatterns {b : Nat} {l : List SDigit}
    (hna : NonAdj l) (hb : ∀ t ∈ l, t.1 < b) : l ∈ nafPatterns b := by
  induction b using Nat.strongRecOn generalizing l with
  | ind b ih =>
    match b with
    | 0 =>
      cases l with
      | nil => simp [nafPatterns]
      | cons t _ => have := hb t (List.mem_cons_self ..); omega
    | 1 =>
      cases l with
      | nil => simp [nafPatterns]
      | cons t rest =>
        have ht : t.1 = 0 := by have := hb t (List.mem_cons_self ..); omega
        cases rest with
        | nil =>
          cases t with
          | mk p s =>
            dsimp only at ht; subst ht
            cases s <;> simp [nafPatterns]
        | cons u _ =>
          cases hna with
          | cons gap _ => have := hb u (List.mem_cons_of_mem _ (List.mem_cons_self ..)); omega
    | b + 2 =>
      rw [nafPatterns, List.mem_append, List.mem_append]
      cases l with
      | nil =>
        left; left
        exact List.mem_map.mpr ⟨[], ih (b + 1) (by omega) .nil (by simp), rfl⟩
      | cons t rest =>
        cases ht0 : t.1 with
        | zero =>
          cases t with
          | mk p s =>
            dsimp only at ht0; subst ht0
            have hrest_ge : ∀ u ∈ rest, 2 ≤ u.1 := by
              clear ih hb
              cases rest with
              | nil => simp
              | cons u rr =>
                cases hna with
                | cons gap tail =>
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · omega
                  · have hmono : ∀ {a : SDigit} {ls : List SDigit}, NonAdj (a :: ls) →
                        ∀ y ∈ ls, a.1 ≤ y.1 := by
                      intro a ls hna'
                      induction ls generalizing a with
                      | nil => simp
                      | cons v vr ihv =>
                        cases hna' with
                        | cons g tl =>
                          intro y hy
                          rcases List.mem_cons.mp hy with rfl | hy'
                          · omega
                          · have := ihv tl y hy'; omega
                    have := hmono tail x hx'
                    omega
            let unsh := rest.map (fun u => (u.1 - 2, u.2))
            have hsh_eq : shiftNAF 2 unsh = rest := by
              clear ih hb hna
              induction rest with
              | nil => rfl
              | cons u rr ihr =>
                have hu := hrest_ge u (List.mem_cons_self ..)
                simp only [unsh, shiftNAF, List.map_cons]
                congr 1
                · cases u; dsimp only at hu ⊢; congr 1; omega
                · exact ihr (fun x hx => hrest_ge x (List.mem_cons_of_mem _ hx))
            have hunsh_na : NonAdj unsh := by
              have haux : ∀ ls : List SDigit, NonAdj ls →
                  (∀ u ∈ ls, 2 ≤ u.1) → NonAdj (ls.map (fun u => (u.1 - 2, u.2))) := by
                intro ls hna' hge
                induction hna' with
                | nil => exact .nil
                | single a => exact .single _
                | @cons a c rr gap tl ihl =>
                  have ha := hge a (List.mem_cons_self ..)
                  have hc := hge c (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                  exact .cons (by dsimp only; omega)
                    (ihl (fun x hx => hge x (List.mem_cons_of_mem _ hx)))
              cases hna with
              | single _ => exact .nil
              | cons _ tl => exact haux _ tl hrest_ge
            have hunsh_lt : ∀ u ∈ unsh, u.1 < b := by
              intro u hu
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
              have hx1 := hb x (List.mem_cons_of_mem _ hx)
              have hx2 := hrest_ge x hx
              omega
            have hmem := ih b (by omega) hunsh_na hunsh_lt
            cases s with
            | false =>
              left; right
              exact List.mem_map.mpr ⟨unsh, hmem, by rw [hsh_eq]⟩
            | true =>
              right
              exact List.mem_map.mpr ⟨unsh, hmem, by rw [hsh_eq]⟩
        | succ k =>
          have hall_pos : ∀ u ∈ (t :: rest), 1 ≤ u.1 := by
            clear ih hb
            have hmono : ∀ {a : SDigit} {ls : List SDigit}, NonAdj (a :: ls) →
                ∀ y ∈ ls, a.1 ≤ y.1 := by
              intro a ls hna'
              induction ls generalizing a with
              | nil => simp
              | cons v vr ihv =>
                cases hna' with
                | cons g tl =>
                  intro y hy
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · omega
                  · have := ihv tl y hy'; omega
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · omega
            · have := hmono hna u hu'; omega
          let unsh := (t :: rest).map (fun u => (u.1 - 1, u.2))
          have hsh_eq : shiftNAF 1 unsh = t :: rest := by
            clear ih hb hna
            have haux : ∀ ls : List SDigit, (∀ u ∈ ls, 1 ≤ u.1) →
                shiftNAF 1 (ls.map (fun u => (u.1 - 1, u.2))) = ls := by
              intro ls hge
              induction ls with
              | nil => rfl
              | cons u rr ihr =>
                have hu := hge u (List.mem_cons_self ..)
                simp only [shiftNAF, List.map_cons]
                congr 1
                · cases u; dsimp only at hu ⊢; congr 1; omega
                · exact ihr (fun x hx => hge x (List.mem_cons_of_mem _ hx))
            exact haux (t :: rest) hall_pos
          have hunsh_na : NonAdj unsh := by
            have haux : ∀ ls : List SDigit, NonAdj ls →
                (∀ u ∈ ls, 1 ≤ u.1) → NonAdj (ls.map (fun u => (u.1 - 1, u.2))) := by
              intro ls hna' hge
              induction hna' with
              | nil => exact .nil
              | single a => exact .single _
              | @cons a c rr gap tl ihl =>
                have ha := hge a (List.mem_cons_self ..)
                have hc := hge c (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                exact .cons (by dsimp only; omega)
                  (ihl (fun x hx => hge x (List.mem_cons_of_mem _ hx)))
            exact haux (t :: rest) hna hall_pos
          have hunsh_lt : ∀ u ∈ unsh, u.1 < b + 1 := by
            intro u hu
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
            have hx1 := hb x hx
            have hx2 := hall_pos x hx
            omega
          left; left
          exact List.mem_map.mpr ⟨unsh, ih (b + 1) (by omega) hunsh_na hunsh_lt, hsh_eq⟩

/-- Any nodup list of nonempty nonadjacent patterns in `[0, b)` has length `< 2^(b+1)`. -/
theorem naf_colors_le {b : Nat} (l : List (List SDigit))
    (hnd : l.Nodup) (hne : ∀ p ∈ l, p ≠ [])
    (hna : ∀ p ∈ l, NonAdj p) (hb : ∀ p ∈ l, ∀ t ∈ p, t.1 < b) :
    l.length ≤ 2 ^ (b + 1) - 1 := by
  have hsub : l ⊆ (nafPatterns b).erase [] := by
    intro p hp
    have hmem := mem_nafPatterns (hna p hp) (hb p hp)
    have hne' := hne p hp
    exact (List.mem_erase_of_ne hne').mpr hmem
  have hlen := hnd.length_le_of_subset hsub
  have hnil : [] ∈ nafPatterns b := mem_nafPatterns .nil (by simp)
  have herase : ((nafPatterns b).erase []).length = (nafPatterns b).length - 1 :=
    List.length_erase_of_mem hnil
  have hbound := nafPatterns_length_le b
  omega

/-- Extract block `k` of a signed digit list `l` (positions in `[b*k, b*(k+1))`,
shifted down by `b * k`). -/
def blockDigits (b k : Nat) (l : List SDigit) : List SDigit :=
  (l.filter (fun t => decide (b * k ≤ t.1 ∧ t.1 < b * (k + 1)))).map
    (fun t => (t.1 - b * k, t.2))

def extractSBlocks (b N : Nat) (l : List SDigit) : List (Block (List SDigit)) :=
  (List.range N).filterMap (fun k =>
    let d := blockDigits b k l
    if d = [] then none else some ⟨k, d⟩)

theorem NonAdj.filter {l : List SDigit} (h : NonAdj l) (pred : SDigit → Bool) :
    NonAdj (l.filter pred) := by
  have haux : ∀ (ls : List SDigit), NonAdj ls →
      match ls with
      | [] => True
      | a :: rest => ∀ y ∈ rest, a.1 + 2 ≤ y.1 := by
    intro ls hna
    induction hna with
    | nil => trivial
    | single _ => simp
    | @cons x y rr gap tl ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact gap
      · have := ih z hz'; omega
  induction h with
  | nil => exact .nil
  | single t =>
    simp only [List.filter]
    cases pred t
    · exact .nil
    · exact .single t
  | @cons t u rest gap tl ih =>
    have hsub := haux (t :: u :: rest) (.cons gap tl)
    have hflt_cons : (t :: u :: rest).filter pred =
        if pred t then t :: (u :: rest).filter pred else (u :: rest).filter pred := by
      simp [List.filter_cons]
    rw [hflt_cons]
    by_cases ht : pred t = true
    · simp only [ht, ite_true]
      cases hf : (u :: rest).filter pred with
      | nil => exact .single t
      | cons v vr =>
        have hv_mem : v ∈ u :: rest := (List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self ..)).1
        have hgap : t.1 + 2 ≤ v.1 := hsub v hv_mem
        have htl : NonAdj (v :: vr) := by rw [← hf]; exact ih
        exact .cons hgap htl
    · simp only [ht, Bool.false_eq_true, ite_false]
      exact ih

/-- Unroll all signed digits belonging to a list of colored blocks. -/
def sblocksToDigits (b : Nat) (bs : List (Block (List SDigit))) : List SDigit :=
  bs.flatMap (fun bl => shiftNAF (b * bl.pos) bl.color)

theorem extractSBlocks_spec {b N : Nat} {l : List SDigit} (_hb : 0 < b)
    (hna : NonAdj l) (hbound : ∀ t ∈ l, t.1 < b * N) :
    let bs := extractSBlocks b N l
    (∀ bl ∈ bs, bl.pos < N ∧ bl.color ≠ [] ∧ NonAdj bl.color ∧ ∀ t ∈ bl.color, t.1 < b) ∧
    (bs.map Block.pos).Nodup ∧
    bs.length ≤ N ∧
    (sblocksToDigits b bs).Perm l := by
  have hshift_back : ∀ k : Nat,
      shiftNAF (b * k) (blockDigits b k l) =
      l.filter (fun t => decide (b * k ≤ t.1 ∧ t.1 < b * (k + 1))) := by
    intro k
    unfold shiftNAF blockDigits
    rw [List.map_map]
    have haux : ∀ ls : List SDigit,
        (∀ t ∈ ls, b * k ≤ t.1) →
        ls.map (fun t => ((t.1 - b * k) + b * k, t.2)) = ls := by
      intro ls hge
      induction ls with
      | nil => rfl
      | cons t rr iht =>
        have ht := hge t (List.mem_cons_self ..)
        simp only [List.map_cons]
        congr 1
        · cases t; dsimp only at ht ⊢; congr 1; omega
        · exact iht (fun x hx => hge x (List.mem_cons_of_mem _ hx))
    exact haux _ (fun t ht => (of_decide_eq_true (List.mem_filter.mp ht).2).1)
  have hpart : ∀ k : Nat,
      let bs_k := (List.range k).filterMap (fun j =>
        let d := blockDigits b j l
        if d = [] then none else some ⟨j, d⟩)
      (sblocksToDigits b bs_k).Perm (l.filter (fun t => decide (t.1 < b * k))) := by
    intro k
    induction k with
    | zero =>
      simp [sblocksToDigits]
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append]
      have hsplit : (l.filter (fun t => decide (t.1 < b * (k + 1)))).Perm
          (l.filter (fun t => decide (t.1 < b * k)) ++
            l.filter (fun t => decide (b * k ≤ t.1 ∧ t.1 < b * (k + 1)))) := by
        let curr := l.filter (fun t => decide (t.1 < b * (k + 1)))
        have hp := (List.filter_append_perm (fun t : SDigit => decide (t.1 < b * k)) curr).symm
        have hf1 : curr.filter (fun t => decide (t.1 < b * k)) =
            l.filter (fun t => decide (t.1 < b * k)) := by
          simp only [curr, List.filter_filter]
          apply List.filter_congr
          intro t _
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          have : b * k ≤ b * (k + 1) := Nat.mul_le_mul_left b (Nat.le_succ k)
          constructor
          · rintro ⟨h1, _⟩; exact h1
          · intro h1; exact ⟨h1, by omega⟩
        have hf2 : curr.filter (fun t => !decide (t.1 < b * k)) =
            l.filter (fun t => decide (b * k ≤ t.1 ∧ t.1 < b * (k + 1))) := by
          simp only [curr, List.filter_filter]
          apply List.filter_congr
          intro t _
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        rw [hf1, hf2] at hp
        exact hp
      simp only [sblocksToDigits, List.flatMap_append]
      by_cases hne : blockDigits b k l = []
      · have hflt_nil : l.filter (fun t => decide (b * k ≤ t.1 ∧ t.1 < b * (k + 1))) = [] := by
          rw [← hshift_back k, hne]; rfl
        simp only [List.filterMap_cons, hne, ite_true, List.filterMap_nil, List.flatMap_nil,
          List.append_nil]
        rw [hflt_nil, List.append_nil] at hsplit
        exact ih.trans hsplit.symm
      · simp only [List.filterMap_cons, hne, ite_false, List.filterMap_nil, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, hshift_back k]
        exact (ih.append (.refl _)).trans hsplit.symm
  have hperm_all : (sblocksToDigits b (extractSBlocks b N l)).Perm l := by
    have h := hpart N
    have hself : l.filter (fun t => decide (t.1 < b * N)) = l := by
      rw [List.filter_eq_self]
      intro t ht; exact decide_eq_true (hbound t ht)
    rwa [hself] at h
  have hbl_prop : ∀ bl ∈ extractSBlocks b N l,
      bl.pos < N ∧ bl.color ≠ [] ∧ NonAdj bl.color ∧ ∀ t ∈ bl.color, t.1 < b := by
    intro bl hbl
    obtain ⟨k, hk, hsome⟩ := List.mem_filterMap.mp hbl
    by_cases he : blockDigits b k l = []
    · simp [he] at hsome
    · simp only [he, ite_false, Option.some.injEq] at hsome
      subst hsome
      have hk_lt : k < N := List.mem_range.mp hk
      have hna_f := hna.filter (fun t => decide (b * k ≤ t.1 ∧ t.1 < b * (k + 1)))
      have hna_sh : NonAdj (blockDigits b k l) := by
        have haux : ∀ ls : List SDigit, NonAdj ls →
            (∀ u ∈ ls, b * k ≤ u.1) →
            NonAdj (ls.map (fun u => (u.1 - b * k, u.2))) := by
          intro ls hn hge
          induction hn with
          | nil => exact .nil
          | single a => exact .single _
          | @cons a c rr gap tl iht =>
            have ha := hge a (List.mem_cons_self ..)
            have hc := hge c (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            exact .cons (by dsimp only; omega)
              (iht (fun x hx => hge x (List.mem_cons_of_mem _ hx)))
        exact haux _ hna_f (fun u hu => (of_decide_eq_true (List.mem_filter.mp hu).2).1)
      have hlt_b : ∀ t ∈ blockDigits b k l, t.1 < b := by
        intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        have := of_decide_eq_true (List.mem_filter.mp hu).2
        rw [Nat.mul_succ] at this
        omega
      exact ⟨hk_lt, he, hna_sh, hlt_b⟩
  have hnd : ((extractSBlocks b N l).map Block.pos).Nodup := by
    have haux : ∀ ks : List Nat, ks.Nodup →
        ((ks.filterMap (fun k =>
          let d := blockDigits b k l
          if d = [] then none else some (Block.mk k d))).map Block.pos).Nodup := by
      intro ks hks
      induction ks with
      | nil => simp
      | cons k rr ihr =>
        rw [List.nodup_cons] at hks
        simp only [List.filterMap_cons]
        by_cases he : blockDigits b k l = []
        · simp only [he, ite_true]; exact ihr hks.2
        · simp only [he, ite_false, List.map_cons, List.nodup_cons]
          refine ⟨?_, ihr hks.2⟩
          intro hm
          obtain ⟨bl, hbl, hpos_eq⟩ := List.mem_map.mp hm
          obtain ⟨k', hk', hs'⟩ := List.mem_filterMap.mp hbl
          by_cases he' : blockDigits b k' l = []
          · simp [he'] at hs'
          · simp only [he', ite_false, Option.some.injEq] at hs'
            subst hs'
            exact hks.1 (hpos_eq ▸ hk')
    exact haux (List.range N) List.nodup_range
  have hlen : (extractSBlocks b N l).length ≤ N := by
    unfold extractSBlocks
    have h := List.length_filterMap_le (f := fun k =>
      let d := blockDigits b k l
      if d = [] then none else some (Block.mk k d)) (List.range N)
    exact Nat.le_trans h (by simp)
  exact ⟨hbl_prop, hnd, hlen, hperm_all⟩

#print axioms SignedAtMost.minimum
#print axioms signed_combine
#print axioms finish_sbits
#print axioms naf_colors_le
#print axioms extractSBlocks_spec

end Shift.Exact
