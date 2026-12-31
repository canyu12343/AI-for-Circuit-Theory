import AgExactOutput

/-!
# A01 General Dyadic-Rational-Shift Lower Bounds (`AgExactDyadic`)

This module establishes the general lower bounds for both unsigned (addition-only)
and signed (addition/subtraction) circuits whose intermediate nodes may hold
arbitrary exact dyadic rationals `z / 2^k` and whose gates may independently scale
left and right parents by arbitrary integer exponents `el, er : Int`, together
with free output scaling.

Contents:
1. Nonnegative dyadic rationals `DyadicNat` (pairs `(num, denomExp)` denoting
   `num / 2^denomExp`, with cross-multiplication equality `DyadicNat.Eq`) and
   signed dyadic rationals `DyadicInt` (`(num : Int, denomExp : Nat)` with
   `DyadicInt.Eq`).
2. Both inductive semantic circuit models (`PosDyadicCircuit`, `SignedDyadicCircuit`)
   and explicit finite DAG syntax (`PosDyadicDag`, `SignedDyadicDag`) with
   independent integer parent shifts, arbitrary sharing, and free output shifts,
   plus soundness (`PosDyadicDag.to_circuit`, `SignedDyadicDag.to_circuit`).
3. Projections from the physical free-output-shift circuits of `AgExactOutput`
   (`UnsignedOutput.to_posDyadic`, `SignedOutput.to_signedDyadic`).
4. Denominator-clearing induction along the output tree producing an integer
   circuit of the exact same depth (`PosCircuit d M` / `Shift.Depth.Circuit S d M`)
   and an explicit sum of at most `2^d` positioned terms, without assuming the
   existence of any normalized circuit or decomposition in the hypotheses.
5. General lower bounds `pos_dyadic_nat_depth_lower` (`rank (wt x) ≤ d`) and
   `signed_dyadic_nat_depth_lower` (`rank (nafWt x) ≤ d`), plus separation and
   negative/zero-cancellation examples (`x = 7` cannot be computed at depth 1 in
   `PosDyadicCircuit`, while `SignedDyadicCircuit` achieves depth 1 and supports
   negative dyadic intermediates and exact zero cancellation).

No `Mathlib` import is used. Everything runs on Lean 4.36.0 `Std` only.
-/
namespace Shift.Exact

open Shift.Positive

/-! ## 1. Nonnegative dyadic rationals `DyadicNat` -/

/-- A nonnegative dyadic rational representing `num / 2^denomExp`. -/
structure DyadicNat where
  num : Nat
  denomExp : Nat
deriving Repr, DecidableEq

namespace DyadicNat

def ofNat (n : Nat) : DyadicNat := ⟨n, 0⟩

/-- Equality of nonnegative dyadic rationals via cross-multiplication:
`a.num / 2^a.denomExp = b.num / 2^b.denomExp`. -/
def Eq (a b : DyadicNat) : Prop :=
  a.num * 2 ^ b.denomExp = b.num * 2 ^ a.denomExp

/-- Scale a nonnegative dyadic rational by `2^e` for an arbitrary integer `e : Int`. -/
def scale (e : Int) (a : DyadicNat) : DyadicNat :=
  if 0 ≤ e then ⟨2 ^ e.toNat * a.num, a.denomExp⟩
  else ⟨a.num, a.denomExp + (-e).toNat⟩

/-- Add two nonnegative dyadic rationals (no subtraction). -/
def add (a b : DyadicNat) : DyadicNat :=
  ⟨a.num * 2 ^ b.denomExp + b.num * 2 ^ a.denomExp, a.denomExp + b.denomExp⟩

theorem Eq.refl (a : DyadicNat) : Eq a a := rfl

theorem Eq.symm {a b : DyadicNat} (h : Eq a b) : Eq b a := _root_.Eq.symm h

theorem Eq.trans {a b c : DyadicNat} (hab : Eq a b) (hbc : Eq b c) : Eq a c := by
  unfold Eq at hab hbc ⊢
  have h1 : a.num * 2 ^ c.denomExp * 2 ^ b.denomExp =
      c.num * 2 ^ a.denomExp * 2 ^ b.denomExp := by
    calc a.num * 2 ^ c.denomExp * 2 ^ b.denomExp
        = (a.num * 2 ^ b.denomExp) * 2 ^ c.denomExp := by ac_rfl
      _ = (b.num * 2 ^ a.denomExp) * 2 ^ c.denomExp := by rw [hab]
      _ = (b.num * 2 ^ c.denomExp) * 2 ^ a.denomExp := by ac_rfl
      _ = (c.num * 2 ^ b.denomExp) * 2 ^ a.denomExp := by rw [hbc]
      _ = c.num * 2 ^ a.denomExp * 2 ^ b.denomExp := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) h1

theorem scale_num (e : Int) (a : DyadicNat) :
    (scale e a).num = 2 ^ (if 0 ≤ e then e.toNat else 0) * a.num := by
  unfold scale
  split
  · rfl
  · simp

theorem eq_scale_pow {y x : DyadicNat} {e : Int} (h : Eq y (scale e x)) :
    ∃ a b : Nat, 2 ^ a * y.num = 2 ^ b * x.num := by
  unfold Eq at h
  refine ⟨(scale e x).denomExp, (if 0 ≤ e then e.toNat else 0) + y.denomExp, ?_⟩
  rw [scale_num e x] at h
  calc 2 ^ (scale e x).denomExp * y.num
      = y.num * 2 ^ (scale e x).denomExp := Nat.mul_comm _ _
    _ = 2 ^ (if 0 ≤ e then e.toNat else 0) * x.num * 2 ^ y.denomExp := h
    _ = 2 ^ ((if 0 ≤ e then e.toNat else 0) + y.denomExp) * x.num := by
        rw [Nat.pow_add]; ac_rfl

theorem eq_add_scale_pow {z x y : DyadicNat} {el er : Int}
    (h : Eq z (add (scale el x) (scale er y))) :
    ∃ A P Q : Nat, 2 ^ A * z.num = 2 ^ P * x.num + 2 ^ Q * y.num := by
  let sx := scale el x
  let sy := scale er y
  let pl := if 0 ≤ el then el.toNat else 0
  let pr := if 0 ≤ er then er.toNat else 0
  have hsx : sx.num = 2 ^ pl * x.num := scale_num el x
  have hsy : sy.num = 2 ^ pr * y.num := scale_num er y
  unfold Eq add at h
  dsimp only at h
  refine ⟨sx.denomExp + sy.denomExp, pl + sy.denomExp + z.denomExp,
    pr + sx.denomExp + z.denomExp, ?_⟩
  rw [hsx, hsy] at h
  have h1 : 2 ^ (sx.denomExp + sy.denomExp) * z.num =
      (2 ^ pl * x.num * 2 ^ sy.denomExp + 2 ^ pr * y.num * 2 ^ sx.denomExp) * 2 ^ z.denomExp := by
    rw [Nat.mul_comm]; exact h
  rw [h1, Nat.add_mul]
  congr 1
  · rw [Nat.pow_add, Nat.pow_add]; ac_rfl
  · rw [Nat.pow_add, Nat.pow_add]; ac_rfl

end DyadicNat

/-! ## 2. Unsigned dyadic-rational-shift circuits and explicit DAG syntax -/

/-- General unsigned (addition-only) dyadic-rational-shift depth predicate:
allows arbitrary exact nonnegative dyadic rational intermediate values,
independent integer exponents `el, er : Int` on left and right parents,
and free scaling by any integer exponent `e : Int` (including free output shifts). -/
inductive PosDyadicCircuit : Nat → DyadicNat → Prop where
  | unit (d : Nat) : PosDyadicCircuit d (DyadicNat.ofNat 1)
  | zero (d : Nat) : PosDyadicCircuit d (DyadicNat.ofNat 0)
  | shift {d : Nat} {x y : DyadicNat} (e : Int)
      (h : PosDyadicCircuit d x) (heq : DyadicNat.Eq y (DyadicNat.scale e x)) :
      PosDyadicCircuit d y
  | add {d : Nat} {x y z : DyadicNat} (el er : Int)
      (hl : PosDyadicCircuit d x) (hr : PosDyadicCircuit d y)
      (heq : DyadicNat.Eq z (DyadicNat.add (DyadicNat.scale el x) (DyadicNat.scale er y))) :
      PosDyadicCircuit (d + 1) z

theorem PosDyadicCircuit.succ {d : Nat} {q : DyadicNat} (c : PosDyadicCircuit d q) :
    PosDyadicCircuit (d + 1) q := by
  induction c with
  | unit => exact .unit _
  | zero => exact .zero _
  | shift e _ heq ih => exact .shift e ih heq
  | add el er _ _ heq ihl ihr => exact .add el er ihl ihr heq

theorem PosDyadicCircuit.weaken {d t : Nat} {q : DyadicNat} (c : PosDyadicCircuit d q)
    (h : d ≤ t) : PosDyadicCircuit t q := by
  induction h with
  | refl => exact c
  | step _ ih => exact ih.succ

/-- Explicit finite DAG gate for unsigned dyadic-shift circuits.
Wire indices: `0` = constant `0`, `1` = constant `1`, `k + 2` = gate `k`. -/
structure PosDyadicGate where
  leftIdx : Nat
  rightIdx : Nat
  leftShift : Int
  rightShift : Int
deriving Repr, DecidableEq

/-- Explicit unsigned dyadic-shift DAG with free final output shift `outShift : Int`. -/
structure PosDyadicDag where
  gates : List PosDyadicGate
  outIdx : Nat
  outShift : Int
deriving Repr, DecidableEq

def PosDyadicDag.Valid (dag : PosDyadicDag) : Prop :=
  (∀ (i : Nat) (g : PosDyadicGate), dag.gates[i]? = some g →
    g.leftIdx < i + 2 ∧ g.rightIdx < i + 2) ∧
  dag.outIdx < dag.gates.length + 2

def PosDyadicDag.evalWire (gates : List PosDyadicGate) : Nat → DyadicNat
  | 0 => DyadicNat.ofNat 0
  | 1 => DyadicNat.ofNat 1
  | k + 2 =>
    match gates[k]? with
    | none => DyadicNat.ofNat 0
    | some g =>
      if g.leftIdx < k + 2 ∧ g.rightIdx < k + 2 then
        DyadicNat.add
          (DyadicNat.scale g.leftShift (evalWire gates g.leftIdx))
          (DyadicNat.scale g.rightShift (evalWire gates g.rightIdx))
      else DyadicNat.ofNat 0
termination_by idx => idx

def PosDyadicDag.wireDepth (gates : List PosDyadicGate) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    match gates[k]? with
    | none => 0
    | some g =>
      if g.leftIdx < k + 2 ∧ g.rightIdx < k + 2 then
        max (wireDepth gates g.leftIdx) (wireDepth gates g.rightIdx) + 1
      else 0
termination_by idx => idx

def PosDyadicDag.eval (dag : PosDyadicDag) : DyadicNat :=
  DyadicNat.scale dag.outShift (PosDyadicDag.evalWire dag.gates dag.outIdx)

def PosDyadicDag.depth (dag : PosDyadicDag) : Nat :=
  PosDyadicDag.wireDepth dag.gates dag.outIdx

theorem PosDyadicDag.evalWire_circuit {gates : List PosDyadicGate}
    (hvalid : ∀ (i : Nat) (g : PosDyadicGate), gates[i]? = some g →
      g.leftIdx < i + 2 ∧ g.rightIdx < i + 2) (idx : Nat) :
    PosDyadicCircuit (PosDyadicDag.wireDepth gates idx) (PosDyadicDag.evalWire gates idx) := by
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    match idx with
    | 0 =>
      rw [PosDyadicDag.evalWire, PosDyadicDag.wireDepth]
      exact .zero 0
    | 1 =>
      rw [PosDyadicDag.evalWire, PosDyadicDag.wireDepth]
      exact .unit 0
    | k + 2 =>
      rw [PosDyadicDag.evalWire, PosDyadicDag.wireDepth]
      cases hget : gates[k]? with
      | none => exact .zero 0
      | some g =>
        have hlt := hvalid k g hget
        simp only [hlt, and_self, ite_true]
        have hl := (ih g.leftIdx hlt.1).weaken (Nat.le_max_left _ (wireDepth gates g.rightIdx))
        have hr := (ih g.rightIdx hlt.2).weaken (Nat.le_max_right (wireDepth gates g.leftIdx) _)
        exact .add g.leftShift g.rightShift hl hr (DyadicNat.Eq.refl _)

theorem PosDyadicDag.to_circuit {dag : PosDyadicDag} (h : dag.Valid) :
    PosDyadicCircuit dag.depth dag.eval :=
  PosDyadicCircuit.shift dag.outShift (evalWire_circuit h.1 dag.outIdx) (DyadicNat.Eq.refl _)

/-! ## 3. Physical unsigned circuit projection into `PosDyadicCircuit` -/

theorem Timed.to_posDyadic {cap : Nat} {a : Plan} (ok : Timed cap a) {u d : Nat}
    (r : Ready a u d) : PosDyadicCircuit d (DyadicNat.ofNat u) := by
  induction ok generalizing u d with
  | empty =>
    rcases r.2 with rfl | ⟨_, h, _⟩
    · exact .unit d
    · cases h
  | @step a g m _ lo hi _ _ ih =>
    rcases r.2 with rfl | ⟨row, mem, eq, le⟩
    · exact .unit d
    rcases List.mem_cons.mp mem with rfl | tail
    · have cl := ih lo
      have ch := ih hi
      have hgate : PosDyadicCircuit (m + 1) (DyadicNat.ofNat g.val) := by
        refine .add 0 (g.shift : Int) cl ch ?_
        have hnn : (0 : Int) ≤ (g.shift : Int) := Int.natCast_nonneg g.shift
        simp [DyadicNat.Eq, DyadicNat.add, DyadicNat.scale, DyadicNat.ofNat, hnn, Gate.val]
      exact (eq ▸ hgate).weaken le
    · exact ih ⟨r.1, Or.inr ⟨row, tail, eq, le⟩⟩

theorem UnsignedOutput.to_posDyadic {x D t : Nat} {a : Plan} (h : UnsignedOutput x D a t) :
    PosDyadicCircuit D (DyadicNat.ofNat x) := by
  obtain ⟨u, hx, hat⟩ := h
  have hu := Timed.to_posDyadic hat.1 hat.2.1
  refine .shift (t : Int) hu ?_
  have hnn : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
  simp [DyadicNat.Eq, DyadicNat.scale, DyadicNat.ofNat, hnn, hx]

theorem UnsignedAtMost.to_posDyadic {x D : Nat} {a : Plan} (h : UnsignedAtMost x D a) :
    PosDyadicCircuit D (DyadicNat.ofNat x) := by
  obtain ⟨_, ho⟩ := h
  exact ho.to_posDyadic

/-! ## 4. Clearing denominators and unsigned dyadic lower bound -/

/-- Clear all denominators along a `PosDyadicCircuit d q` witness without increasing
depth: produces an integer `PosCircuit d M` of the exact same depth `d` whose
value `M` equals `q.num` up to powers of two (`2^a * M = 2^b * q.num`). -/
theorem PosDyadicCircuit.clear_denom {d : Nat} {q : DyadicNat} (c : PosDyadicCircuit d q) :
    ∃ (M a b : Nat), PosCircuit d M ∧ 2 ^ a * M = 2 ^ b * q.num := by
  induction c with
  | unit d =>
    exact ⟨1, 0, 0, .unit d, rfl⟩
  | zero d =>
    exact ⟨0, 0, 0, .zero d, rfl⟩
  | @shift d x y e _ heq ih =>
    obtain ⟨M, a, b, cM, hM⟩ := ih
    obtain ⟨c1, c2, hsc⟩ := DyadicNat.eq_scale_pow heq
    refine ⟨M, a + c2, b + c1, cM, ?_⟩
    calc 2 ^ (a + c2) * M
        = 2 ^ c2 * (2 ^ a * M) := by rw [Nat.pow_add]; ac_rfl
      _ = 2 ^ c2 * (2 ^ b * x.num) := by rw [hM]
      _ = 2 ^ b * (2 ^ c2 * x.num) := by ac_rfl
      _ = 2 ^ b * (2 ^ c1 * y.num) := by rw [hsc]
      _ = 2 ^ (b + c1) * y.num := by rw [Nat.pow_add]; ac_rfl
  | @add d x y z el er _ _ heq ihl ihr =>
    obtain ⟨Mx, ax, bx, cx, hMx⟩ := ihl
    obtain ⟨My, ay, by_, cy, hMy⟩ := ihr
    obtain ⟨A, P, Q, hsum⟩ := DyadicNat.eq_add_scale_pow heq
    have hcomb : 2 ^ (A + bx + by_) * z.num =
        2 ^ (P + by_ + ax) * Mx + 2 ^ (Q + bx + ay) * My := by
      have h1 : 2 ^ (bx + by_) * (2 ^ A * z.num) =
          2 ^ (bx + by_) * (2 ^ P * x.num + 2 ^ Q * y.num) :=
        congrArg (2 ^ (bx + by_) * ·) hsum
      have hlhs : 2 ^ (bx + by_) * (2 ^ A * z.num) = 2 ^ (A + bx + by_) * z.num := by
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; ac_rfl
      have hr1 : 2 ^ (bx + by_) * (2 ^ P * x.num) = 2 ^ (P + by_ + ax) * Mx := by
        calc 2 ^ (bx + by_) * (2 ^ P * x.num)
            = 2 ^ (P + by_) * (2 ^ bx * x.num) := by rw [Nat.pow_add, Nat.pow_add]; ac_rfl
          _ = 2 ^ (P + by_) * (2 ^ ax * Mx) := by rw [← hMx]
          _ = 2 ^ (P + by_ + ax) * Mx := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; ac_rfl
      have hr2 : 2 ^ (bx + by_) * (2 ^ Q * y.num) = 2 ^ (Q + bx + ay) * My := by
        calc 2 ^ (bx + by_) * (2 ^ Q * y.num)
            = 2 ^ (Q + bx) * (2 ^ by_ * y.num) := by rw [Nat.pow_add, Nat.pow_add]; ac_rfl
          _ = 2 ^ (Q + bx) * (2 ^ ay * My) := by rw [← hMy]
          _ = 2 ^ (Q + bx + ay) * My := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; ac_rfl
      rw [Nat.mul_add, hr1, hr2, hlhs] at h1
      exact h1
    let Px := P + by_ + ax
    let Py := Q + bx + ay
    by_cases hle : Py ≤ Px
    · let Mz := 2 ^ (Px - Py) * Mx + My
      have cz : PosCircuit (d + 1) Mz :=
        PosCircuit.gate (p := Px - Py) (r := 0) cx cy (by simp [Mz])
      refine ⟨Mz, Py, A + bx + by_, cz, ?_⟩
      rw [hcomb]
      dsimp only [Mz]
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, show Py + (Px - Py) = Px by omega]
    · let Mz := 2 ^ (Py - Px) * My + Mx
      have cz : PosCircuit (d + 1) Mz :=
        PosCircuit.gate (p := Py - Px) (r := 0) cy cx (by simp [Mz])
      refine ⟨Mz, Px, A + bx + by_, cz, ?_⟩
      rw [hcomb]
      dsimp only [Mz]
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, show Px + (Py - Px) = Py by omega,
        Nat.add_comm]

/-- Direct positioned-sum decomposition from `PosDyadicCircuit d q`:
some power-of-two multiple `2^e * q.num` is a sum of at most `2^d` powers of two. -/
theorem PosDyadicCircuit.to_pos_terms {d : Nat} {q : DyadicNat} (c : PosDyadicCircuit d q) :
    ∃ (e : Nat) (ts : List Nat), ts.length ≤ 2 ^ d ∧ (ts.map (2 ^ ·)).sum = 2 ^ e * q.num := by
  have hpos_terms : ∀ {d' M : Nat}, PosCircuit d' M →
      ∃ (e : Nat) (ts : List Nat), ts.length ≤ 2 ^ d' ∧ (ts.map (2 ^ ·)).sum = 2 ^ e * M := by
    intro d' M cm
    induction cm with
    | unit d' =>
      refine ⟨0, [0], ?_, by simp⟩
      have hpos : 0 < 2 ^ d' := Nat.pow_pos (by decide)
      simp; omega
    | zero d' =>
      exact ⟨0, [], Nat.zero_le _, by simp⟩
    | @gate d' p r x y z _ _ eq ihl ihr =>
      obtain ⟨ex, tx, htx_len, htx_sum⟩ := ihl
      obtain ⟨ey, ty, hty_len, hty_sum⟩ := ihr
      let E := max ex ey
      let tx' := tx.map (· + (p + (E - ex)))
      let ty' := ty.map (· + (E - ey))
      have hshift_sum : ∀ (k : Nat) (l : List Nat),
          ((l.map (· + k)).map (2 ^ ·)).sum = 2 ^ k * (l.map (2 ^ ·)).sum := by
        intro k l
        induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
          congr 1
          rw [Nat.pow_add, Nat.mul_comm]
      refine ⟨E + r, tx' ++ ty', ?_, ?_⟩
      · rw [List.length_append, List.length_map, List.length_map, Nat.pow_succ]
        omega
      · rw [List.map_append, List.sum_append, hshift_sum, hshift_sum, htx_sum, hty_sum]
        calc 2 ^ (p + (E - ex)) * (2 ^ ex * x) + 2 ^ (E - ey) * (2 ^ ey * y)
            = 2 ^ (E + p) * x + 2 ^ E * y := by
              rw [← Nat.mul_assoc, ← Nat.pow_add, show p + (E - ex) + ex = E + p by omega,
                ← Nat.mul_assoc, ← Nat.pow_add, show E - ey + ey = E by omega]
          _ = 2 ^ E * (2 ^ p * x + y) := by rw [Nat.mul_add, Nat.pow_add, Nat.mul_assoc]
          _ = 2 ^ E * (2 ^ r * z) := by rw [← eq]
          _ = 2 ^ (E + r) * z := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  obtain ⟨M, a, b, cM, hM⟩ := c.clear_denom
  obtain ⟨e, ts, hlen, hsum⟩ := hpos_terms cM
  refine ⟨e + b, ts.map (· + a), by rwa [List.length_map], ?_⟩
  have hshift_sum : ∀ (k : Nat) (l : List Nat),
      ((l.map (· + k)).map (2 ^ ·)).sum = 2 ^ k * (l.map (2 ^ ·)).sum := by
    intro k l
    induction l with
    | nil => simp
    | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
      congr 1
      rw [Nat.pow_add, Nat.mul_comm]
  rw [hshift_sum, hsum]
  calc 2 ^ a * (2 ^ e * M)
      = 2 ^ e * (2 ^ a * M) := by ac_rfl
    _ = 2 ^ e * (2 ^ b * q.num) := by rw [hM]
    _ = 2 ^ (e + b) * q.num := by rw [Nat.pow_add]; ac_rfl

/-- General unsigned dyadic-rational-shift lower bound:
for ANY `PosDyadicCircuit d q`, `rank (wt q.num) ≤ d`. -/
theorem pos_dyadic_depth_lower {d : Nat} {q : DyadicNat} (c : PosDyadicCircuit d q) :
    rank (wt q.num) ≤ d := by
  obtain ⟨M, a, b, cM, hM⟩ := c.clear_denom
  have hlow := pos_circuit_depth_lower cM
  have hwt : wt M = wt q.num := by
    have h1 := congrArg wt hM
    rwa [wt_mul_pow2, wt_mul_pow2] at h1
  rwa [hwt] at hlow

/-- Unsigned dyadic-rational-shift lower bound for any natural number target `x`. -/
theorem pos_dyadic_nat_depth_lower {d x : Nat} (c : PosDyadicCircuit d (DyadicNat.ofNat x)) :
    rank (wt x) ≤ d :=
  pos_dyadic_depth_lower c

/-- Explicit DAG form of the unsigned dyadic-rational-shift lower bound. -/
theorem PosDyadicDag.depth_lower {dag : PosDyadicDag} {x : Nat}
    (hvalid : dag.Valid) (heval : DyadicNat.Eq dag.eval (DyadicNat.ofNat x)) :
    rank (wt x) ≤ dag.depth := by
  have hc : PosDyadicCircuit dag.depth (DyadicNat.ofNat x) :=
    PosDyadicCircuit.shift 0 (dag.to_circuit hvalid) (by
      have hsc : DyadicNat.scale 0 dag.eval = dag.eval := by
        simp [DyadicNat.scale]
      rw [hsc]
      exact heval.symm)
  exact pos_dyadic_nat_depth_lower hc

/-! ## 5. Signed dyadic rationals `DyadicInt` -/

/-- A signed dyadic rational representing `num / 2^denomExp`. -/
structure DyadicInt where
  num : Int
  denomExp : Nat
deriving Repr, DecidableEq

namespace DyadicInt

def ofInt (z : Int) : DyadicInt := ⟨z, 0⟩
def ofNat (n : Nat) : DyadicInt := ⟨(n : Int), 0⟩

/-- Equality of signed dyadic rationals via cross-multiplication:
`a.num / 2^a.denomExp = b.num / 2^b.denomExp`. -/
def Eq (a b : DyadicInt) : Prop :=
  a.num * (2 : Int) ^ b.denomExp = b.num * (2 : Int) ^ a.denomExp

/-- Scale a signed dyadic rational by `2^e` for an arbitrary integer `e : Int`. -/
def scale (e : Int) (a : DyadicInt) : DyadicInt :=
  if 0 ≤ e then ⟨(2 : Int) ^ e.toNat * a.num, a.denomExp⟩
  else ⟨a.num, a.denomExp + (-e).toNat⟩

/-- Negate if `neg = true`, preserve if `neg = false`. -/
def signed (neg : Bool) (a : DyadicInt) : DyadicInt :=
  ⟨Shift.Depth.signed neg a.num, a.denomExp⟩

/-- Add two signed dyadic rationals (supports negative values and exact zero cancellation). -/
def add (a b : DyadicInt) : DyadicInt :=
  ⟨a.num * (2 : Int) ^ b.denomExp + b.num * (2 : Int) ^ a.denomExp, a.denomExp + b.denomExp⟩

theorem Eq.refl (a : DyadicInt) : Eq a a := rfl

theorem Eq.symm {a b : DyadicInt} (h : Eq a b) : Eq b a := _root_.Eq.symm h

theorem Eq.trans {a b c : DyadicInt} (hab : Eq a b) (hbc : Eq b c) : Eq a c := by
  unfold Eq at hab hbc ⊢
  have hpos : (2 : Int) ^ b.denomExp ≠ 0 := by
    have : 0 < (2 : Int) ^ b.denomExp := by
      have : 0 < 2 ^ b.denomExp := Nat.pow_pos (by decide)
      exact_mod_cast this
    omega
  have h1 : a.num * (2 : Int) ^ c.denomExp * (2 : Int) ^ b.denomExp =
      c.num * (2 : Int) ^ a.denomExp * (2 : Int) ^ b.denomExp := by
    calc a.num * (2 : Int) ^ c.denomExp * (2 : Int) ^ b.denomExp
        = (a.num * (2 : Int) ^ b.denomExp) * (2 : Int) ^ c.denomExp := by ac_rfl
      _ = (b.num * (2 : Int) ^ a.denomExp) * (2 : Int) ^ c.denomExp := by rw [hab]
      _ = (b.num * (2 : Int) ^ c.denomExp) * (2 : Int) ^ a.denomExp := by ac_rfl
      _ = (c.num * (2 : Int) ^ b.denomExp) * (2 : Int) ^ a.denomExp := by rw [hbc]
      _ = c.num * (2 : Int) ^ a.denomExp * (2 : Int) ^ b.denomExp := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hpos h1

theorem scale_num (e : Int) (a : DyadicInt) :
    (scale e a).num = (2 : Int) ^ (if 0 ≤ e then e.toNat else 0) * a.num := by
  unfold scale
  split
  · rfl
  · simp

theorem eq_signed_scale_pow {y x : DyadicInt} {s : Bool} {e : Int}
    (h : Eq y (signed s (scale e x))) :
    ∃ a b : Nat, (2 : Int) ^ a * y.num = Shift.Depth.signed s ((2 : Int) ^ b * x.num) := by
  unfold Eq signed at h
  dsimp only at h
  let p := if 0 ≤ e then e.toNat else 0
  have hsc : (scale e x).num = (2 : Int) ^ p * x.num := scale_num e x
  refine ⟨(scale e x).denomExp, p + y.denomExp, ?_⟩
  rw [hsc] at h
  have h1 : (2 : Int) ^ (scale e x).denomExp * y.num =
      Shift.Depth.signed s ((2 : Int) ^ p * x.num) * (2 : Int) ^ y.denomExp := by
    rw [Int.mul_comm]; exact h
  rw [h1]
  cases s
  · simp only [Shift.Depth.signed, Bool.false_eq_true, ite_false, Int.pow_add]; ac_rfl
  · simp only [Shift.Depth.signed, ite_true, Int.neg_mul, Int.pow_add]; congr 1; ac_rfl

theorem eq_add_signed_scale_pow {z x y : DyadicInt} {sl sr : Bool} {el er : Int}
    (h : Eq z (add (signed sl (scale el x)) (signed sr (scale er y)))) :
    ∃ A P Q : Nat,
      (2 : Int) ^ A * z.num =
        Shift.Depth.signed sl ((2 : Int) ^ P * x.num) +
        Shift.Depth.signed sr ((2 : Int) ^ Q * y.num) := by
  let sx := scale el x
  let sy := scale er y
  let pl := if 0 ≤ el then el.toNat else 0
  let pr := if 0 ≤ er then er.toNat else 0
  have hsx : sx.num = (2 : Int) ^ pl * x.num := scale_num el x
  have hsy : sy.num = (2 : Int) ^ pr * y.num := scale_num er y
  unfold Eq add signed at h
  dsimp only at h
  refine ⟨sx.denomExp + sy.denomExp, pl + sy.denomExp + z.denomExp,
    pr + sx.denomExp + z.denomExp, ?_⟩
  rw [hsx, hsy] at h
  have h1 : (2 : Int) ^ (sx.denomExp + sy.denomExp) * z.num =
      (Shift.Depth.signed sl ((2 : Int) ^ pl * x.num) * (2 : Int) ^ sy.denomExp +
       Shift.Depth.signed sr ((2 : Int) ^ pr * y.num) * (2 : Int) ^ sx.denomExp) *
        (2 : Int) ^ z.denomExp := by
    rw [Int.mul_comm]; exact h
  rw [h1, Int.add_mul]
  congr 1
  · cases sl
    · simp only [Shift.Depth.signed, Bool.false_eq_true, ite_false, Int.pow_add]; ac_rfl
    · simp only [Shift.Depth.signed, ite_true, Int.neg_mul, Int.pow_add]; congr 1; ac_rfl
  · cases sr
    · simp only [Shift.Depth.signed, Bool.false_eq_true, ite_false, Int.pow_add]; ac_rfl
    · simp only [Shift.Depth.signed, ite_true, Int.neg_mul, Int.pow_add]; congr 1; ac_rfl

end DyadicInt

/-! ## 6. Signed dyadic-rational-shift circuits and explicit DAG syntax -/

/-- General signed dyadic-rational-shift depth predicate:
allows arbitrary exact signed dyadic rational intermediate values (including
negative values and exact zero cancellation), independent integer exponents
`el, er : Int` and signs `sl, sr : Bool` on left and right parents, and free
signed scaling by any integer exponent `e : Int` (including free output shifts). -/
inductive SignedDyadicCircuit : Nat → DyadicInt → Prop where
  | unit (d : Nat) : SignedDyadicCircuit d (DyadicInt.ofInt 1)
  | zero (d : Nat) : SignedDyadicCircuit d (DyadicInt.ofInt 0)
  | shift {d : Nat} {x y : DyadicInt} (s : Bool) (e : Int)
      (h : SignedDyadicCircuit d x)
      (heq : DyadicInt.Eq y (DyadicInt.signed s (DyadicInt.scale e x))) :
      SignedDyadicCircuit d y
  | gate {d : Nat} {x y z : DyadicInt} (sl sr : Bool) (el er : Int)
      (hl : SignedDyadicCircuit d x) (hr : SignedDyadicCircuit d y)
      (heq : DyadicInt.Eq z
        (DyadicInt.add (DyadicInt.signed sl (DyadicInt.scale el x))
          (DyadicInt.signed sr (DyadicInt.scale er y)))) :
      SignedDyadicCircuit (d + 1) z

theorem SignedDyadicCircuit.succ {d : Nat} {q : DyadicInt} (c : SignedDyadicCircuit d q) :
    SignedDyadicCircuit (d + 1) q := by
  induction c with
  | unit => exact .unit _
  | zero => exact .zero _
  | shift s e _ heq ih => exact .shift s e ih heq
  | gate sl sr el er _ _ heq ihl ihr => exact .gate sl sr el er ihl ihr heq

theorem SignedDyadicCircuit.weaken {d t : Nat} {q : DyadicInt} (c : SignedDyadicCircuit d q)
    (h : d ≤ t) : SignedDyadicCircuit t q := by
  induction h with
  | refl => exact c
  | step _ ih => exact ih.succ

/-- Explicit finite DAG gate for signed dyadic-shift circuits. -/
structure SignedDyadicGate where
  leftIdx : Nat
  rightIdx : Nat
  leftNeg : Bool
  rightNeg : Bool
  leftShift : Int
  rightShift : Int
deriving Repr, DecidableEq

/-- Explicit signed dyadic-shift DAG with free signed output shift. -/
structure SignedDyadicDag where
  gates : List SignedDyadicGate
  outIdx : Nat
  outNeg : Bool
  outShift : Int
deriving Repr, DecidableEq

def SignedDyadicDag.Valid (dag : SignedDyadicDag) : Prop :=
  (∀ (i : Nat) (g : SignedDyadicGate), dag.gates[i]? = some g →
    g.leftIdx < i + 2 ∧ g.rightIdx < i + 2) ∧
  dag.outIdx < dag.gates.length + 2

def SignedDyadicDag.evalWire (gates : List SignedDyadicGate) : Nat → DyadicInt
  | 0 => DyadicInt.ofInt 0
  | 1 => DyadicInt.ofInt 1
  | k + 2 =>
    match gates[k]? with
    | none => DyadicInt.ofInt 0
    | some g =>
      if g.leftIdx < k + 2 ∧ g.rightIdx < k + 2 then
        DyadicInt.add
          (DyadicInt.signed g.leftNeg (DyadicInt.scale g.leftShift (evalWire gates g.leftIdx)))
          (DyadicInt.signed g.rightNeg (DyadicInt.scale g.rightShift (evalWire gates g.rightIdx)))
      else DyadicInt.ofInt 0
termination_by idx => idx

def SignedDyadicDag.wireDepth (gates : List SignedDyadicGate) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    match gates[k]? with
    | none => 0
    | some g =>
      if g.leftIdx < k + 2 ∧ g.rightIdx < k + 2 then
        max (wireDepth gates g.leftIdx) (wireDepth gates g.rightIdx) + 1
      else 0
termination_by idx => idx

def SignedDyadicDag.eval (dag : SignedDyadicDag) : DyadicInt :=
  DyadicInt.signed dag.outNeg (DyadicInt.scale dag.outShift
    (SignedDyadicDag.evalWire dag.gates dag.outIdx))

def SignedDyadicDag.depth (dag : SignedDyadicDag) : Nat :=
  SignedDyadicDag.wireDepth dag.gates dag.outIdx

theorem SignedDyadicDag.evalWire_circuit {gates : List SignedDyadicGate}
    (hvalid : ∀ (i : Nat) (g : SignedDyadicGate), gates[i]? = some g →
      g.leftIdx < i + 2 ∧ g.rightIdx < i + 2) (idx : Nat) :
    SignedDyadicCircuit (SignedDyadicDag.wireDepth gates idx)
      (SignedDyadicDag.evalWire gates idx) := by
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    match idx with
    | 0 =>
      rw [SignedDyadicDag.evalWire, SignedDyadicDag.wireDepth]
      exact .zero 0
    | 1 =>
      rw [SignedDyadicDag.evalWire, SignedDyadicDag.wireDepth]
      exact .unit 0
    | k + 2 =>
      rw [SignedDyadicDag.evalWire, SignedDyadicDag.wireDepth]
      cases hget : gates[k]? with
      | none => exact .zero 0
      | some g =>
        have hlt := hvalid k g hget
        simp only [hlt, and_self, ite_true]
        have hl := (ih g.leftIdx hlt.1).weaken (Nat.le_max_left _ (wireDepth gates g.rightIdx))
        have hr := (ih g.rightIdx hlt.2).weaken (Nat.le_max_right (wireDepth gates g.leftIdx) _)
        exact .gate g.leftNeg g.rightNeg g.leftShift g.rightShift hl hr (DyadicInt.Eq.refl _)

theorem SignedDyadicDag.to_circuit {dag : SignedDyadicDag} (h : dag.Valid) :
    SignedDyadicCircuit dag.depth dag.eval :=
  SignedDyadicCircuit.shift dag.outNeg dag.outShift
    (evalWire_circuit h.1 dag.outIdx) (DyadicInt.Eq.refl _)

/-! ## 7. Physical signed circuit & positive dyadic projections into `SignedDyadicCircuit` -/

theorem PosDyadicCircuit.to_signedDyadic {d : Nat} {q : DyadicNat}
    (c : PosDyadicCircuit d q) : SignedDyadicCircuit d ⟨(q.num : Int), q.denomExp⟩ := by
  induction c with
  | unit d => exact .unit d
  | zero d => exact .zero d
  | @shift d x y e _ heq ih =>
    refine .shift false e ih ?_
    unfold DyadicNat.Eq at heq
    unfold DyadicInt.Eq DyadicInt.signed DyadicInt.scale
    unfold DyadicNat.scale at heq
    split at heq <;> rename_i hle
    · simp only [hle, ite_true, Shift.Depth.signed, Bool.false_eq_true, ite_false]
      exact_mod_cast heq
    · simp only [hle, ite_false, Shift.Depth.signed, Bool.false_eq_true]
      exact_mod_cast heq
  | @add d x y z el er _ _ heq ihl ihr =>
    refine .gate false false el er ihl ihr ?_
    unfold DyadicNat.Eq DyadicNat.add DyadicNat.scale at heq
    unfold DyadicInt.Eq DyadicInt.add DyadicInt.signed DyadicInt.scale
    split at heq <;> rename_i hl <;> split at heq <;> rename_i hr <;>
      simp only [hl, hr, ite_true, ite_false, Shift.Depth.signed, Bool.false_eq_true]
    · exact_mod_cast heq
    · exact_mod_cast heq
    · exact_mod_cast heq
    · exact_mod_cast heq

theorem SignedTimed.to_signedDyadic {cap : Nat} {a : SignedPlan} (ok : SignedTimed cap a)
    {u d : Nat} (r : SignedReady a u d) : SignedDyadicCircuit d (DyadicInt.ofNat u) := by
  induction ok generalizing u d with
  | empty =>
    rcases r.2 with rfl | ⟨_, h, _⟩
    · exact .unit d
    · cases h
  | @step a g m _ lo hi _ _ _ _ ih =>
    rcases r.2 with rfl | ⟨row, mem, eq, le⟩
    · exact .unit d
    rcases List.mem_cons.mp mem with rfl | tail
    · have cl := ih lo
      have ch := ih hi
      have hnn : (0 : Int) ≤ (g.shift : Int) := Int.natCast_nonneg g.shift
      have hgate : SignedDyadicCircuit (m + 1) (DyadicInt.ofNat g.val) := by
        cases hsub : g.sub
        · refine .gate false false 0 (g.shift : Int) cl ch ?_
          simp only [DyadicInt.Eq, DyadicInt.add, DyadicInt.signed, DyadicInt.scale,
            DyadicInt.ofNat, hnn, ite_true, Int.pow_zero, Int.mul_one,
            Shift.Depth.signed, Int.toNat_natCast]
          unfold SignedGate.val
          rw [hsub]
          simp only [Bool.false_eq_true, ite_false]
          push_cast; omega
        · by_cases hle : 2 ^ g.shift * g.high ≤ g.low
          · refine .gate false true 0 (g.shift : Int) cl ch ?_
            simp only [DyadicInt.Eq, DyadicInt.add, DyadicInt.signed, DyadicInt.scale,
              DyadicInt.ofNat, hnn, ite_true, Int.pow_zero, Int.mul_one,
              Shift.Depth.signed, Int.toNat_natCast]
            unfold SignedGate.val
            rw [hsub]
            simp only [ite_true, hle]
            rw [Int.ofNat_sub hle]
            push_cast; omega
          · refine .gate true false 0 (g.shift : Int) cl ch ?_
            simp only [DyadicInt.Eq, DyadicInt.add, DyadicInt.signed, DyadicInt.scale,
              DyadicInt.ofNat, hnn, ite_true, Int.pow_zero, Int.mul_one,
              Shift.Depth.signed, Int.toNat_natCast]
            unfold SignedGate.val
            rw [hsub]
            simp only [ite_true, hle, ite_false]
            rw [Int.ofNat_sub (Nat.le_of_not_le hle)]
            push_cast; omega
      exact (eq ▸ hgate).weaken le
    · exact ih ⟨r.1, Or.inr ⟨row, tail, eq, le⟩⟩

theorem SignedOutput.to_signedDyadic {cap D x t : Nat} {a : SignedPlan}
    (h : SignedOutput cap D x a t) : SignedDyadicCircuit D (DyadicInt.ofNat x) := by
  obtain ⟨u, hx, hat⟩ := h
  have hu := hat.1.to_signedDyadic hat.2.1
  refine .shift false (t : Int) hu ?_
  have hnn : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
  simp only [DyadicInt.Eq, DyadicInt.signed, DyadicInt.scale, DyadicInt.ofNat,
    hnn, ite_true, Int.pow_zero, Int.mul_one, Shift.Depth.signed, Bool.false_eq_true,
    ite_false, Int.toNat_natCast]
  exact_mod_cast hx

theorem SignedAtMostOut.to_signedDyadic {cap D x : Nat} {a : SignedPlan}
    (h : SignedAtMostOut cap D x a) : SignedDyadicCircuit D (DyadicInt.ofNat x) := by
  obtain ⟨_, ho⟩ := h
  exact ho.to_signedDyadic

/-! ## 8. Clearing denominators and signed dyadic lower bound -/

private theorem circuit_weaken_cap {S S' d : Nat} {x : Int} (h : S ≤ S')
    (c : Shift.Depth.Circuit S d x) : Shift.Depth.Circuit S' d x := by
  induction c with
  | unit d => exact .unit d
  | zero d => exact .zero d
  | gate sx sy _ _ cap eq ihl ihr =>
    exact .gate sx sy ihl ihr (Nat.le_trans cap h) eq

private theorem signed_mul_comm_sign (s : Bool) (c x : Int) :
    c * Shift.Depth.signed s x = Shift.Depth.signed s (c * x) := by
  cases s <;> simp [Shift.Depth.signed, Int.mul_neg]

private theorem signed_compose (s1 s2 : Bool) (x : Int) :
    Shift.Depth.signed s1 (Shift.Depth.signed s2 x) = Shift.Depth.signed (xor s1 s2) x := by
  cases s1 <;> cases s2 <;> simp [Shift.Depth.signed]

private theorem signed_abs_eq (s : Bool) (x : Int) :
    (Shift.Depth.signed s x).natAbs = x.natAbs := by
  cases s <;> simp [Shift.Depth.signed]

/-- Clear all denominators along a `SignedDyadicCircuit d q` witness without
increasing depth: produces an integer `Shift.Depth.Circuit S d M` of the exact
same depth `d` with `(2:Int)^a * M = signed s ((2:Int)^b * q.num)`. -/
theorem SignedDyadicCircuit.clear_denom {d : Nat} {q : DyadicInt}
    (c : SignedDyadicCircuit d q) :
    ∃ (S : Nat) (M : Int) (s : Bool) (a b : Nat),
      Shift.Depth.Circuit S d M ∧
      (2 : Int) ^ a * M = Shift.Depth.signed s ((2 : Int) ^ b * q.num) := by
  induction c with
  | unit d =>
    exact ⟨0, 1, false, 0, 0, .unit d, by simp [Shift.Depth.signed, DyadicInt.ofInt]⟩
  | zero d =>
    exact ⟨0, 0, false, 0, 0, .zero d, by simp [Shift.Depth.signed, DyadicInt.ofInt]⟩
  | @shift d x y sc e _ heq ih =>
    obtain ⟨S, M, sM, a, b, cM, hM⟩ := ih
    obtain ⟨c1, c2, hsc⟩ := DyadicInt.eq_signed_scale_pow heq
    refine ⟨S, M, xor sM sc, a + c2, b + c1, cM, ?_⟩
    have hinv : Shift.Depth.signed sc ((2 : Int) ^ c1 * y.num) = (2 : Int) ^ c2 * x.num := by
      rw [hsc, signed_compose]
      cases sc <;> simp [Shift.Depth.signed]
    calc (2 : Int) ^ (a + c2) * M
        = (2 : Int) ^ c2 * ((2 : Int) ^ a * M) := by rw [Int.pow_add]; ac_rfl
      _ = (2 : Int) ^ c2 * Shift.Depth.signed sM ((2 : Int) ^ b * x.num) := by rw [hM]
      _ = Shift.Depth.signed sM ((2 : Int) ^ b * ((2 : Int) ^ c2 * x.num)) := by
            rw [signed_mul_comm_sign]; congr 1; ac_rfl
      _ = Shift.Depth.signed sM ((2 : Int) ^ b * Shift.Depth.signed sc ((2 : Int) ^ c1 * y.num)) := by
            rw [hinv]
      _ = Shift.Depth.signed sM (Shift.Depth.signed sc ((2 : Int) ^ (b + c1) * y.num)) := by
            rw [signed_mul_comm_sign]; congr 2; rw [Int.pow_add]; ac_rfl
      _ = Shift.Depth.signed (xor sM sc) ((2 : Int) ^ (b + c1) * y.num) := signed_compose _ _ _
  | @gate d x y z sl sr el er _ _ heq ihl ihr =>
    obtain ⟨Sx, Mx, sx, ax, bx, cx, hMx⟩ := ihl
    obtain ⟨Sy, My, sy, ay, by_, cy, hMy⟩ := ihr
    obtain ⟨A, P, Q, hsum⟩ := DyadicInt.eq_add_signed_scale_pow heq
    have hinv_x : (2 : Int) ^ bx * x.num = Shift.Depth.signed sx ((2 : Int) ^ ax * Mx) := by
      rw [hMx, signed_compose]
      cases sx <;> simp [Shift.Depth.signed]
    have hinv_y : (2 : Int) ^ by_ * y.num = Shift.Depth.signed sy ((2 : Int) ^ ay * My) := by
      rw [hMy, signed_compose]
      cases sy <;> simp [Shift.Depth.signed]
    have hcomb : (2 : Int) ^ (A + bx + by_) * z.num =
        Shift.Depth.signed (xor sl sx) ((2 : Int) ^ (P + by_ + ax) * Mx) +
        Shift.Depth.signed (xor sr sy) ((2 : Int) ^ (Q + bx + ay) * My) := by
      have h1 : (2 : Int) ^ (bx + by_) * ((2 : Int) ^ A * z.num) =
          (2 : Int) ^ (bx + by_) *
            (Shift.Depth.signed sl ((2 : Int) ^ P * x.num) +
             Shift.Depth.signed sr ((2 : Int) ^ Q * y.num)) :=
        congrArg ((2 : Int) ^ (bx + by_) * ·) hsum
      have hlhs : (2 : Int) ^ (bx + by_) * ((2 : Int) ^ A * z.num) =
          (2 : Int) ^ (A + bx + by_) * z.num := by
        rw [Int.pow_add, Int.pow_add, Int.pow_add]; ac_rfl
      have hr1 : (2 : Int) ^ (bx + by_) * Shift.Depth.signed sl ((2 : Int) ^ P * x.num) =
          Shift.Depth.signed (xor sl sx) ((2 : Int) ^ (P + by_ + ax) * Mx) := by
        calc (2 : Int) ^ (bx + by_) * Shift.Depth.signed sl ((2 : Int) ^ P * x.num)
            = Shift.Depth.signed sl ((2 : Int) ^ (P + by_) * ((2 : Int) ^ bx * x.num)) := by
                rw [signed_mul_comm_sign]; congr 1; rw [Int.pow_add, Int.pow_add]; ac_rfl
          _ = Shift.Depth.signed sl ((2 : Int) ^ (P + by_) *
                Shift.Depth.signed sx ((2 : Int) ^ ax * Mx)) := by rw [hinv_x]
          _ = Shift.Depth.signed sl (Shift.Depth.signed sx ((2 : Int) ^ (P + by_ + ax) * Mx)) := by
                rw [signed_mul_comm_sign]; congr 2; rw [Int.pow_add, Int.pow_add, Int.pow_add]; ac_rfl
          _ = Shift.Depth.signed (xor sl sx) ((2 : Int) ^ (P + by_ + ax) * Mx) :=
                signed_compose _ _ _
      have hr2 : (2 : Int) ^ (bx + by_) * Shift.Depth.signed sr ((2 : Int) ^ Q * y.num) =
          Shift.Depth.signed (xor sr sy) ((2 : Int) ^ (Q + bx + ay) * My) := by
        calc (2 : Int) ^ (bx + by_) * Shift.Depth.signed sr ((2 : Int) ^ Q * y.num)
            = Shift.Depth.signed sr ((2 : Int) ^ (Q + bx) * ((2 : Int) ^ by_ * y.num)) := by
                rw [signed_mul_comm_sign]; congr 1; rw [Int.pow_add, Int.pow_add]; ac_rfl
          _ = Shift.Depth.signed sr ((2 : Int) ^ (Q + bx) *
                Shift.Depth.signed sy ((2 : Int) ^ ay * My)) := by rw [hinv_y]
          _ = Shift.Depth.signed sr (Shift.Depth.signed sy ((2 : Int) ^ (Q + bx + ay) * My)) := by
                rw [signed_mul_comm_sign]; congr 2; rw [Int.pow_add, Int.pow_add, Int.pow_add]; ac_rfl
          _ = Shift.Depth.signed (xor sr sy) ((2 : Int) ^ (Q + bx + ay) * My) :=
                signed_compose _ _ _
      rw [Int.mul_add, hr1, hr2, hlhs] at h1
      exact h1
    let Px := P + by_ + ax
    let Py := Q + bx + ay
    let sl' := xor sl sx
    let sr' := xor sr sy
    by_cases hle : Py ≤ Px
    · let S := max (max Sx Sy) (Px - Py)
      let Mz : Int := Shift.Depth.signed sl' ((2 : Int) ^ (Px - Py) * Mx) +
        Shift.Depth.signed sr' My
      have cz : Shift.Depth.Circuit S (d + 1) Mz :=
        Shift.Depth.Circuit.gate (p := Px - Py) (r := 0) sl' sr'
          (circuit_weaken_cap (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) cx)
          (circuit_weaken_cap (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) cy)
          (Nat.le_max_right _ _) (by simp [Mz])
      refine ⟨S, Mz, false, Py, A + bx + by_, cz, ?_⟩
      simp only [Shift.Depth.signed, Bool.false_eq_true, ite_false]
      rw [hcomb]
      dsimp only [Mz]
      rw [Int.mul_add, signed_mul_comm_sign, signed_mul_comm_sign, ← Int.mul_assoc,
        ← Int.pow_add, show Py + (Px - Py) = Px by omega]
    · let S := max (max Sx Sy) (Py - Px)
      let Mz : Int := Shift.Depth.signed sr' ((2 : Int) ^ (Py - Px) * My) +
        Shift.Depth.signed sl' Mx
      have cz : Shift.Depth.Circuit S (d + 1) Mz :=
        Shift.Depth.Circuit.gate (p := Py - Px) (r := 0) sr' sl'
          (circuit_weaken_cap (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) cy)
          (circuit_weaken_cap (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) cx)
          (Nat.le_max_right _ _) (by simp [Mz])
      refine ⟨S, Mz, false, Px, A + bx + by_, cz, ?_⟩
      simp only [Shift.Depth.signed, Bool.false_eq_true, ite_false]
      rw [hcomb]
      dsimp only [Mz]
      rw [Int.mul_add, signed_mul_comm_sign, signed_mul_comm_sign, ← Int.mul_assoc,
        ← Int.pow_add, show Px + (Py - Px) = Py by omega, Int.add_comm]

/-- Direct signed-weight decomposition from `SignedDyadicCircuit d q`:
some power-of-two multiple `(2:Int)^e * q.num` is a signed sum of at most `2^d` powers of two. -/
theorem SignedDyadicCircuit.to_signed_weight {d : Nat} {q : DyadicInt}
    (c : SignedDyadicCircuit d q) :
    ∃ e : Nat, Shift.Depth.Weight (2 ^ d) ((2 : Int) ^ e * q.num) := by
  have hwt_neg : ∀ {n : Nat} {x : Int}, Shift.Depth.Weight n x → Shift.Depth.Weight n (-x) := by
    intro n x w
    induction w with
    | zero n => simpa using Shift.Depth.Weight.zero n
    | @add m y s p _ ih =>
      have e : -(y + Shift.Depth.signed s (2 ^ p)) = -y + Shift.Depth.signed (!s) (2 ^ p) := by
        cases s <;> simp [Shift.Depth.signed] <;> omega
      rw [e]; exact .add (!s) p ih
  have hwt_signed : ∀ (s : Bool) {n : Nat} {x : Int},
      Shift.Depth.Weight n x → Shift.Depth.Weight n (Shift.Depth.signed s x) := by
    intro s n x w
    cases s
    · simpa [Shift.Depth.signed] using w
    · simpa [Shift.Depth.signed] using hwt_neg w
  have hwt_scale : ∀ (k : Nat) {n : Nat} {x : Int},
      Shift.Depth.Weight n x → Shift.Depth.Weight n ((2 : Int) ^ k * x) := by
    intro k n x w
    induction w with
    | zero n => simpa using Shift.Depth.Weight.zero n
    | @add m y s p _ ih =>
      have e : (2 : Int) ^ k * (y + Shift.Depth.signed s (2 ^ p)) =
          (2 : Int) ^ k * y + Shift.Depth.signed s ((2 : Int) ^ (k + p)) := by
        rw [Int.mul_add, Int.pow_add]
        cases s <;> simp [Shift.Depth.signed, Int.mul_neg]
      rw [e]; exact .add s (k + p) ih
  obtain ⟨S, M, s, a, b, cM, hM⟩ := c.clear_denom
  obtain ⟨e, wM⟩ := circuit_weight cM
  refine ⟨e + b, ?_⟩
  have hscaled : Shift.Depth.Weight (2 ^ d) ((2 : Int) ^ a * ((2 : Int) ^ e * M)) :=
    hwt_scale a wM
  have heq : Shift.Depth.signed s ((2 : Int) ^ a * ((2 : Int) ^ e * M)) =
      (2 : Int) ^ (e + b) * q.num := by
    have h1 : (2 : Int) ^ a * ((2 : Int) ^ e * M) =
        Shift.Depth.signed s ((2 : Int) ^ (e + b) * q.num) := by
      calc (2 : Int) ^ a * ((2 : Int) ^ e * M)
          = (2 : Int) ^ e * ((2 : Int) ^ a * M) := by ac_rfl
        _ = (2 : Int) ^ e * Shift.Depth.signed s ((2 : Int) ^ b * q.num) := by rw [hM]
        _ = Shift.Depth.signed s ((2 : Int) ^ (e + b) * q.num) := by
              rw [signed_mul_comm_sign]; congr 1; rw [Int.pow_add]; ac_rfl
    rw [h1, signed_compose]
    cases s <;> simp [Shift.Depth.signed]
  rw [← heq]
  exact hwt_signed s hscaled

/-- General signed dyadic-rational-shift lower bound:
for ANY `SignedDyadicCircuit d q` (allowing arbitrary signed dyadic intermediates,
negative values, zero cancellation, independent integer shifts, and free output shift),
`rank (nafWt q.num.natAbs) ≤ d`. -/
theorem signed_dyadic_depth_lower {d : Nat} {q : DyadicInt} (c : SignedDyadicCircuit d q) :
    rank (nafWt q.num.natAbs) ≤ d := by
  obtain ⟨S, M, s, a, b, cM, hM⟩ := c.clear_denom
  have hlow := signed_circuit_depth_lower cM
  have habs := congrArg Int.natAbs hM
  rw [signed_abs_eq, Int.natAbs_mul, Int.natAbs_mul] at habs
  have hpow_abs : ∀ k : Nat, ((2 : Int) ^ k).natAbs = 2 ^ k := fun k => by simp
  rw [hpow_abs, hpow_abs] at habs
  have hnaf : nafWt M.natAbs = nafWt q.num.natAbs := by
    have h1 := congrArg nafWt habs
    rwa [nafWt_mul_pow2, nafWt_mul_pow2] at h1
  rwa [hnaf] at hlow

/-- Signed dyadic-rational-shift lower bound for any integer target `z : Int`. -/
theorem signed_dyadic_int_depth_lower {d : Nat} {z : Int}
    (c : SignedDyadicCircuit d (DyadicInt.ofInt z)) :
    rank (nafWt z.natAbs) ≤ d :=
  signed_dyadic_depth_lower c

/-- Signed dyadic-rational-shift lower bound for any natural number target `x : Nat`. -/
theorem signed_dyadic_nat_depth_lower {d x : Nat}
    (c : SignedDyadicCircuit d (DyadicInt.ofNat x)) :
    rank (nafWt x) ≤ d := by
  simpa [DyadicInt.ofNat] using signed_dyadic_depth_lower c

/-- Explicit DAG form of the signed dyadic-rational-shift lower bound. -/
theorem SignedDyadicDag.depth_lower {dag : SignedDyadicDag} {z : Int}
    (hvalid : dag.Valid) (heval : DyadicInt.Eq dag.eval (DyadicInt.ofInt z)) :
    rank (nafWt z.natAbs) ≤ dag.depth := by
  have hc : SignedDyadicCircuit dag.depth (DyadicInt.ofInt z) :=
    SignedDyadicCircuit.shift false 0 (dag.to_circuit hvalid) (by
      have hsc : DyadicInt.signed false (DyadicInt.scale 0 dag.eval) = dag.eval := by
        simp [DyadicInt.signed, DyadicInt.scale, Shift.Depth.signed]
      rw [hsc]
      exact heval.symm)
  exact signed_dyadic_int_depth_lower hc

/-! ## 9. Separation, negative intermediates, and zero cancellation examples -/

/-- Positive-only dyadic circuits cannot use subtraction to shorten depth:
`x = 7` has `wt 7 = 3` (`rank 3 = 2`), so no `PosDyadicCircuit` achieves depth 1,
whereas `SignedDyadicCircuit` achieves depth 1 via `8 - 1 = 7` (`nafWt 7 = 2`). -/
theorem example_seven_no_subtraction_shortcut :
    ¬ PosDyadicCircuit 1 (DyadicNat.ofNat 7) ∧
    SignedDyadicCircuit 1 (DyadicInt.ofNat 7) := by
  constructor
  · intro hc
    have hlow := pos_dyadic_nat_depth_lower hc
    have hwt7 : wt 7 = 3 := by rw [wt_step 7, wt_step 3, wt_step 1, wt_zero]
    rw [hwt7] at hlow
    have : rank 3 = 2 := by decide
    omega
  · refine SignedDyadicCircuit.gate false true 3 0 (.unit 0) (.unit 0) ?_
    rfl

/-- Signed dyadic circuits genuinely handle negative dyadic rationals (`-3/4`)
and exact zero cancellation (`1/2 - 1/2 = 0`), while still obeying `rank (nafWt _) ≤ d`. -/
theorem example_signed_negative_and_zero_cancel :
    SignedDyadicCircuit 1 ⟨-3, 2⟩ ∧
    SignedDyadicCircuit 1 (DyadicInt.ofInt 0) ∧
    SignedDyadicCircuit 2 (DyadicInt.ofInt 1) := by
  have hneg : SignedDyadicCircuit 1 ⟨-3, 2⟩ := by
    refine SignedDyadicCircuit.gate true false 0 (-2) (.unit 0) (.unit 0) ?_
    rfl
  have hcancel : SignedDyadicCircuit 1 (DyadicInt.ofInt 0) := by
    refine SignedDyadicCircuit.gate false true (-1) (-1) (.unit 0) (.unit 0) ?_
    rfl
  have hrecover : SignedDyadicCircuit 2 (DyadicInt.ofInt 1) := by
    -- `(-3/4) + (7/4) = 1`, where `7/4 = 2^1 - 2^(-2)` at depth 1
    have h74 : SignedDyadicCircuit 1 ⟨7, 2⟩ := by
      refine SignedDyadicCircuit.gate false true 1 (-2) (.unit 0) (.unit 0) ?_
      rfl
    refine SignedDyadicCircuit.gate false false 0 0 hneg h74 ?_
    rfl
  exact ⟨hneg, hcancel, hrecover⟩

#print axioms PosDyadicDag.to_circuit
#print axioms PosDyadicDag.depth_lower
#print axioms UnsignedOutput.to_posDyadic
#print axioms PosDyadicCircuit.clear_denom
#print axioms PosDyadicCircuit.to_pos_terms
#print axioms pos_dyadic_depth_lower
#print axioms pos_dyadic_nat_depth_lower
#print axioms SignedDyadicDag.to_circuit
#print axioms SignedDyadicDag.depth_lower
#print axioms PosDyadicCircuit.to_signedDyadic
#print axioms SignedOutput.to_signedDyadic
#print axioms SignedDyadicCircuit.clear_denom
#print axioms SignedDyadicCircuit.to_signed_weight
#print axioms signed_dyadic_depth_lower
#print axioms signed_dyadic_int_depth_lower
#print axioms signed_dyadic_nat_depth_lower
#print axioms example_seven_no_subtraction_shortcut
#print axioms example_signed_negative_and_zero_cancel

end Shift.Exact
