import AgExactDyadic

/-!
# A01 Per-Gate Disjoint Aligned Supports (`AgExactSupport`)

This module constructs refined physical plans for BOTH the unsigned
(addition-only) and signed (NAF, addition/subtraction) `exact-transpose`
constructions in which EVERY gate carries an explicit positioned support
witness and proves that the two aligned input supports at every gate are
pairwise disjoint, while the SAME plan simultaneously achieves:
- exact target value `x = 2^t * u` for every `0 < x < 2^w` (via free output shift `2^t`),
- exact minimum depth `rank (wt x)` or `rank (nafWt x)` (zero `+1` slack),
- the exact finite gate-count inequalities (for arbitrary `b, D > 0`) and
  explicit asymptotic-threshold bounds (`256 ≤ L`),
- exact semantic preservation upon forgetting the support annotations
  (`forgetUnsignedSupp`, `forgetSignedSupp`), preserving gate count, depth,
  and all physical wire constraints.

Sharing (fanout) is unrestricted: a wire computed once with normalized odd
support `S` (`0 ∈ S`) may be reused by arbitrarily many downstream gates; the
invariant guarantees that at every gate combining `low` and `2^shift * high`,
the two aligned supports `S_lo` and `shift(S_hi)` share no exponent position.
For signed plans, each wire stores a positive odd magnitude `u < 2^(w+1)` with
a signed positioned support evaluating to `+u`; a gate's orientation signs
(`orientLo`, `orientHi`) flip the two operand supports according to `g.sub`
and the magnitude comparison so the output support evaluates to `+g.val` with
no overlapping exponents and with exponent `0` preserved.

No `Mathlib` import is used. Everything runs on Lean 4.36.0 `Std` only.
-/
namespace Shift.Exact

open Shift.Positive

/-! ## 0. Small local helpers -/

private theorem perm_sum_nat {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

private theorem perm_sum_int_s {l r : List Int} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

private theorem perm_flatMap_s {α β : Type} (f : α → List β) {l r : List α} (p : l.Perm r) :
    (l.flatMap f).Perm (r.flatMap f) := by
  induction p with
  | nil => exact .refl _
  | cons a _ ih => exact ih.append_left (f a)
  | swap a b rest =>
    simp only [List.flatMap_cons]
    have h1 : (f b ++ (f a ++ rest.flatMap f)).Perm ((f b ++ f a) ++ rest.flatMap f) := by
      simp only [List.append_assoc]; exact .refl _
    have h2 : (f a ++ (f b ++ rest.flatMap f)).Perm ((f a ++ f b) ++ rest.flatMap f) := by
      simp only [List.append_assoc]; exact .refl _
    exact h1.trans ((List.perm_append_comm.append_right _).trans h2.symm)
  | trans _ _ i j => exact i.trans j

private theorem flatMap_assoc_s {α β γ : Type} (xs : List α) (f : α → List β) (g : β → List γ) :
    (xs.flatMap f).flatMap g = xs.flatMap (fun a => (f a).flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

private theorem log2_le_s {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases hm : m = 0
  · subst hm; simp
  have hn : n ≠ 0 := by omega
  exact (Nat.le_log2 hn).mpr (Nat.le_trans (Nat.log2_self_le hm) h)

private theorem nodup_map_inj_s {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)) hnd.2⟩
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    have := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) heq
    exact hnd.1 (this ▸ hy)

private theorem mul_add_div_s {b x u : Nat} (hb : 0 < b) (hu : u < b) :
    (b * x + u) / b = x := by
  rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hu, Nat.add_zero]

private def dedupS {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let ys := dedupS xs
    if x ∈ ys then ys else x :: ys

private theorem dedupS_spec {α : Type} [DecidableEq α] (xs : List α) :
    (dedupS xs).Nodup ∧ ∀ x, x ∈ dedupS xs ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨by simp [dedupS], by simp [dedupS]⟩
  | cons x xs ih =>
    dsimp only [dedupS]
    by_cases hm : x ∈ dedupS xs
    · simp only [hm, ite_true]
      refine ⟨ih.1, fun y => ?_⟩
      rw [ih.2]
      constructor
      · exact List.mem_cons_of_mem _
      · intro h
        rcases List.mem_cons.mp h with rfl | hy
        · exact (ih.2 y).mp hm
        · exact hy
    · simp only [hm, ite_false]
      refine ⟨List.nodup_cons.mpr ⟨hm, ih.1⟩, fun y => ?_⟩
      simp only [List.mem_cons, ih.2]

private theorem dist_list_le_s {D : Nat} {ds : List Nat}
    (hnd : ds.Nodup) (hb : ∀ d ∈ ds, 0 < d ∧ d < D) :
    ds.length ≤ D - 1 := by
  have hsub : ds ⊆ (List.range (D - 1)).map (· + 1) := by
    intro d hd
    have h := hb d hd
    apply List.mem_map.mpr
    exact ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
  have := hnd.length_le_of_subset hsub
  simpa using this

private theorem unsigned_colors_le_s {b : Nat} (l : List Nat)
    (hnd : l.Nodup) (hb : ∀ c ∈ l, 0 < c ∧ c < 2 ^ b) :
    l.length ≤ 2 ^ b - 1 := by
  have hsub : l ⊆ (List.range (2 ^ b - 1)).map (· + 1) := by
    intro c hc
    have h := hb c hc
    apply List.mem_map.mpr
    exact ⟨c - 1, List.mem_range.mpr (by omega), by omega⟩
  have := hnd.length_le_of_subset hsub
  simpa using this

/-! ## 1. Unsigned positioned supports and refined disjoint-support plan -/

/-- Value of a list of binary exponent positions. -/
def evalBits (s : List Nat) : Nat := (s.map (2 ^ ·)).sum

/-- Shift every exponent position in `s` upward by `k`. -/
def shiftBits (k : Nat) (s : List Nat) : List Nat := s.map (· + k)

@[simp] theorem evalBits_nil : evalBits [] = 0 := rfl
@[simp] theorem evalBits_cons (e : Nat) (s : List Nat) :
    evalBits (e :: s) = 2 ^ e + evalBits s := by simp [evalBits]
@[simp] theorem evalBits_append (s t : List Nat) :
    evalBits (s ++ t) = evalBits s + evalBits t := by simp [evalBits]

theorem evalBits_shift (k : Nat) (s : List Nat) :
    evalBits (shiftBits k s) = 2 ^ k * evalBits s := by
  induction s with
  | nil => simp [shiftBits]
  | cons e rest ih =>
    simp only [shiftBits, List.map_cons, evalBits_cons, Nat.mul_add]
    change 2 ^ (e + k) + evalBits (shiftBits k rest) = 2 ^ k * 2 ^ e + 2 ^ k * evalBits rest
    rw [ih]
    congr 1
    rw [Nat.pow_add, Nat.mul_comm]

theorem shiftBits_zero (s : List Nat) : shiftBits 0 s = s := by
  induction s with
  | nil => rfl
  | cons e rest ih =>
    simp only [shiftBits, List.map_cons, Nat.add_zero]
    exact congrArg _ ih

theorem shiftBits_append (k : Nat) (s t : List Nat) :
    shiftBits k (s ++ t) = shiftBits k s ++ shiftBits k t := by
  simp [shiftBits]

theorem shiftBits_shiftBits (k m : Nat) (s : List Nat) :
    shiftBits k (shiftBits m s) = shiftBits (m + k) s := by
  induction s with
  | nil => rfl
  | cons e rest ih =>
    simp only [shiftBits, List.map_cons]
    change (e + m + k) :: shiftBits k (shiftBits m rest) = (e + (m + k)) :: shiftBits (m + k) rest
    rw [ih, Nat.add_assoc]

theorem shiftBits_nodup (k : Nat) {s : List Nat} (h : s.Nodup) : (shiftBits k s).Nodup :=
  nodup_map_inj_s (fun _ _ _ _ heq => by omega) h

/-- A timed unsigned gate annotated with its wire's positioned support. -/
structure UnsignedSuppRow where
  gate : Gate
  depth : Nat
  supp : List Nat
deriving Repr, DecidableEq

abbrev UnsignedSuppPlan := List UnsignedSuppRow

/-- Forget support annotations, recovering the exact `Shift.Positive.Plan`. -/
def forgetUnsignedSupp (a : UnsignedSuppPlan) : Plan :=
  a.map (fun r => (r.gate, r.depth))

@[simp] theorem forgetUnsignedSupp_length (a : UnsignedSuppPlan) :
    (forgetUnsignedSupp a).length = a.length := by
  simp [forgetUnsignedSupp]

def UnsignedSuppReady (a : UnsignedSuppPlan) (u d : Nat) (supp : List Nat) : Prop :=
  u % 2 = 1 ∧ ((u = 1 ∧ supp = [0]) ∨
    ∃ row ∈ a, row.gate.val = u ∧ row.depth ≤ d ∧ row.supp = supp)

/-- Inductive validity of an unsigned support-annotated plan: at every gate,
the low operand's support and the shifted high operand's support are explicitly
pairwise disjoint, and the gate output's support is their disjoint union. -/
inductive UnsignedSuppTimed (cap : Nat) : UnsignedSuppPlan → Prop where
  | empty : UnsignedSuppTimed cap []
  | step {a : UnsignedSuppPlan} {g : Gate} {d : Nat} {suppLo suppHi : List Nat}
      (h : UnsignedSuppTimed cap a)
      (lo : UnsignedSuppReady a g.low d suppLo)
      (hi : UnsignedSuppReady a g.high d suppHi)
      (pos : 0 < g.shift)
      (bound : g.val ≤ cap)
      (disjoint : ∀ e ∈ suppLo, e ∉ shiftBits g.shift suppHi) :
      UnsignedSuppTimed cap (⟨g, d + 1, suppLo ++ shiftBits g.shift suppHi⟩ :: a)

theorem UnsignedSuppReady.unit (a : UnsignedSuppPlan) (d : Nat) :
    UnsignedSuppReady a 1 d [0] := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem UnsignedSuppReady.mono {a c : UnsignedSuppPlan} {u d : Nat} {supp : List Nat}
    (h : UnsignedSuppReady a u d supp) (sub : a ⊆ c) : UnsignedSuppReady c u d supp := by
  rcases h with ⟨odd, h1 | ⟨r, hr, ev, le, hs⟩⟩
  · exact ⟨odd, Or.inl h1⟩
  · exact ⟨odd, Or.inr ⟨r, sub hr, ev, le, hs⟩⟩

theorem UnsignedSuppReady.later {a : UnsignedSuppPlan} {u d e : Nat} {supp : List Nat}
    (h : UnsignedSuppReady a u d supp) (de : d ≤ e) : UnsignedSuppReady a u e supp := by
  rcases h with ⟨odd, h1 | ⟨r, hr, ev, le, hs⟩⟩
  · exact ⟨odd, Or.inl h1⟩
  · exact ⟨odd, Or.inr ⟨r, hr, ev, Nat.le_trans le de, hs⟩⟩

theorem UnsignedSuppReady.head {a : UnsignedSuppPlan} {g : Gate} {d : Nat} {supp : List Nat}
    (ho : g.val % 2 = 1) : UnsignedSuppReady (⟨g, d, supp⟩ :: a) g.val d supp :=
  ⟨ho, Or.inr ⟨⟨g, d, supp⟩, List.mem_cons_self .., rfl, Nat.le_refl _, rfl⟩⟩

theorem UnsignedSuppReady.forget {a : UnsignedSuppPlan} {u d : Nat} {supp : List Nat}
    (h : UnsignedSuppReady a u d supp) : Ready (forgetUnsignedSupp a) u d := by
  rcases h with ⟨odd, ⟨rfl, _⟩ | ⟨r, hr, ev, le, _⟩⟩
  · exact ⟨odd, Or.inl rfl⟩
  · exact ⟨odd, Or.inr ⟨(r.gate, r.depth), List.mem_map_of_mem hr, ev, le⟩⟩

theorem UnsignedSuppTimed.forget {cap : Nat} {a : UnsignedSuppPlan}
    (h : UnsignedSuppTimed cap a) : Timed cap (forgetUnsignedSupp a) := by
  induction h with
  | empty => exact .empty
  | step _ lo hi pos bd _ ih => exact .step ih lo.forget hi.forget pos bd

/-- Soundness of support annotations: every ready wire's support is `Nodup`,
contains exponent `0`, and evaluates to the wire's exact odd value. -/
theorem UnsignedSuppTimed.sound {cap : Nat} {a : UnsignedSuppPlan}
    (ok : UnsignedSuppTimed cap a) {u d : Nat} {supp : List Nat}
    (r : UnsignedSuppReady a u d supp) :
    supp.Nodup ∧ 0 ∈ supp ∧ evalBits supp = u := by
  induction ok generalizing u d supp with
  | empty =>
    rcases r.2 with ⟨rfl, rfl⟩ | ⟨_, h, _⟩
    · exact ⟨by simp, by simp, by simp⟩
    · cases h
  | @step a g m suppLo suppHi _ lo hi pos _ dis ih =>
    rcases r.2 with ⟨rfl, rfl⟩ | ⟨row, mem, ev, le, hs⟩
    · exact ⟨by simp, by simp, by simp⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · have ⟨ndLo, zLo, evLo⟩ := ih lo
      have ⟨ndHi, _, evHi⟩ := ih hi
      subst hs
      refine ⟨?_, List.mem_append_left _ zLo, ?_⟩
      · rw [List.nodup_append]
        exact ⟨ndLo, shiftBits_nodup g.shift ndHi, fun x hx y hy heq => dis x hx (heq ▸ hy)⟩
      · rw [evalBits_append, evalBits_shift, evLo, evHi, ← ev]; rfl
    · exact ih ⟨r.1, Or.inr ⟨row, tail, ev, le, hs⟩⟩

/-- Explicit per-gate disjoint aligned support readout for every gate in the plan. -/
theorem UnsignedSuppTimed.all_gates_disjoint {cap : Nat} {a : UnsignedSuppPlan}
    (ok : UnsignedSuppTimed cap a) :
    ∀ row ∈ a, ∃ suppLo suppHi : List Nat,
      suppLo.Nodup ∧ suppHi.Nodup ∧
      evalBits suppLo = row.gate.low ∧
      evalBits suppHi = row.gate.high ∧
      (∀ e ∈ suppLo, e ∉ shiftBits row.gate.shift suppHi) ∧
      row.supp = suppLo ++ shiftBits row.gate.shift suppHi := by
  induction ok with
  | empty => simp
  | @step a g m suppLo suppHi okPrev lo hi _ _ dis ih =>
    intro row hrow
    rcases List.mem_cons.mp hrow with rfl | tail
    · have ⟨ndLo, _, evLo⟩ := okPrev.sound lo
      have ⟨ndHi, _, evHi⟩ := okPrev.sound hi
      exact ⟨suppLo, suppHi, ndLo, ndHi, evLo, evHi, dis, rfl⟩
    · exact ih row tail

def unsignedSuppClip (d : Nat) (a : UnsignedSuppPlan) : UnsignedSuppPlan :=
  a.filter (fun r => decide (r.depth ≤ d))

theorem forgetUnsignedSupp_clip (d : Nat) (a : UnsignedSuppPlan) :
    forgetUnsignedSupp (unsignedSuppClip d a) = clip d (forgetUnsignedSupp a) := by
  induction a with
  | nil => rfl
  | cons r rest ih =>
    simp only [forgetUnsignedSupp, unsignedSuppClip, clip, List.filter_cons, List.map_cons]
    by_cases h : r.depth ≤ d
    · simp only [h, decide_true]
      exact congrArg _ ih
    · simp only [h, decide_false]
      exact ih

theorem UnsignedSuppReady.clip {a : UnsignedSuppPlan} {u d t : Nat} {supp : List Nat}
    (h : UnsignedSuppReady a u d supp) (ht : d ≤ t) :
    UnsignedSuppReady (unsignedSuppClip t a) u d supp := by
  rcases h with ⟨odd, h1 | ⟨r, hr, ev, le, hs⟩⟩
  · exact ⟨odd, Or.inl h1⟩
  · exact ⟨odd, Or.inr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true (Nat.le_trans le ht)⟩,
      ev, le, hs⟩⟩

theorem UnsignedSuppTimed.clip {cap : Nat} {a : UnsignedSuppPlan}
    (ok : UnsignedSuppTimed cap a) (t : Nat) :
    UnsignedSuppTimed cap (unsignedSuppClip t a) := by
  induction ok with
  | empty => exact .empty
  | @step a g d suppLo suppHi _ lo hi pos bd dis ih =>
    by_cases ht : d + 1 ≤ t
    · have dt : d ≤ t := by omega
      simpa [unsignedSuppClip, ht] using
        UnsignedSuppTimed.step ih (lo.clip dt) (hi.clip dt) pos bd dis
    · simpa [unsignedSuppClip, ht] using ih

/-- Odd target physical witness with per-gate disjoint aligned supports. -/
def UnsignedSuppAtMost (x D : Nat) (a : UnsignedSuppPlan) (supp : List Nat) : Prop :=
  UnsignedSuppTimed x a ∧ UnsignedSuppReady a x D supp ∧ ∀ row ∈ a, row.depth ≤ D

theorem UnsignedSuppAtMost.forget {x D : Nat} {a : UnsignedSuppPlan} {supp : List Nat}
    (h : UnsignedSuppAtMost x D a supp) : AtMost x D (forgetUnsignedSupp a) :=
  ⟨h.1.forget, h.2.1.forget, fun r hr => by
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    exact h.2.2 row hrow⟩

theorem unsignedSuppTrim {x d : Nat} {a : UnsignedSuppPlan} {supp : List Nat}
    (ok : UnsignedSuppTimed x a) (h : UnsignedSuppReady a x d supp) :
    UnsignedSuppAtMost x d (unsignedSuppClip d a) supp ∧
      (unsignedSuppClip d a).length ≤ a.length :=
  ⟨⟨ok.clip d, h.clip (Nat.le_refl d), fun _ hr =>
      of_decide_eq_true (List.mem_filter.mp hr).2⟩,
    List.length_filter_le _ _⟩

/-- Arbitrary positive target `x = 2^t * u` with free final output shift `2^t`,
exact output support `supp = shiftBits t suppOdd`, and per-gate disjoint aligned supports. -/
def UnsignedSuppOutput (x D : Nat) (a : UnsignedSuppPlan) (t : Nat) (supp : List Nat) : Prop :=
  ∃ (u : Nat) (suppOdd : List Nat),
    x = 2 ^ t * u ∧ supp = shiftBits t suppOdd ∧ UnsignedSuppAtMost u D a suppOdd

theorem UnsignedSuppOutput.forget {x D t : Nat} {a : UnsignedSuppPlan} {supp : List Nat}
    (h : UnsignedSuppOutput x D a t supp) :
    UnsignedOutput x D (forgetUnsignedSupp a) t := by
  obtain ⟨u, _, hx, _, hat⟩ := h
  exact ⟨u, hx, hat.forget⟩

theorem UnsignedSuppOutput.eval {x D t : Nat} {a : UnsignedSuppPlan} {supp : List Nat}
    (h : UnsignedSuppOutput x D a t supp) :
    supp.Nodup ∧ evalBits supp = x := by
  obtain ⟨u, suppOdd, hx, rfl, hat⟩ := h
  have ⟨nd, _, ev⟩ := hat.1.sound hat.2.1
  exact ⟨shiftBits_nodup t nd, by rw [evalBits_shift, ev, ← hx]⟩

theorem UnsignedSuppOutput.to_posDyadic {x D t : Nat} {a : UnsignedSuppPlan} {supp : List Nat}
    (h : UnsignedSuppOutput x D a t supp) :
    PosDyadicCircuit D (DyadicNat.ofNat x) :=
  h.forget.to_posDyadic

/-! ## 2. Unsigned support-tracking combine, distance table, group wires, and transpose -/

private theorem combine_supp {cap p q u v d : Nat} {x y : Nat}
    {a : UnsignedSuppPlan} {suppU suppV : List Nat}
    (ok : UnsignedSuppTimed cap a)
    (hu : UnsignedSuppReady a u d suppU) (hv : UnsignedSuppReady a v d suppV)
    (ex : x = 2 ^ p * u) (ey : y = 2 ^ q * v) (ne : p ≠ q) (lim : x + y ≤ cap)
    (hdis : ∀ e ∈ shiftBits p suppU, e ∉ shiftBits q suppV) :
    ∃ (g : Gate) (suppOut : List Nat),
      UnsignedSuppTimed cap (⟨g, d + 1, suppOut⟩ :: a) ∧
      UnsignedSuppReady (⟨g, d + 1, suppOut⟩ :: a) g.val (d + 1) suppOut ∧
      x + y = 2 ^ min p q * g.val ∧
      shiftBits (min p q) suppOut = shiftBits p suppU ++ shiftBits q suppV ∨
      (∃ (g' : Gate) (suppOut' : List Nat),
        UnsignedSuppTimed cap (⟨g', d + 1, suppOut'⟩ :: a) ∧
        UnsignedSuppReady (⟨g', d + 1, suppOut'⟩ :: a) g'.val (d + 1) suppOut' ∧
        x + y = 2 ^ min p q * g'.val ∧
        shiftBits (min p q) suppOut' = shiftBits q suppV ++ shiftBits p suppU) := by
  have hput : ∀ {p1 p2 u1 u2 z1 z2 : Nat} {s1 s2 : List Nat},
      UnsignedSuppReady a u1 d s1 → UnsignedSuppReady a u2 d s2 →
      z1 = 2 ^ p1 * u1 → z2 = 2 ^ p2 * u2 → p1 < p2 → z1 + z2 ≤ cap →
      (∀ e ∈ shiftBits p1 s1, e ∉ shiftBits p2 s2) →
      ∃ (g : Gate) (suppOut : List Nat),
        UnsignedSuppTimed cap (⟨g, d + 1, suppOut⟩ :: a) ∧
        UnsignedSuppReady (⟨g, d + 1, suppOut⟩ :: a) g.val (d + 1) suppOut ∧
        z1 + z2 = 2 ^ p1 * g.val ∧
        shiftBits p1 suppOut = shiftBits p1 s1 ++ shiftBits p2 s2 := by
    intro p1 p2 u1 u2 z1 z2 s1 s2 h1 h2 ez1 ez2 hlt hlim hdis12
    let g : Gate := ⟨u1, u2, p2 - p1⟩
    have hpos : 0 < g.shift := Nat.sub_pos_of_lt hlt
    have hval : z1 + z2 = 2 ^ p1 * g.val := by
      rw [ez1, ez2, Gate.val, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add,
        Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    have hbd : g.val ≤ cap := by
      have h1le : g.val ≤ 2 ^ p1 * g.val := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      omega
    have hdis_g : ∀ e ∈ s1, e ∉ shiftBits g.shift s2 := by
      intro e he hm
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
      have h1m : e + p1 ∈ shiftBits p1 s1 := List.mem_map_of_mem he
      have h2m : e + p1 ∈ shiftBits p2 s2 := by
        apply List.mem_map.mpr
        refine ⟨e', he', ?_⟩
        dsimp only [g] at heq
        omega
      exact hdis12 _ h1m h2m
    have hok' := UnsignedSuppTimed.step ok h1 h2 hpos hbd hdis_g
    have hsh : shiftBits p1 (s1 ++ shiftBits g.shift s2) = shiftBits p1 s1 ++ shiftBits p2 s2 := by
      rw [shiftBits_append, shiftBits_shiftBits]
      congr 2
      dsimp only [g]; omega
    exact ⟨g, s1 ++ shiftBits g.shift s2, hok',
      UnsignedSuppReady.head (odd_join _ _ _ h1.1 hpos), hval, hsh⟩
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · rw [Nat.min_eq_left (Nat.le_of_lt h)]
    obtain ⟨g, sO, hok, hr, heq, hsh⟩ := hput hu hv ex ey h lim hdis
    exact ⟨g, sO, Or.inl ⟨hok, hr, heq, hsh⟩⟩
  · rw [Nat.min_eq_right (Nat.le_of_lt h)]
    have hdis' : ∀ e ∈ shiftBits q suppV, e ∉ shiftBits p suppU := fun e h1 h2 => hdis e h2 h1
    obtain ⟨g, sO, hok, hr, heq, hsh⟩ := hput hv hu ey ex h (by omega) hdis'
    exact ⟨g, sO, Or.inr ⟨g, sO, hok, hr, by omega, hsh⟩⟩

/-- Support-carrying unsigned bit packet for the final dyadic merge. -/
structure SuppBitPacket where
  bit : Nat
  raw : Nat
  level : Nat
  supp : List Nat
deriving Repr, DecidableEq

def SuppBitPacket.room (p : SuppBitPacket) : Nat := 2 ^ p.level
def sbitCashU (f : SuppBitPacket → Nat) (l : List SuppBitPacket) : Nat := (l.map f).sum

@[simp] theorem sbitCashU_nil (f : SuppBitPacket → Nat) : sbitCashU f [] = 0 := rfl
@[simp] theorem sbitCashU_cons (f : SuppBitPacket → Nat) (p : SuppBitPacket)
    (l : List SuppBitPacket) : sbitCashU f (p :: l) = f p + sbitCashU f l := by simp [sbitCashU]
@[simp] theorem sbitCashU_append (f : SuppBitPacket → Nat) (l r : List SuppBitPacket) :
    sbitCashU f (l ++ r) = sbitCashU f l + sbitCashU f r := by simp [sbitCashU]

theorem sbitCashU_perm {l r : List SuppBitPacket} (f : SuppBitPacket → Nat) (p : l.Perm r) :
    sbitCashU f l = sbitCashU f r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sbitCashU_cons, ih]
  | swap _ _ _ => simp only [sbitCashU_cons]; omega
  | trans _ _ i j => exact i.trans j

def SuppBitServes (a : UnsignedSuppPlan) (p : SuppBitPacket) : Prop :=
  ∃ (u : Nat) (wireSupp : List Nat),
    UnsignedSuppReady a u p.level wireSupp ∧
    p.raw = 2 ^ p.bit * u ∧
    p.supp = shiftBits p.bit wireSupp

theorem SuppBitServes.mono {a c : UnsignedSuppPlan} {p : SuppBitPacket}
    (h : SuppBitServes a p) (sub : a ⊆ c) : SuppBitServes c p := by
  obtain ⟨u, ws, hr, eq, hs⟩ := h
  exact ⟨u, ws, hr.mono sub, eq, hs⟩

def SuppBitBin (a : UnsignedSuppPlan) (l : List SuppBitPacket) : Prop :=
  ∀ p ∈ l, SuppBitServes a p

theorem SuppBitBin.mono {a c : UnsignedSuppPlan} {l : List SuppBitPacket}
    (h : SuppBitBin a l) (sub : a ⊆ c) : SuppBitBin c l :=
  fun p hp => (h p hp).mono sub

private theorem join_supp_bit_packets {cap : Nat} {a : UnsignedSuppPlan}
    {p q : SuppBitPacket}
    (ok : UnsignedSuppTimed cap a) (hp : SuppBitServes a p) (hq : SuppBitServes a q)
    (ne : p.bit ≠ q.bit) (lim : p.raw + q.raw ≤ cap)
    (hdis : ∀ e ∈ p.supp, e ∉ q.supp) :
    ∃ (z : SuppBitPacket) (row : UnsignedSuppRow),
      UnsignedSuppTimed cap (row :: a) ∧ SuppBitServes (row :: a) z ∧
      z.raw = p.raw + q.raw ∧ z.level = max p.level q.level + 1 ∧
      z.supp.Perm (p.supp ++ q.supp) ∧ (z.bit = p.bit ∨ z.bit = q.bit) := by
  obtain ⟨u, wsU, hu, eu, hsu⟩ := hp
  obtain ⟨v, wsV, hv, ev, hsv⟩ := hq
  let d := max p.level q.level
  have hdis' : ∀ e ∈ shiftBits p.bit wsU, e ∉ shiftBits q.bit wsV := by
    rw [← hsu, ← hsv]; exact hdis
  obtain ⟨g, sO, hres⟩ := combine_supp (d := d) ok
    (hu.later (Nat.le_max_left _ _)) (hv.later (Nat.le_max_right _ _)) eu ev ne lim hdis'
  have hbit_or : min p.bit q.bit = p.bit ∨ min p.bit q.bit = q.bit := by
    by_cases hlt : p.bit ≤ q.bit
    · exact Or.inl (Nat.min_eq_left hlt)
    · exact Or.inr (Nat.min_eq_right (by omega))
  rcases hres with ⟨hok, hr, heq, hsh⟩ | ⟨g', sO', hok, hr, heq, hsh⟩
  · refine ⟨⟨min p.bit q.bit, p.raw + q.raw, d + 1, p.supp ++ q.supp⟩, ⟨g, d + 1, sO⟩,
      hok, ⟨g.val, sO, hr, heq, by rw [hsh, hsu, hsv]⟩, rfl, rfl, .refl _, hbit_or⟩
  · refine ⟨⟨min p.bit q.bit, p.raw + q.raw, d + 1, q.supp ++ p.supp⟩, ⟨g', d + 1, sO'⟩,
      hok, ⟨g'.val, sO', hr, heq, by rw [hsh, hsu, hsv]⟩, rfl, rfl,
      List.perm_append_comm, hbit_or⟩

private theorem least_sbitU {l : List SuppBitPacket} (ne : l ≠ []) :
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

private theorem divides_sbitU {n : Nat} {l : List SuppBitPacket}
    (le : ∀ p ∈ l, n ≤ p.level) : 2 ^ n ∣ sbitCashU SuppBitPacket.room l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [sbitCashU_cons]
    exact Nat.dvd_add (Nat.pow_dvd_pow _ (le p (List.mem_cons_self ..)))
      (ih (fun q hq => le _ (List.mem_cons_of_mem _ hq)))

private theorem budget_step_sbitU {d : Nat} {p q z : SuppBitPacket} {r : List SuppBitPacket}
    (h : sbitCashU SuppBitPacket.room (p :: q :: r) ≤ 2 ^ d)
    (min1 : p.level ≤ q.level) (min2 : ∀ x ∈ r, q.level ≤ x.level)
    (eq : z.level = max p.level q.level + 1) :
    sbitCashU SuppBitPacket.room (z :: r) ≤ 2 ^ d := by
  have pos : 0 < 2 ^ p.level := Nat.pow_pos (by decide)
  simp only [sbitCashU_cons, SuppBitPacket.room] at h ⊢
  rw [eq, Nat.max_eq_right min1, Nat.pow_succ]
  have le : q.level ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  obtain ⟨m, hm⟩ := divides_sbitU min2
  obtain ⟨n, hn⟩ := Nat.pow_dvd_pow 2 le
  have less : m + 1 < n := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ q.level)
    rw [Nat.mul_succ]; omega
  have enough := Nat.mul_le_mul_left (2 ^ q.level) (show m + 2 ≤ n by omega)
  rw [Nat.mul_add] at enough
  omega

private theorem finish_supp_bits_aux {d cap : Nat} {a : UnsignedSuppPlan}
    {l : List SuppBitPacket} (fuel : Nat) (hf : l.length ≤ fuel)
    (ok : UnsignedSuppTimed cap a) (all : SuppBitBin a l)
    (dist : (l.map SuppBitPacket.bit).Nodup)
    (hsupp_nd : (l.flatMap SuppBitPacket.supp).Nodup)
    (lim : sbitCashU SuppBitPacket.raw l ≤ cap)
    (odd : sbitCashU SuppBitPacket.raw l % 2 = 1)
    (budget : sbitCashU SuppBitPacket.room l ≤ 2 ^ d) :
    ∃ (c : UnsignedSuppPlan) (suppOut : List Nat),
      UnsignedSuppTimed cap c ∧
      UnsignedSuppReady c (sbitCashU SuppBitPacket.raw l) d suppOut ∧
      suppOut.Perm (l.flatMap SuppBitPacket.supp) ∧
      c.length + 1 ≤ a.length + l.length := by
  induction fuel generalizing a l with
  | zero =>
    have : l = [] := by simpa using hf
    simp [this] at odd
  | succ n ih =>
    have neu : l ≠ [] := by intro h; simp [h] at odd
    obtain ⟨p, s, perm, min1⟩ := least_sbitU neu
    by_cases last : s = []
    · subst s
      have av := all p (perm.mem_iff.mpr (List.mem_cons_self ..))
      have value : sbitCashU SuppBitPacket.raw l = p.raw := by
        rw [sbitCashU_perm _ perm]; simp
      rw [value] at odd ⊢
      have room : sbitCashU SuppBitPacket.room l = 2 ^ p.level := by
        rw [sbitCashU_perm _ perm]; simp [SuppBitPacket.room]
      rw [room] at budget
      obtain ⟨u, ws, hr, peq, hsu⟩ := av
      have hbit0 : p.bit = 0 := odd_shift_zero odd peq
      rw [hbit0, Nat.pow_zero, Nat.one_mul] at peq
      rw [hbit0, shiftBits_zero] at hsu
      have hperm_s : ws.Perm (l.flatMap SuppBitPacket.supp) := by
        rw [← hsu]
        have hp := perm_flatMap_s SuppBitPacket.supp perm.symm
        simpa using hp
      have count := perm.length_eq
      exact ⟨a, ws, ok,
        (peq ▸ hr).later ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp budget),
        hperm_s, by rw [count]; simp⟩
    obtain ⟨q, r, rest, min2⟩ := least_sbitU last
    have pair := perm.trans (rest.cons p)
    have pq := min1 q (rest.mem_iff.mpr (List.mem_cons_self ..))
    have nd := (pair.map SuppBitPacket.bit).nodup dist
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd
    have vals := sbitCashU_perm SuppBitPacket.raw pair
    simp only [sbitCashU_cons] at vals
    have first := all p (pair.mem_iff.mpr (List.mem_cons_self ..))
    have second := all q (pair.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hperm_flat : ((p.supp ++ q.supp) ++ r.flatMap SuppBitPacket.supp).Perm
        (l.flatMap SuppBitPacket.supp) := by
      have hp := perm_flatMap_s SuppBitPacket.supp pair.symm
      simpa only [List.flatMap_cons, List.append_assoc] using hp
    have hnd_all := hperm_flat.symm.nodup hsupp_nd
    rw [List.nodup_append, List.nodup_append] at hnd_all
    have hdis_pq : ∀ e ∈ p.supp, e ∉ q.supp := fun e h1 h2 => hnd_all.1.2.2 e h1 e h2 rfl
    obtain ⟨z, row, h, bz, val, lev, zperm, pos⟩ :=
      join_supp_bit_packets ok first second nd.1.1 (by omega) hdis_pq
    have bin : SuppBitBin (row :: a) (z :: r) := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hr
      · exact bz
      · exact (all _ (pair.mem_iff.mpr (by simp [hr]))).mono (fun _ hu => List.mem_cons_of_mem _ hu)
    have nd' : ((z :: r).map SuppBitPacket.bit).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      exact ⟨by rcases pos with e | e <;> rw [e]; exact nd.1.2; exact nd.2.1, nd.2.2⟩
    have hperm_zr : ((z :: r).flatMap SuppBitPacket.supp).Perm (l.flatMap SuppBitPacket.supp) := by
      rw [List.flatMap_cons]
      exact (zperm.append_right _).trans hperm_flat
    have hsupp_nd' : ((z :: r).flatMap SuppBitPacket.supp).Nodup :=
      hperm_zr.symm.nodup hsupp_nd
    have val' : sbitCashU SuppBitPacket.raw (z :: r) = sbitCashU SuppBitPacket.raw l := by
      rw [sbitCashU_cons]; omega
    have size := pair.length_eq
    simp only [List.length_cons] at size
    rw [sbitCashU_perm _ pair] at budget
    obtain ⟨c, suppOut, okc, ready, permOut, price⟩ := ih (l := z :: r)
      (by rw [List.length_cons]; omega) h bin nd' hsupp_nd'
      (by rw [val']; exact lim) (by rw [val']; exact odd)
      (budget_step_sbitU budget pq min2 lev)
    rw [val'] at ready
    simp only [List.length_cons] at price
    exact ⟨c, suppOut, okc, ready, permOut.trans hperm_zr, by omega⟩

theorem finish_supp_bits {d cap : Nat} {a : UnsignedSuppPlan} {l : List SuppBitPacket}
    (ok : UnsignedSuppTimed cap a) (all : SuppBitBin a l)
    (dist : (l.map SuppBitPacket.bit).Nodup)
    (hsupp_nd : (l.flatMap SuppBitPacket.supp).Nodup)
    (lim : sbitCashU SuppBitPacket.raw l ≤ cap)
    (odd : sbitCashU SuppBitPacket.raw l % 2 = 1)
    (budget : sbitCashU SuppBitPacket.room l ≤ 2 ^ d) :
    ∃ (c : UnsignedSuppPlan) (suppOut : List Nat),
      UnsignedSuppTimed cap c ∧
      UnsignedSuppReady c (sbitCashU SuppBitPacket.raw l) d suppOut ∧
      suppOut.Perm (l.flatMap SuppBitPacket.supp) ∧
      c.length + 1 ≤ a.length + l.length :=
  finish_supp_bits_aux l.length (Nat.le_refl _) ok all dist hsupp_nd lim odd budget

/-! ### Support-annotated distance table and group-wire power-of-two trees -/

private theorem buildDistTableSupp {b cap : Nat} (ds : List Nat)
    (hpos : ∀ d ∈ ds, 0 < d) (hlim : ∀ d ∈ ds, 1 + 2 ^ (b * d) ≤ cap)
    (hb : 0 < b) :
    ∃ a : UnsignedSuppPlan, UnsignedSuppTimed cap a ∧ a.length = ds.length ∧
      ∀ d ∈ ds, UnsignedSuppReady a (1 + 2 ^ (b * d)) 1 [0, b * d] := by
  induction ds with
  | nil => exact ⟨[], .empty, rfl, by simp⟩
  | cons d rest ih =>
    obtain ⟨a, ok, len, tab⟩ := ih
      (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      (fun x hx => hlim x (List.mem_cons_of_mem _ hx))
    have hd : 0 < b * d := Nat.mul_pos hb (hpos d (List.mem_cons_self ..))
    let g : Gate := ⟨1, 1, b * d⟩
    have hg_val : g.val = 1 + 2 ^ (b * d) := by simp [g, Gate.val]
    have hbd : g.val ≤ cap := by rw [hg_val]; exact hlim d (List.mem_cons_self ..)
    have hodd : g.val % 2 = 1 := by
      rw [hg_val]
      simpa using odd_join 1 1 (b * d) rfl hd
    have hdis : ∀ e ∈ ([0] : List Nat), e ∉ shiftBits g.shift [0] := by
      intro e he hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      simp only [shiftBits, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, g] at hm
      omega
    have hok' : UnsignedSuppTimed cap (⟨g, 1, [0] ++ shiftBits g.shift [0]⟩ :: a) :=
      UnsignedSuppTimed.step ok (UnsignedSuppReady.unit a 0) (UnsignedSuppReady.unit a 0)
        hd hbd hdis
    have hsupp_eq : [0] ++ shiftBits g.shift [0] = [0, b * d] := by
      simp [shiftBits, g]
    rw [hsupp_eq] at hok'
    refine ⟨⟨g, 1, [0, b * d]⟩ :: a, hok', by simp [len], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · rw [← hg_val]; exact UnsignedSuppReady.head hodd
    · exact (tab y hmem).mono (fun _ h => List.mem_cons_of_mem _ h)

/-- Normalized support of a `GroupWire`: exponents `b * (t - g.minPos)` for `t ∈ g.ts`. -/
def groupWireSupp (b : Nat) (g : GroupWire) : List Nat :=
  g.ts.map (fun t => b * (t - g.minPos))

def GroupValidSupp (b : Nat) (a : UnsignedSuppPlan) (g : GroupWire) : Prop :=
  g.minPos ∈ g.ts ∧ (∀ t ∈ g.ts, g.minPos ≤ t) ∧ g.ts.Nodup ∧
  UnsignedSuppReady a g.val g.level (groupWireSupp b g) ∧
  groupSum b g.ts = 2 ^ (b * g.minPos) * g.val

theorem GroupValidSupp.mono {b : Nat} {a c : UnsignedSuppPlan} {g : GroupWire}
    (h : GroupValidSupp b a g) (sub : a ⊆ c) : GroupValidSupp b c g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono sub, h.2.2.2.2⟩

private theorem join_group_wires_supp {b cap : Nat} {a : UnsignedSuppPlan}
    {g1 g2 : GroupWire} (hb : 0 < b) (ok : UnsignedSuppTimed cap a)
    (v1 : GroupValidSupp b a g1) (v2 : GroupValidSupp b a g2)
    (dis : ∀ t ∈ g1.ts, t ∉ g2.ts)
    (lim : groupSum b g1.ts + groupSum b g2.ts ≤ cap) :
    ∃ (g : GroupWire) (row : UnsignedSuppRow),
      UnsignedSuppTimed cap (row :: a) ∧ GroupValidSupp b (row :: a) g ∧
      g.ts.Perm (g1.ts ++ g2.ts) ∧ g.level = max g1.level g2.level + 1 := by
  have hne_pos : g1.minPos ≠ g2.minPos := fun eq => dis g1.minPos v1.1 (eq ▸ v2.1)
  have hne_shift : b * g1.minPos ≠ b * g2.minPos := fun eq =>
    hne_pos (Nat.eq_of_mul_eq_mul_left hb eq)
  have hshift_eq : ∀ (g : GroupWire), (∀ t ∈ g.ts, g.minPos ≤ t) →
      shiftBits (b * g.minPos) (groupWireSupp b g) = g.ts.map (fun t => b * t) := by
    intro g hmin
    unfold shiftBits groupWireSupp
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    have hm := hmin t ht
    simp only [Function.comp_apply]
    calc b * (t - g.minPos) + b * g.minPos
        = b * ((t - g.minPos) + g.minPos) := (Nat.mul_add b _ _).symm
      _ = b * t := by rw [Nat.sub_add_cancel hm]
  have hdis_sh : ∀ e ∈ shiftBits (b * g1.minPos) (groupWireSupp b g1),
      e ∉ shiftBits (b * g2.minPos) (groupWireSupp b g2) := by
    rw [hshift_eq g1 v1.2.1, hshift_eq g2 v2.2.1]
    intro e h1 h2
    obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp h1
    obtain ⟨t2, ht2, heq⟩ := List.mem_map.mp h2
    have := Nat.eq_of_mul_eq_mul_left hb heq
    exact dis t1 ht1 (this ▸ ht2)
  let d := max g1.level g2.level
  have hput : ∀ (x y : GroupWire),
      GroupValidSupp b a x → GroupValidSupp b a y →
      (∀ t ∈ x.ts, t ∉ y.ts) → x.minPos < y.minPos →
      groupSum b x.ts + groupSum b y.ts ≤ cap →
      ∃ (g : GroupWire) (row : UnsignedSuppRow),
        UnsignedSuppTimed cap (row :: a) ∧ GroupValidSupp b (row :: a) g ∧
        g.ts = x.ts ++ y.ts ∧ g.level = max x.level y.level + 1 := by
    intro x y vx vy disxy hlt hlimxy
    let d' := max x.level y.level
    let gate : Gate := ⟨x.val, y.val, b * y.minPos - b * x.minPos⟩
    have hlt_b : b * x.minPos < b * y.minPos := Nat.mul_lt_mul_of_pos_left hlt hb
    have hpos : 0 < gate.shift := Nat.sub_pos_of_lt hlt_b
    have hval : groupSum b (x.ts ++ y.ts) = 2 ^ (b * x.minPos) * gate.val := by
      rw [groupSum_append, vx.2.2.2.2, vy.2.2.2.2, Gate.val, Nat.mul_add, ← Nat.mul_assoc,
        ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt_b)]
    have hbd : gate.val ≤ cap := by
      have h1 : gate.val ≤ 2 ^ (b * x.minPos) * gate.val :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      rw [← hval, groupSum_append] at h1
      omega
    have hsh_y : shiftBits gate.shift (groupWireSupp b y) =
        y.ts.map (fun t => b * (t - x.minPos)) := by
      unfold shiftBits groupWireSupp
      rw [List.map_map]
      apply List.map_congr_left
      intro t ht
      have hmy := vy.2.1 t ht
      dsimp only [gate]
      have h1 : b * (t - y.minPos) + (b * y.minPos - b * x.minPos) =
          b * (t - x.minPos) := by
        have e1 : b * (t - y.minPos) + b * y.minPos = b * t := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hmy]
        have e2 : b * (t - x.minPos) + b * x.minPos = b * t := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      exact h1
    have hdis_g : ∀ e ∈ groupWireSupp b x, e ∉ shiftBits gate.shift (groupWireSupp b y) := by
      rw [hsh_y]
      intro e h1 h2
      obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp h1
      obtain ⟨t2, ht2, heq⟩ := List.mem_map.mp h2
      have h1m := vx.2.1 t1 ht1
      have h2m := vy.2.1 t2 ht2
      have hsub := Nat.eq_of_mul_eq_mul_left hb heq
      have hteq : t1 = t2 := by omega
      exact disxy t1 ht1 (hteq ▸ ht2)
    have hok' := UnsignedSuppTimed.step ok
      (vx.2.2.2.1.later (Nat.le_max_left _ _))
      (vy.2.2.2.1.later (Nat.le_max_right _ _)) hpos hbd hdis_g
    let out : GroupWire := ⟨x.ts ++ y.ts, x.minPos, gate.val, d' + 1⟩
    have hsupp_out : groupWireSupp b x ++ shiftBits gate.shift (groupWireSupp b y) =
        groupWireSupp b out := by
      rw [hsh_y]
      simp [groupWireSupp, out]
    rw [hsupp_out] at hok'
    have hnd : (x.ts ++ y.ts).Nodup := by
      rw [List.nodup_append]
      exact ⟨vx.2.2.1, vy.2.2.1, fun u hu v hv heq => disxy u hu (heq ▸ hv)⟩
    have hmin_all : ∀ t ∈ x.ts ++ y.ts, x.minPos ≤ t := by
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact vx.2.1 t h
      · have := vy.2.1 t h; omega
    exact ⟨out, ⟨gate, d' + 1, groupWireSupp b out⟩, hok',
      ⟨List.mem_append_left _ vx.1, hmin_all, hnd,
        UnsignedSuppReady.head (odd_join _ _ _ vx.2.2.2.1.1 hpos), hval⟩,
      rfl, rfl⟩
  rcases Nat.lt_or_gt_of_ne hne_pos with h | h
  · obtain ⟨g, row, hok, hv, hts, hlev⟩ := hput g1 g2 v1 v2 dis h lim
    exact ⟨g, row, hok, hv, hts ▸ .refl _, hlev⟩
  · have dis' : ∀ t ∈ g2.ts, t ∉ g1.ts := fun t h2 h1 => dis t h1 h2
    obtain ⟨g, row, hok, hv, hts, hlev⟩ := hput g2 g1 v2 v1 dis' h (by omega)
    exact ⟨g, row, hok, hv, hts ▸ List.perm_append_comm, by rw [hlev, Nat.max_comm]⟩

private theorem build_pow2_tree_supp {b cap : Nat} (hb : 0 < b) (k d0 : Nat)
    {a : UnsignedSuppPlan} (gs : List GroupWire)
    (hlen : gs.length = 2 ^ k)
    (ok : UnsignedSuppTimed cap a)
    (hvalid : ∀ g ∈ gs, GroupValidSupp b a g ∧ g.level = d0)
    (hdis : (gs.flatMap GroupWire.ts).Nodup)
    (hlim : (gs.map (fun g => groupSum b g.ts)).sum ≤ cap) :
    ∃ (c : UnsignedSuppPlan) (out : GroupWire),
      UnsignedSuppTimed cap c ∧ a ⊆ c ∧ c.length = a.length + (2 ^ k - 1) ∧
      GroupValidSupp b c out ∧ out.ts.Perm (gs.flatMap GroupWire.ts) ∧ out.level = d0 + k := by
  induction k generalizing a gs with
  | zero =>
    rw [Nat.pow_zero] at hlen
    match gs, hlen with
    | [g], _ =>
      have hv := hvalid g (List.mem_cons_self ..)
      refine ⟨a, g, ok, fun _ h => h, by simp, hv.1, by simp, by rw [hv.2]; simp⟩
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    let gs1 := gs.take (2 ^ k)
    let gs2 := gs.drop (2 ^ k)
    have hsplit : gs1 ++ gs2 = gs := List.take_append_drop (2 ^ k) gs
    have hlen1 : gs1.length = 2 ^ k := by simp only [gs1, List.length_take]; omega
    have hlen2 : gs2.length = 2 ^ k := by simp only [gs2, List.length_drop]; omega
    rw [← hsplit, List.flatMap_append, List.nodup_append] at hdis
    rw [← hsplit, List.map_append, List.sum_append] at hlim
    have hv1 : ∀ g ∈ gs1, GroupValidSupp b a g ∧ g.level = d0 :=
      fun g hg => hvalid g (hsplit ▸ List.mem_append_left _ hg)
    have hv2 : ∀ g ∈ gs2, GroupValidSupp b a g ∧ g.level = d0 :=
      fun g hg => hvalid g (hsplit ▸ List.mem_append_right _ hg)
    obtain ⟨c1, o1, ok1, sub1, len1, val1, perm1, lev1⟩ :=
      ih gs1 hlen1 ok hv1 hdis.1 (by omega)
    have hv2' : ∀ g ∈ gs2, GroupValidSupp b c1 g ∧ g.level = d0 :=
      fun g hg => ⟨(hv2 g hg).1.mono sub1, (hv2 g hg).2⟩
    obtain ⟨c2, o2, ok2, sub2, len2, val2, perm2, lev2⟩ :=
      ih gs2 hlen2 ok1 hv2' hdis.2.1 (by omega)
    have hsum_eq1 : groupSum b o1.ts = (gs1.map (fun g => groupSum b g.ts)).sum := by
      rw [groupSum_perm b perm1]
      clear ok1 ok2 sub1 sub2 len1 len2 val1 val2 perm1 perm2 lev1 lev2 hdis hlim hv1 hv2 hv2'
      induction gs1 with
      | nil => simp
      | cons g rest ihg => simp [ihg]
    have hsum_eq2 : groupSum b o2.ts = (gs2.map (fun g => groupSum b g.ts)).sum := by
      rw [groupSum_perm b perm2]
      clear ok1 ok2 sub1 sub2 len1 len2 val1 val2 perm1 perm2 lev1 lev2 hdis hlim hv1 hv2 hv2'
      induction gs2 with
      | nil => simp
      | cons g rest ihg => simp [ihg]
    have hdis12 : ∀ t ∈ o1.ts, t ∉ o2.ts := fun t ht1 ht2 =>
      hdis.2.2 t (perm1.mem_iff.mp ht1) t (perm2.mem_iff.mp ht2) rfl
    obtain ⟨out, row, ok3, val3, hperm3, hlev⟩ :=
      join_group_wires_supp hb ok2 (val1.mono sub2) val2 hdis12 (by omega)
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    refine ⟨row :: c2, out, ok3,
      fun _ h => List.mem_cons_of_mem _ (sub2 (sub1 h)),
      by simp only [List.length_cons, len2, len1, hpow]; omega,
      val3, ?_, by rw [hlev, lev1, lev2, Nat.max_self, Nat.add_assoc]⟩
    rw [← hsplit, List.flatMap_append]
    exact hperm3.trans (perm1.append perm2)

theorem build_uniform_pow2_groups_supp {b cap : Nat} (hb : 0 < b) (d0 : Nat)
    {a : UnsignedSuppPlan} (gs : List GroupWire)
    (ok : UnsignedSuppTimed cap a)
    (hvalid : ∀ g ∈ gs, GroupValidSupp b a g ∧ g.level = d0 ∧ g.ts.length = 2 ^ d0)
    (hdis : (gs.flatMap GroupWire.ts).Nodup)
    (hlim : (gs.map (fun g => groupSum b g.ts)).sum ≤ cap) :
    ∃ (c : UnsignedSuppPlan) (outs : List GroupWire),
      UnsignedSuppTimed cap c ∧ a ⊆ c ∧ c.length + outs.length = a.length + gs.length ∧
      outs.length ≤ gs.length.log2 + 1 ∧
      (∀ o ∈ outs, GroupValidSupp b c o ∧ o.ts.length = 2 ^ o.level) ∧
      (outs.flatMap GroupWire.ts).Perm (gs.flatMap GroupWire.ts) := by
  obtain ⟨chunks, sp⟩ := splitPow2_exists gs
  have hchunks_dis : (chunks.flatMap (fun ch => ch.2.flatMap GroupWire.ts)).Nodup := by
    have hp : (chunks.flatMap (fun ch => ch.2.flatMap GroupWire.ts)).Perm
        (gs.flatMap GroupWire.ts) := by
      rw [← flatMap_assoc_s]
      exact perm_flatMap_s GroupWire.ts sp.perm
    exact hp.symm.nodup hdis
  have hchunks_lim :
      (chunks.map (fun ch => (ch.2.map (fun g => groupSum b g.ts)).sum)).sum ≤ cap := by
    have h1 : ∀ cs : List (Nat × List GroupWire),
        (cs.map (fun ch => (ch.2.map (fun g => groupSum b g.ts)).sum)).sum =
        ((cs.flatMap Prod.snd).map (fun g => groupSum b g.ts)).sum := by
      intro cs
      induction cs with
      | nil => simp
      | cons ch rest ihc =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, ihc]
    rw [h1 chunks]
    have hp := perm_sum_nat (sp.perm.map (fun g => groupSum b g.ts))
    omega
  have hflat_len : ∀ (ls : List GroupWire),
      (∀ g ∈ ls, g.ts.length = 2 ^ d0) →
      (ls.flatMap GroupWire.ts).length = ls.length * 2 ^ d0 := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons g rest ihl =>
      rw [List.flatMap_cons, List.length_append, hls g (List.mem_cons_self ..),
        ihl (fun x hx => hls x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
      omega
  have haux : ∀ (cs : List (Nat × List GroupWire)) (a0 : UnsignedSuppPlan),
      UnsignedSuppTimed cap a0 →
      (∀ g ∈ cs.flatMap Prod.snd, GroupValidSupp b a0 g ∧ g.level = d0 ∧ g.ts.length = 2 ^ d0) →
      (∀ ch ∈ cs, ch.2.length = 2 ^ ch.1) →
      (cs.flatMap (fun ch => ch.2.flatMap GroupWire.ts)).Nodup →
      (cs.map (fun ch => (ch.2.map (fun g => groupSum b g.ts)).sum)).sum ≤ cap →
      ∃ (c : UnsignedSuppPlan) (outs : List GroupWire),
        UnsignedSuppTimed cap c ∧ a0 ⊆ c ∧
        c.length + outs.length = a0.length + (cs.flatMap Prod.snd).length ∧
        outs.length = cs.length ∧
        (∀ o ∈ outs, GroupValidSupp b c o ∧ o.ts.length = 2 ^ o.level) ∧
        (outs.flatMap GroupWire.ts).Perm (cs.flatMap (fun ch => ch.2.flatMap GroupWire.ts)) := by
    intro cs
    induction cs with
    | nil =>
      intro a0 ok0 _ _ _ _
      exact ⟨a0, [], ok0, fun _ h => h, rfl, rfl, by simp, .refl _⟩
    | cons ch rest ihc =>
      intro a0 ok0 hv0 hsz0 hnd0 hlm0
      simp only [List.flatMap_cons, List.nodup_append] at hnd0
      simp only [List.map_cons, List.sum_cons] at hlm0
      have hch_v : ∀ g ∈ ch.2, GroupValidSupp b a0 g ∧ g.level = d0 := fun g hg =>
        have h := hv0 g (by rw [List.flatMap_cons]; exact List.mem_append_left _ hg)
        ⟨h.1, h.2.1⟩
      have hch_sz : ∀ g ∈ ch.2, g.ts.length = 2 ^ d0 := fun g hg =>
        (hv0 g (by rw [List.flatMap_cons]; exact List.mem_append_left _ hg)).2.2
      obtain ⟨c1, o1, ok1, sub1, len1, val1, perm1, lev1⟩ :=
        build_pow2_tree_supp hb ch.1 d0 ch.2 (hsz0 ch (List.mem_cons_self ..)) ok0 hch_v
          hnd0.1 (by omega)
      have hrest_v : ∀ g ∈ rest.flatMap Prod.snd,
          GroupValidSupp b c1 g ∧ g.level = d0 ∧ g.ts.length = 2 ^ d0 := fun g hg =>
        have h := hv0 g (by rw [List.flatMap_cons]; exact List.mem_append_right _ hg)
        ⟨h.1.mono sub1, h.2.1, h.2.2⟩
      obtain ⟨c2, outs, ok2, sub2, len2, olen2, ov2, op2⟩ :=
        ihc c1 ok1 hrest_v
          (fun x hx => hsz0 x (List.mem_cons_of_mem _ hx)) hnd0.2.1 (by omega)
      have hpos : 0 < 2 ^ ch.1 := Nat.pow_pos (by decide)
      have ho1_len : o1.ts.length = 2 ^ o1.level := by
        rw [perm1.length_eq, hflat_len ch.2 hch_sz, hsz0 ch (List.mem_cons_self ..),
          lev1, Nat.pow_add, Nat.mul_comm]
      refine ⟨c2, o1 :: outs, ok2, fun _ h => sub2 (sub1 h), ?_, by simp [olen2], ?_, ?_⟩
      · simp only [List.flatMap_cons, List.length_append, List.length_cons] at len2 ⊢
        have := hsz0 ch (List.mem_cons_self ..)
        omega
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | hm
        · exact ⟨val1.mono sub2, ho1_len⟩
        · exact ov2 o hm
      · simp only [List.flatMap_cons]
        exact perm1.append op2
  have hv_chunks : ∀ g ∈ chunks.flatMap Prod.snd,
      GroupValidSupp b a g ∧ g.level = d0 ∧ g.ts.length = 2 ^ d0 :=
    fun g hg => hvalid g (sp.perm.mem_iff.mp hg)
  obtain ⟨c, outs, okc, subc, lenc, olenc, ovc, opc⟩ :=
    haux chunks a ok hv_chunks sp.sizes hchunks_dis hchunks_lim
  have hchunks_len : (chunks.flatMap Prod.snd).length = gs.length := sp.perm.length_eq
  refine ⟨c, outs, okc, subc, by omega, by rw [olenc]; exact sp.chunks_le, ovc, ?_⟩
  have hperm_flat : (chunks.flatMap (fun ch => ch.2.flatMap GroupWire.ts)).Perm
      (gs.flatMap GroupWire.ts) := by
    rw [← flatMap_assoc_s]
    exact perm_flatMap_s GroupWire.ts sp.perm
  exact opc.trans hperm_flat

private theorem transpose_group_list_supp {b : Nat} (hb : 0 < b)
    (a : UnsignedSuppPlan) (c : Nat) (outs : List GroupWire)
    (hc : c < 2 ^ b)
    (hvalid : ∀ o ∈ outs, GroupValidSupp b a o ∧ o.ts.length = 2 ^ o.level)
    (hdis : (outs.flatMap GroupWire.ts).Nodup) :
    ∃ pkts : List SuppBitPacket,
      SuppBitBin a pkts ∧
      pkts.length = outs.length * wt c ∧
      (pkts.map SuppBitPacket.bit).Nodup ∧
      (pkts.flatMap SuppBitPacket.supp).Nodup ∧
      (∀ e ∈ pkts.map SuppBitPacket.bit, ∃ t ∈ outs.flatMap GroupWire.ts,
        ∃ r ∈ bitPositions 0 b c, e = b * t + r) ∧
      (∀ e ∈ pkts.flatMap SuppBitPacket.supp, ∃ t ∈ outs.flatMap GroupWire.ts,
        ∃ r ∈ bitPositions 0 b c, e = b * t + r) ∧
      sbitCashU SuppBitPacket.raw pkts = c * groupSum b (outs.flatMap GroupWire.ts) ∧
      sbitCashU SuppBitPacket.room pkts = wt c * (outs.flatMap GroupWire.ts).length := by
  have hpos_spec := bitPositions_spec 0 b c hc
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at hpos_spec
  let rs := bitPositions 0 b c
  have haux : ∀ (ls : List GroupWire),
      (∀ o ∈ ls, GroupValidSupp b a o ∧ o.ts.length = 2 ^ o.level) →
      (ls.flatMap GroupWire.ts).Nodup →
      ∃ pkts : List SuppBitPacket,
        SuppBitBin a pkts ∧
        pkts.length = ls.length * wt c ∧
        (pkts.map SuppBitPacket.bit).Nodup ∧
        (pkts.flatMap SuppBitPacket.supp).Nodup ∧
        (∀ e ∈ pkts.map SuppBitPacket.bit, ∃ t ∈ ls.flatMap GroupWire.ts,
          ∃ r ∈ rs, e = b * t + r) ∧
        (∀ e ∈ pkts.flatMap SuppBitPacket.supp, ∃ t ∈ ls.flatMap GroupWire.ts,
          ∃ r ∈ rs, e = b * t + r) ∧
        sbitCashU SuppBitPacket.raw pkts = c * groupSum b (ls.flatMap GroupWire.ts) ∧
        sbitCashU SuppBitPacket.room pkts = wt c * (ls.flatMap GroupWire.ts).length := by
    intro ls
    induction ls with
    | nil =>
      intro _ _
      exact ⟨[], by simp [SuppBitBin], by simp, by simp, by simp, by simp, by simp,
        by simp, by simp⟩
    | cons o rest iho =>
      intro hv hd
      rw [List.flatMap_cons, List.nodup_append] at hd
      have ho := hv o (List.mem_cons_self ..)
      obtain ⟨rpkts, hrbin, hrlen, hrnd, hrsnd, hrbit, hrsupp, hrraw, hrroom⟩ :=
        iho (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hd.2.1
      let mkPkt : Nat → SuppBitPacket := fun r =>
        ⟨b * o.minPos + r, 2 ^ r * groupSum b o.ts, o.level, o.ts.map (fun t => b * t + r)⟩
      let opkts : List SuppBitPacket := rs.map mkPkt
      have hop_bin : SuppBitBin a opkts := by
        intro p hp
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        refine ⟨o.val, groupWireSupp b o, ho.1.2.2.2.1, ?_, ?_⟩
        · dsimp only [mkPkt]
          rw [ho.1.2.2.2.2, Nat.pow_add, Nat.mul_comm (2 ^ (b * o.minPos)) (2 ^ r), Nat.mul_assoc]
        · dsimp only [mkPkt]
          unfold shiftBits groupWireSupp
          rw [List.map_map]
          apply List.map_congr_left
          intro t ht
          have hmt := ho.1.2.1 t ht
          simp only [Function.comp_apply]
          have h1 : b * (t - o.minPos) + b * o.minPos = b * t := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hmt]
          omega
      have hop_len : opkts.length = wt c := by
        simp only [opkts, List.length_map, rs, hpos_spec.2.2.1]
      have hop_nd : (opkts.map SuppBitPacket.bit).Nodup := by
        rw [List.map_map]
        exact nodup_map_inj_s (fun r1 _ r2 _ h => by
          change b * o.minPos + r1 = b * o.minPos + r2 at h; omega) hpos_spec.2.1
      have hop_bit : ∀ e ∈ opkts.map SuppBitPacket.bit,
          ∃ t ∈ o.ts, ∃ r ∈ rs, e = b * t + r := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        exact ⟨o.minPos, ho.1.1, r, hr, rfl⟩
      have hop_supp : ∀ e ∈ opkts.flatMap SuppBitPacket.supp,
          ∃ t ∈ o.ts, ∃ r ∈ rs, e = b * t + r := by
        intro e he
        obtain ⟨p, hp, hpe⟩ := List.mem_flatMap.mp he
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpe
        exact ⟨t, ht, r, hr, rfl⟩
      have hop_snd : (opkts.flatMap SuppBitPacket.supp).Nodup := by
        have haux_r : ∀ rs' : List Nat, rs'.Nodup → (∀ r ∈ rs', r < b) →
            ((rs'.map mkPkt).flatMap SuppBitPacket.supp).Nodup := by
          intro rs' hrnd' hrlt'
          induction rs' with
          | nil => simp
          | cons r rr ihr =>
            rw [List.nodup_cons] at hrnd'
            simp only [List.map_cons, List.flatMap_cons, List.nodup_append]
            refine ⟨?_, ihr hrnd'.2 (fun x hx => hrlt' x (List.mem_cons_of_mem _ hx)), ?_⟩
            · exact nodup_map_inj_s (fun t1 _ t2 _ heq => by
                have hmul : b * t1 = b * t2 := by omega
                exact Nat.eq_of_mul_eq_mul_left hb hmul) ho.1.2.2.1
            · intro e1 h1 e2 h2 heq
              obtain ⟨t1, _, rfl⟩ := List.mem_map.mp h1
              obtain ⟨p, hp, hpe⟩ := List.mem_flatMap.mp h2
              obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hp
              obtain ⟨t2, _, rfl⟩ := List.mem_map.mp hpe
              have hr1_lt := hrlt' r (List.mem_cons_self ..)
              have hr2_lt := hrlt' r2 (List.mem_cons_of_mem _ hr2)
              have hreq : r = r2 := by
                have hm1 : (b * t1 + r) % b = r := by
                  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
                have hm2 : (b * t2 + r2) % b = r2 := by
                  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr2_lt]
                rw [← hm1, ← hm2, heq]
              exact hrnd'.1 (hreq ▸ hr2)
        exact haux_r rs hpos_spec.2.1 (fun r hr => (hpos_spec.1 r hr).2)
      have hdis_bit : ∀ e1 ∈ opkts.map SuppBitPacket.bit,
          ∀ e2 ∈ rpkts.map SuppBitPacket.bit, e1 ≠ e2 := by
        intro e1 h1 e2 h2 heq
        obtain ⟨t1, ht1, r1, hr1, rfl⟩ := hop_bit e1 h1
        obtain ⟨t2, ht2, r2, hr2, rfl⟩ := hrbit e2 h2
        have hteq : t1 = t2 := by
          have hd1 := mul_add_div_s hb (hpos_spec.1 r1 hr1).2 (x := t1)
          have hd2 := mul_add_div_s hb (hpos_spec.1 r2 hr2).2 (x := t2)
          rw [← hd1, ← hd2, heq]
        exact hd.2.2 t1 ht1 t2 ht2 hteq
      have hdis_supp : ∀ e1 ∈ opkts.flatMap SuppBitPacket.supp,
          ∀ e2 ∈ rpkts.flatMap SuppBitPacket.supp, e1 ≠ e2 := by
        intro e1 h1 e2 h2 heq
        obtain ⟨t1, ht1, r1, hr1, rfl⟩ := hop_supp e1 h1
        obtain ⟨t2, ht2, r2, hr2, rfl⟩ := hrsupp e2 h2
        have hteq : t1 = t2 := by
          have hd1 := mul_add_div_s hb (hpos_spec.1 r1 hr1).2 (x := t1)
          have hd2 := mul_add_div_s hb (hpos_spec.1 r2 hr2).2 (x := t2)
          rw [← hd1, ← hd2, heq]
        exact hd.2.2 t1 ht1 t2 ht2 hteq
      have hop_raw : sbitCashU SuppBitPacket.raw opkts = c * groupSum b o.ts := by
        have hsum_map : ∀ ls' : List Nat,
            sbitCashU SuppBitPacket.raw (ls'.map mkPkt) =
            (ls'.map (fun r => 2 ^ r)).sum * groupSum b o.ts := by
          intro ls'
          induction ls' with
          | nil => simp
          | cons r rr ihr =>
            simp only [List.map_cons, sbitCashU_cons, mkPkt, List.sum_cons, ihr, Nat.add_mul]
        rw [show opkts = rs.map mkPkt from rfl, hsum_map, hpos_spec.2.2.2]
      have hop_room : sbitCashU SuppBitPacket.room opkts = wt c * o.ts.length := by
        have hsum_room : ∀ ls' : List Nat,
            sbitCashU SuppBitPacket.room (ls'.map mkPkt) = ls'.length * 2 ^ o.level := by
          intro ls'
          induction ls' with
          | nil => simp
          | cons _ rr ihr =>
            simp only [List.map_cons, sbitCashU_cons, SuppBitPacket.room, mkPkt,
              List.length_cons, ihr, Nat.succ_mul]
            omega
        rw [show opkts = rs.map mkPkt from rfl, hsum_room, ← ho.2, hpos_spec.2.2.1]
      refine ⟨opkts ++ rpkts,
        fun p hp => (List.mem_append.mp hp).elim (hop_bin p) (hrbin p),
        by rw [List.length_append, hop_len, hrlen, List.length_cons, Nat.succ_mul]; omega,
        by rw [List.map_append, List.nodup_append]; exact ⟨hop_nd, hrnd, hdis_bit⟩,
        by rw [List.flatMap_append, List.nodup_append]; exact ⟨hop_snd, hrsnd, hdis_supp⟩,
        fun e he => by
          rw [List.map_append, List.mem_append] at he; rw [List.flatMap_cons]
          rcases he with h | h
          · obtain ⟨t, ht, r, hr, rfl⟩ := hop_bit e h; exact ⟨t, List.mem_append_left _ ht, r, hr, rfl⟩
          · obtain ⟨t, ht, r, hr, rfl⟩ := hrbit e h; exact ⟨t, List.mem_append_right _ ht, r, hr, rfl⟩,
        fun e he => by
          rw [List.flatMap_append, List.mem_append] at he; rw [List.flatMap_cons]
          rcases he with h | h
          · obtain ⟨t, ht, r, hr, rfl⟩ := hop_supp e h; exact ⟨t, List.mem_append_left _ ht, r, hr, rfl⟩
          · obtain ⟨t, ht, r, hr, rfl⟩ := hrsupp e h; exact ⟨t, List.mem_append_right _ ht, r, hr, rfl⟩,
        by rw [sbitCashU_append, hop_raw, hrraw, List.flatMap_cons, groupSum_append, Nat.mul_add],
        by rw [sbitCashU_append, hop_room, hrroom, List.flatMap_cons, List.length_append, Nat.mul_add]⟩
  exact haux outs hvalid hdis

private theorem color_block_sum_s {b : Nat} (c : Nat) (bs : List (Block Nat))
    (hcol : ∀ bl ∈ bs, bl.color = c) :
    blockSum b bs = c * groupSum b (bs.map Block.pos) := by
  induction bs with
  | nil => simp [blockSum, groupSum]
  | cons bl rest ih =>
    have hc := hcol bl (List.mem_cons_self ..)
    have hr := ih (fun x hx => hcol x (List.mem_cons_of_mem _ hx))
    simp only [blockSum, List.map_cons, List.sum_cons, groupSum_cons, hc] at hr ⊢
    rw [hr, Nat.mul_add]
    have : 2 ^ (b * bl.pos) * c = c * 2 ^ (b * bl.pos) := Nat.mul_comm _ _
    omega

private theorem color_block_weight_s (c : Nat) (bs : List (Block Nat))
    (hcol : ∀ bl ∈ bs, bl.color = c) :
    blockWeight bs = wt c * bs.length := by
  induction bs with
  | nil => simp [blockWeight]
  | cons bl rest ih =>
    have hc := hcol bl (List.mem_cons_self ..)
    have hr := ih (fun x hx => hcol x (List.mem_cons_of_mem _ hx))
    simp only [blockWeight, List.map_cons, List.sum_cons, List.length_cons, hc] at hr ⊢
    rw [hr, Nat.mul_succ]
    omega

private theorem compile_one_color_supp {b cap N : Nat} (hb : 0 < b)
    {a : UnsignedSuppPlan} (c : Nat) (hc : 0 < c ∧ c < 2 ^ b)
    (ps : List (Pair Nat)) (us : List (Block Nat))
    (ok : UnsignedSuppTimed cap a)
    (hdist_tab : ∀ p ∈ ps, UnsignedSuppReady a (1 + 2 ^ (b * p.dist)) 1 [0, b * p.dist] ∧ 0 < p.dist)
    (hnd : ((pairsToBlocks ps ++ us).map Block.pos).Nodup)
    (hplen : ps.length ≤ N) (hulen : us.length ≤ N)
    (hlim : c * groupSum b ((pairsToBlocks ps ++ us).map Block.pos) ≤ cap) :
    ∃ (a' : UnsignedSuppPlan) (pkts : List SuppBitPacket),
      UnsignedSuppTimed cap a' ∧ a ⊆ a' ∧
      a'.length ≤ a.length + ps.length + us.length ∧
      pkts.length ≤ 2 * (N.log2 + 1) * b ∧
      SuppBitBin a' pkts ∧
      (pkts.map SuppBitPacket.bit).Nodup ∧
      (pkts.flatMap SuppBitPacket.supp).Nodup ∧
      (∀ e ∈ pkts.map SuppBitPacket.bit,
        ∃ t ∈ (pairsToBlocks ps ++ us).map Block.pos, ∃ r ∈ bitPositions 0 b c, e = b * t + r) ∧
      (∀ e ∈ pkts.flatMap SuppBitPacket.supp,
        ∃ t ∈ (pairsToBlocks ps ++ us).map Block.pos, ∃ r ∈ bitPositions 0 b c, e = b * t + r) ∧
      sbitCashU SuppBitPacket.raw pkts = c * groupSum b ((pairsToBlocks ps ++ us).map Block.pos) ∧
      sbitCashU SuppBitPacket.room pkts = wt c * (pairsToBlocks ps ++ us).length := by
  rw [List.map_append, List.nodup_append] at hnd
  rw [List.map_append, groupSum_append, Nat.mul_add] at hlim
  let mkPair : Pair Nat → GroupWire :=
    fun p => GroupWire.mk [p.lo, p.lo + p.dist] p.lo (1 + 2 ^ (b * p.dist)) 1
  let pairWires : List GroupWire := ps.map mkPair
  have hpw_flat : pairWires.flatMap GroupWire.ts = (pairsToBlocks ps).map Block.pos := by
    have haux : ∀ ls : List (Pair Nat),
        (ls.map mkPair).flatMap GroupWire.ts = (pairsToBlocks ls).map Block.pos := by
      intro ls
      induction ls with
      | nil => simp
      | cons p rest ihr =>
        simp only [List.map_cons, List.flatMap_cons, pairsToBlocks_cons, mkPair,
          List.cons_append, List.nil_append, ihr]
    exact haux ps
  have hpw_sum : (pairWires.map (fun g => groupSum b g.ts)).sum =
      groupSum b ((pairsToBlocks ps).map Block.pos) := by
    rw [← hpw_flat]
    clear hpw_flat hdist_tab hnd hplen hulen hlim
    induction pairWires with
    | nil => simp
    | cons g rest ihr => simp [ihr]
  have hpw_valid : ∀ g ∈ pairWires, GroupValidSupp b a g ∧ g.level = 1 ∧ g.ts.length = 2 ^ 1 := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hready, hdpos⟩ := hdist_tab p hp
    have hnd_pair : ([p.lo, p.lo + p.dist] : List Nat).Nodup := by simp; omega
    have hmin_pair : ∀ t ∈ ([p.lo, p.lo + p.dist] : List Nat), p.lo ≤ t := by
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> omega
    have hgsupp : groupWireSupp b (mkPair p) = [0, b * p.dist] := by
      simp [groupWireSupp, mkPair]
    have hsum_pair : groupSum b [p.lo, p.lo + p.dist] =
        2 ^ (b * p.lo) * (1 + 2 ^ (b * p.dist)) := by
      simp only [groupSum_cons, groupSum_nil, Nat.add_zero, Nat.mul_add, Nat.mul_one]
      rw [Nat.pow_add]
    exact ⟨⟨List.mem_cons_self .., hmin_pair, hnd_pair, hgsupp ▸ hready, hsum_pair⟩, rfl, rfl⟩
  have hpw_dis : (pairWires.flatMap GroupWire.ts).Nodup := by rw [hpw_flat]; exact hnd.1
  have hpw_lim : (pairWires.map (fun g => groupSum b g.ts)).sum ≤ cap := by
    rw [hpw_sum]; exact Nat.le_trans (Nat.le_mul_of_pos_left _ hc.1) (by omega)
  obtain ⟨a1, pouts, ok1, sub1, plen1, pcnt1, pval1, pperm1⟩ :=
    build_uniform_pow2_groups_supp hb 1 pairWires ok hpw_valid hpw_dis hpw_lim
  let singWires : List GroupWire := us.map (fun u => ⟨[u.pos], u.pos, 1, 0⟩)
  have hsw_flat : singWires.flatMap GroupWire.ts = us.map Block.pos := by
    have haux : ∀ ls : List (Block Nat),
        (ls.map (fun u => ({ ts := [u.pos], minPos := u.pos, val := 1, level := 0 } : GroupWire))).flatMap
          GroupWire.ts = ls.map Block.pos := by
      intro ls
      induction ls with
      | nil => simp
      | cons u rest ihu =>
        simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, ihu]
    exact haux us
  have hsw_sum : (singWires.map (fun g => groupSum b g.ts)).sum =
      groupSum b (us.map Block.pos) := by
    rw [← hsw_flat]
    clear hsw_flat hpw_flat hpw_sum hpw_valid hpw_dis hpw_lim hdist_tab hnd hplen hulen hlim
    induction singWires with
    | nil => simp
    | cons g rest ihr => simp [ihr]
  have hsw_valid : ∀ g ∈ singWires, GroupValidSupp b a1 g ∧ g.level = 0 ∧ g.ts.length = 2 ^ 0 := by
    intro g hg
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
    have hgsupp : groupWireSupp b ⟨[u.pos], u.pos, 1, 0⟩ = [0] := by simp [groupWireSupp]
    exact ⟨⟨List.mem_cons_self .., by simp, by simp, hgsupp ▸ UnsignedSuppReady.unit a1 0,
      by simp [groupSum]⟩, rfl, rfl⟩
  have hsw_dis : (singWires.flatMap GroupWire.ts).Nodup := by rw [hsw_flat]; exact hnd.2.1
  have hsw_lim : (singWires.map (fun g => groupSum b g.ts)).sum ≤ cap := by
    rw [hsw_sum]; exact Nat.le_trans (Nat.le_mul_of_pos_left _ hc.1) (by omega)
  obtain ⟨a2, souts, ok2, sub2, slen2, scnt2, sval2, sperm2⟩ :=
    build_uniform_pow2_groups_supp hb 0 singWires ok1 hsw_valid hsw_dis hsw_lim
  have hpo_valid2 : ∀ o ∈ pouts, GroupValidSupp b a2 o ∧ o.ts.length = 2 ^ o.level :=
    fun o ho => ⟨(pval1 o ho).1.mono sub2, (pval1 o ho).2⟩
  have hpo_dis : (pouts.flatMap GroupWire.ts).Nodup := pperm1.symm.nodup hpw_dis
  have hso_dis : (souts.flatMap GroupWire.ts).Nodup := sperm2.symm.nodup hsw_dis
  obtain ⟨ppkts, ppbin, pplen, ppnd, ppsnd, ppbit, ppsupp, ppraw, pproom⟩ :=
    transpose_group_list_supp hb a2 c pouts hc.2 hpo_valid2 hpo_dis
  obtain ⟨spkts, spbin, splen, spnd, spsnd, spbit, spsupp, spraw, sproom⟩ :=
    transpose_group_list_supp hb a2 c souts hc.2 sval2 hso_dis
  have hpos_sp := (bitPositions_spec 0 b c hc.2).1
  have hdis_ps_bit : ∀ e1 ∈ ppkts.map SuppBitPacket.bit,
      ∀ e2 ∈ spkts.map SuppBitPacket.bit, e1 ≠ e2 := by
    intro e1 h1 e2 h2 heq
    obtain ⟨t1, ht1, r1, hr1, rfl⟩ := ppbit e1 h1
    obtain ⟨t2, ht2, r2, hr2, rfl⟩ := spbit e2 h2
    have hteq : t1 = t2 := by
      have hd1 := mul_add_div_s hb (by simpa using (hpos_sp r1 hr1).2) (x := t1)
      have hd2 := mul_add_div_s hb (by simpa using (hpos_sp r2 hr2).2) (x := t2)
      rw [← hd1, ← hd2, heq]
    exact hnd.2.2 t1 (hpw_flat ▸ pperm1.mem_iff.mp ht1) t2 (hsw_flat ▸ sperm2.mem_iff.mp ht2) hteq
  have hdis_ps_supp : ∀ e1 ∈ ppkts.flatMap SuppBitPacket.supp,
      ∀ e2 ∈ spkts.flatMap SuppBitPacket.supp, e1 ≠ e2 := by
    intro e1 h1 e2 h2 heq
    obtain ⟨t1, ht1, r1, hr1, rfl⟩ := ppsupp e1 h1
    obtain ⟨t2, ht2, r2, hr2, rfl⟩ := spsupp e2 h2
    have hteq : t1 = t2 := by
      have hd1 := mul_add_div_s hb (by simpa using (hpos_sp r1 hr1).2) (x := t1)
      have hd2 := mul_add_div_s hb (by simpa using (hpos_sp r2 hr2).2) (x := t2)
      rw [← hd1, ← hd2, heq]
    exact hnd.2.2 t1 (hpw_flat ▸ pperm1.mem_iff.mp ht1) t2 (hsw_flat ▸ sperm2.mem_iff.mp ht2) hteq
  have hwt_le_b : wt c ≤ b := wt_width hc.2
  have hp_log : pairWires.length.log2 ≤ N.log2 := by
    rw [show pairWires.length = ps.length by simp [pairWires]]; exact log2_le_s hplen
  have hs_log : singWires.length.log2 ≤ N.log2 := by
    rw [show singWires.length = us.length by simp [singWires]]; exact log2_le_s hulen
  have hpkts_len : (ppkts ++ spkts).length ≤ 2 * (N.log2 + 1) * b := by
    rw [List.length_append, pplen, splen]
    have h1 : pouts.length ≤ N.log2 + 1 := by omega
    have h2 : souts.length ≤ N.log2 + 1 := by omega
    have h3 : pouts.length * wt c ≤ (N.log2 + 1) * b := Nat.mul_le_mul h1 hwt_le_b
    have h4 : souts.length * wt c ≤ (N.log2 + 1) * b := Nat.mul_le_mul h2 hwt_le_b
    have h5 : (N.log2 + 1) * b + (N.log2 + 1) * b = 2 * (N.log2 + 1) * b := by
      rw [← Nat.two_mul, ← Nat.mul_assoc]
    omega
  have hcost : a2.length ≤ a.length + ps.length + us.length := by
    have hl1 : pairWires.length = ps.length := by simp [pairWires]
    have hl2 : singWires.length = us.length := by simp [singWires]
    omega
  refine ⟨a2, ppkts ++ spkts, ok2, fun _ h => sub2 (sub1 h), hcost, hpkts_len,
    fun p hp => (List.mem_append.mp hp).elim (ppbin p) (spbin p),
    by rw [List.map_append, List.nodup_append]; exact ⟨ppnd, spnd, hdis_ps_bit⟩,
    by rw [List.flatMap_append, List.nodup_append]; exact ⟨ppsnd, spsnd, hdis_ps_supp⟩,
    fun e he => by
      rw [List.map_append, List.mem_append] at he; rw [List.map_append]
      rcases he with h | h
      · obtain ⟨t, ht, r, hr, rfl⟩ := ppbit e h
        exact ⟨t, List.mem_append_left _ (hpw_flat ▸ pperm1.mem_iff.mp ht), r, hr, rfl⟩
      · obtain ⟨t, ht, r, hr, rfl⟩ := spbit e h
        exact ⟨t, List.mem_append_right _ (hsw_flat ▸ sperm2.mem_iff.mp ht), r, hr, rfl⟩,
    fun e he => by
      rw [List.flatMap_append, List.mem_append] at he; rw [List.map_append]
      rcases he with h | h
      · obtain ⟨t, ht, r, hr, rfl⟩ := ppsupp e h
        exact ⟨t, List.mem_append_left _ (hpw_flat ▸ pperm1.mem_iff.mp ht), r, hr, rfl⟩
      · obtain ⟨t, ht, r, hr, rfl⟩ := spsupp e h
        exact ⟨t, List.mem_append_right _ (hsw_flat ▸ sperm2.mem_iff.mp ht), r, hr, rfl⟩,
    by rw [sbitCashU_append, ppraw, spraw, groupSum_perm b pperm1, hpw_flat,
        groupSum_perm b sperm2, hsw_flat, List.map_append, groupSum_append, Nat.mul_add],
    by rw [sbitCashU_append, pproom, sproom, pperm1.length_eq, hpw_flat, List.length_map,
        sperm2.length_eq, hsw_flat, List.length_map, List.length_append, Nat.mul_add]⟩

private theorem compile_all_colors_supp {b cap N : Nat} (hb : 0 < b)
    (a : UnsignedSuppPlan) (ok : UnsignedSuppTimed cap a)
    (cs : List Nat) (hcs_nd : cs.Nodup)
    (hcs_rng : ∀ c ∈ cs, 0 < c ∧ c < 2 ^ b)
    (ps : List (Pair Nat)) (us : List (Block Nat))
    (hdist_tab : ∀ p ∈ ps, UnsignedSuppReady a (1 + 2 ^ (b * p.dist)) 1 [0, b * p.dist] ∧ 0 < p.dist)
    (hp_in : ∀ p ∈ ps, p.color ∈ cs)
    (hu_in : ∀ u ∈ us, u.color ∈ cs)
    (hnd : ((pairsToBlocks ps ++ us).map Block.pos).Nodup)
    (hplen : ps.length ≤ N) (hulen : us.length ≤ N)
    (hlim : blockSum b (pairsToBlocks ps ++ us) ≤ cap) :
    ∃ (a' : UnsignedSuppPlan) (pkts : List SuppBitPacket),
      UnsignedSuppTimed cap a' ∧ a ⊆ a' ∧
      a'.length ≤ a.length + ps.length + us.length ∧
      pkts.length ≤ cs.length * (2 * (N.log2 + 1) * b) ∧
      SuppBitBin a' pkts ∧
      (pkts.map SuppBitPacket.bit).Nodup ∧
      (pkts.flatMap SuppBitPacket.supp).Nodup ∧
      (∀ e ∈ pkts.map SuppBitPacket.bit,
        ∃ t ∈ (pairsToBlocks ps ++ us).map Block.pos, ∃ r < b, e = b * t + r) ∧
      (∀ e ∈ pkts.flatMap SuppBitPacket.supp,
        ∃ t ∈ (pairsToBlocks ps ++ us).map Block.pos, ∃ r < b, e = b * t + r) ∧
      sbitCashU SuppBitPacket.raw pkts = blockSum b (pairsToBlocks ps ++ us) ∧
      sbitCashU SuppBitPacket.room pkts = blockWeight (pairsToBlocks ps ++ us) := by
  induction cs generalizing a ps us with
  | nil =>
    have hp0 : ps = [] := by
      cases ps with
      | nil => rfl
      | cons p _ => exfalso; exact absurd (hp_in p (List.mem_cons_self ..)) (by simp)
    have hu0 : us = [] := by
      cases us with
      | nil => rfl
      | cons u _ => exfalso; exact absurd (hu_in u (List.mem_cons_self ..)) (by simp)
    subst hp0; subst hu0
    exact ⟨a, [], ok, fun _ h => h, by simp, by simp, by simp [SuppBitBin], by simp,
      by simp, by simp, by simp, by simp [blockSum], by simp [blockWeight]⟩
  | cons c rest ih =>
    have hnd_c := List.nodup_cons.mp hcs_nd
    let p_c := ps.filter (fun p => decide (p.color = c))
    let p_r := ps.filter (fun p => !decide (p.color = c))
    let u_c := us.filter (fun u => decide (u.color = c))
    let u_r := us.filter (fun u => !decide (u.color = c))
    have hp_perm : (p_c ++ p_r).Perm ps := List.filter_append_perm _ ps
    have hu_perm : (u_c ++ u_r).Perm us := List.filter_append_perm _ us
    have hblk_perm : ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).Perm
        (pairsToBlocks ps ++ us) := by
      have hp_b : (pairsToBlocks p_c ++ pairsToBlocks p_r).Perm (pairsToBlocks ps) := by
        rw [← pairsToBlocks_append]; exact perm_flatMap_s Pair.toBlocks hp_perm
      have hmid : (u_c ++ pairsToBlocks p_r).Perm (pairsToBlocks p_r ++ u_c) := List.perm_append_comm
      have hr : ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).Perm
          ((pairsToBlocks p_c ++ pairsToBlocks p_r) ++ (u_c ++ u_r)) := by
        have h1 : ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).Perm
            (pairsToBlocks p_c ++ ((u_c ++ pairsToBlocks p_r) ++ u_r)) := by
          simp only [List.append_assoc]; exact .refl _
        have h2 : (pairsToBlocks p_c ++ ((pairsToBlocks p_r ++ u_c) ++ u_r)).Perm
            ((pairsToBlocks p_c ++ pairsToBlocks p_r) ++ (u_c ++ u_r)) := by
          simp only [List.append_assoc]; exact .refl _
        exact h1.trans (((hmid.append_right u_r).append_left _).trans h2)
      exact hr.trans (hp_b.append hu_perm)
    have hnd_split := (hblk_perm.symm.map Block.pos).nodup hnd
    rw [List.map_append, List.nodup_append] at hnd_split
    have hsum_eq : blockSum b (pairsToBlocks p_c ++ u_c) +
        blockSum b (pairsToBlocks p_r ++ u_r) = blockSum b (pairsToBlocks ps ++ us) := by
      have : blockSum b ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)) =
          blockSum b (pairsToBlocks ps ++ us) := perm_sum_nat (hblk_perm.map _)
      rw [← this]; simp only [blockSum, List.map_append, List.sum_append]
    have hwt_eq : blockWeight (pairsToBlocks p_c ++ u_c) +
        blockWeight (pairsToBlocks p_r ++ u_r) = blockWeight (pairsToBlocks ps ++ us) := by
      have : blockWeight ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)) =
          blockWeight (pairsToBlocks ps ++ us) := perm_sum_nat (hblk_perm.map _)
      rw [← this]; simp only [blockWeight, List.map_append, List.sum_append]
    have hpcol_c : ∀ p ∈ p_c, p.color = c := fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
    have hucol_c : ∀ u ∈ u_c, u.color = c := fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
    have hblk_col_c : ∀ bl ∈ pairsToBlocks p_c ++ u_c, bl.color = c := by
      intro bl hbl
      rcases List.mem_append.mp hbl with h | h
      · obtain ⟨p, hp, hbp⟩ := List.mem_flatMap.mp h
        have hpc := hpcol_c p hp
        unfold Pair.toBlocks at hbp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbp
        rcases hbp with rfl | rfl <;> exact hpc
      · exact hucol_c bl h
    have hsum_c : blockSum b (pairsToBlocks p_c ++ u_c) =
        c * groupSum b ((pairsToBlocks p_c ++ u_c).map Block.pos) := color_block_sum_s c _ hblk_col_c
    have hwt_c : blockWeight (pairsToBlocks p_c ++ u_c) =
        wt c * (pairsToBlocks p_c ++ u_c).length := color_block_weight_s c _ hblk_col_c
    have hp_len_split : p_c.length + p_r.length = ps.length := by
      have := hp_perm.length_eq; rwa [List.length_append] at this
    have hu_len_split : u_c.length + u_r.length = us.length := by
      have := hu_perm.length_eq; rwa [List.length_append] at this
    have hc_rng := hcs_rng c (List.mem_cons_self ..)
    obtain ⟨a1, pkts_c, ok1, sub1, cost1, plen_c, bin_c, nd_c, snd_c, bit_c, supp_c, raw_c, room_c⟩ :=
      compile_one_color_supp (N := N) hb c hc_rng p_c u_c ok
        (fun p hp => hdist_tab p (List.mem_filter.mp hp).1)
        hnd_split.1 (by omega) (by omega) (by rw [← hsum_c]; omega)
    have hbit_c' : ∀ e ∈ pkts_c.map SuppBitPacket.bit,
        ∃ t ∈ (pairsToBlocks p_c ++ u_c).map Block.pos, ∃ r < b, e = b * t + r := by
      intro e he
      obtain ⟨t, ht, r, hr, rfl⟩ := bit_c e he
      exact ⟨t, ht, r, by simpa using ((bitPositions_spec 0 b c hc_rng.2).1 r hr).2, rfl⟩
    have hsupp_c' : ∀ e ∈ pkts_c.flatMap SuppBitPacket.supp,
        ∃ t ∈ (pairsToBlocks p_c ++ u_c).map Block.pos, ∃ r < b, e = b * t + r := by
      intro e he
      obtain ⟨t, ht, r, hr, rfl⟩ := supp_c e he
      exact ⟨t, ht, r, by simpa using ((bitPositions_spec 0 b c hc_rng.2).1 r hr).2, rfl⟩
    have hdist_r : ∀ p ∈ p_r,
        UnsignedSuppReady a1 (1 + 2 ^ (b * p.dist)) 1 [0, b * p.dist] ∧ 0 < p.dist := by
      intro p hp
      have := hdist_tab p (List.mem_filter.mp hp).1
      exact ⟨this.1.mono sub1, this.2⟩
    have hp_r_in : ∀ p ∈ p_r, p.color ∈ rest := by
      intro p hp
      have hm := List.mem_filter.mp hp
      have hne : p.color ≠ c := by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hm.2
      exact (List.mem_cons.mp (hp_in p hm.1)).resolve_left hne
    have hu_r_in : ∀ u ∈ u_r, u.color ∈ rest := by
      intro u hu
      have hm := List.mem_filter.mp hu
      have hne : u.color ≠ c := by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hm.2
      exact (List.mem_cons.mp (hu_in u hm.1)).resolve_left hne
    obtain ⟨a2, pkts_r, ok2, sub2, cost2, plen_r, bin_r, nd_r, snd_r, bit_r, supp_r, raw_r, room_r⟩ :=
      ih a1 ok1 hnd_c.2 (fun x hx => hcs_rng x (List.mem_cons_of_mem _ hx))
        p_r u_r hdist_r hp_r_in hu_r_in hnd_split.2.1 (by omega) (by omega) (by omega)
    have hdis_bit : ∀ e1 ∈ pkts_c.map SuppBitPacket.bit,
        ∀ e2 ∈ pkts_r.map SuppBitPacket.bit, e1 ≠ e2 := by
      intro e1 h1 e2 h2 heq
      obtain ⟨t1, ht1, r1, hr1, rfl⟩ := hbit_c' e1 h1
      obtain ⟨t2, ht2, r2, hr2, rfl⟩ := bit_r e2 h2
      have hteq : t1 = t2 := by
        have hd1 := mul_add_div_s hb hr1 (x := t1)
        have hd2 := mul_add_div_s hb hr2 (x := t2)
        rw [← hd1, ← hd2, heq]
      exact hnd_split.2.2 t1 ht1 t2 ht2 hteq
    have hdis_supp : ∀ e1 ∈ pkts_c.flatMap SuppBitPacket.supp,
        ∀ e2 ∈ pkts_r.flatMap SuppBitPacket.supp, e1 ≠ e2 := by
      intro e1 h1 e2 h2 heq
      obtain ⟨t1, ht1, r1, hr1, rfl⟩ := hsupp_c' e1 h1
      obtain ⟨t2, ht2, r2, hr2, rfl⟩ := supp_r e2 h2
      have hteq : t1 = t2 := by
        have hd1 := mul_add_div_s hb hr1 (x := t1)
        have hd2 := mul_add_div_s hb hr2 (x := t2)
        rw [← hd1, ← hd2, heq]
      exact hnd_split.2.2 t1 ht1 t2 ht2 hteq
    have hlift_pos : ∀ {t : Nat},
        t ∈ (pairsToBlocks p_c ++ u_c).map Block.pos ∨ t ∈ (pairsToBlocks p_r ++ u_r).map Block.pos →
        t ∈ (pairsToBlocks ps ++ us).map Block.pos := by
      intro t ht
      have hmem : t ∈ ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).map Block.pos := by
        rw [List.map_append]; exact List.mem_append.mpr ht
      exact (hblk_perm.map Block.pos).mem_iff.mp hmem
    refine ⟨a2, pkts_c ++ pkts_r, ok2, fun _ h => sub2 (sub1 h), by omega,
      by rw [List.length_append, List.length_cons, Nat.succ_mul]; omega,
      fun p hp => (List.mem_append.mp hp).elim (fun h => (bin_c p h).mono sub2) (bin_r p),
      by rw [List.map_append, List.nodup_append]; exact ⟨nd_c, nd_r, hdis_bit⟩,
      by rw [List.flatMap_append, List.nodup_append]; exact ⟨snd_c, snd_r, hdis_supp⟩,
      fun e he => by
        rw [List.map_append, List.mem_append] at he
        rcases he with h | h
        · obtain ⟨t, ht, r, hr, rfl⟩ := hbit_c' e h; exact ⟨t, hlift_pos (Or.inl ht), r, hr, rfl⟩
        · obtain ⟨t, ht, r, hr, rfl⟩ := bit_r e h; exact ⟨t, hlift_pos (Or.inr ht), r, hr, rfl⟩,
      fun e he => by
        rw [List.flatMap_append, List.mem_append] at he
        rcases he with h | h
        · obtain ⟨t, ht, r, hr, rfl⟩ := hsupp_c' e h; exact ⟨t, hlift_pos (Or.inl ht), r, hr, rfl⟩
        · obtain ⟨t, ht, r, hr, rfl⟩ := supp_r e h; exact ⟨t, hlift_pos (Or.inr ht), r, hr, rfl⟩,
      by rw [sbitCashU_append, raw_c, raw_r, ← hsum_c, hsum_eq],
      by rw [sbitCashU_append, room_c, room_r, ← hwt_c, hwt_eq]⟩

/-- Unsigned per-gate disjoint-support construction for every positive odd `x < 2^w`. -/
theorem exact_unsigned_supp_odd {x w b D : Nat} (odd : x % 2 = 1) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let N := ceilQuot w b
    ∃ (a : UnsignedSuppPlan) (supp : List Nat) (p u : Nat),
      UnsignedSuppAtMost x (rank (wt x)) a supp ∧
      2 * p + u ≤ N ∧
      u ≤ (2 ^ b - 1) * ceilQuot N D ∧
      a.length ≤ D + p + u + 2 * (2 ^ b - 1) * b * (N.log2 + 1) := by
  let N := ceilQuot w b
  have hslots : x < 2 ^ (b * N) := by
    have hcov := cover_ceil hb w
    rw [Nat.mul_comm] at hcov
    exact Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hcov)
  obtain ⟨hbrng, hbnd, hblen, hbsum, hbwt⟩ := extractBlocks_spec b 0 N x hslots
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.one_mul] at hbrng hbsum
  let blocks := extractBlocks b 0 N x
  let res := pairAll D (ceilQuot N D) blocks
  let ps := res.1
  let us := res.2
  let cs := dedupS (blocks.map Block.color)
  have hcs_spec := dedupS_spec (blocks.map Block.color)
  have hcs_rng : ∀ c ∈ cs, 0 < c ∧ c < 2 ^ b := by
    intro c hc
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp ((hcs_spec.2 c).mp hc)
    exact ⟨(hbrng bl hbl).2.2.1, (hbrng bl hbl).2.2.2⟩
  have hcs_len : cs.length ≤ 2 ^ b - 1 := unsigned_colors_le_s cs hcs_spec.1 hcs_rng
  have hpair : GlobalPairing D (2 ^ b - 1) blocks ps us (ceilQuot N D) := by
    apply pairAll_ceil blocks hD _ hbnd
    · intro l hlnd hlsub
      have hsub_rng : ∀ c ∈ l.map Block.color, 0 < c ∧ c < 2 ^ b := by
        intro c hc
        obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp hc
        exact ⟨(hbrng bl (hlsub hbl)).2.2.1, (hbrng bl (hlsub hbl)).2.2.2⟩
      simpa using unsigned_colors_le_s (l.map Block.color) hlnd hsub_rng
    · intro bl hbl; exact (hbrng bl hbl).2.1
  let ds := dedupS (ps.map Pair.dist)
  have hds_spec := dedupS_spec (ps.map Pair.dist)
  have hds_rng : ∀ d ∈ ds, 0 < d ∧ d < D := by
    intro d hd
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ((hds_spec.2 d).mp hd)
    exact hpair.distBound pr hpr
  have hds_len : ds.length ≤ D - 1 := dist_list_le_s hds_spec.1 hds_rng
  have hds_lim : ∀ d ∈ ds, 1 + 2 ^ (b * d) ≤ x := by
    intro d hd
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ((hds_spec.2 d).mp hd)
    have hmem_lo : (⟨pr.lo, pr.color⟩ : Block Nat) ∈ blocks :=
      hpair.perm.mem_iff.mp (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_self ..⟩))
    have hmem_hi : (⟨pr.lo + pr.dist, pr.color⟩ : Block Nat) ∈ blocks :=
      hpair.perm.mem_iff.mp (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
    have hne_lo_hi : pr.lo ≠ pr.lo + pr.dist := by have := (hpair.distBound pr hpr).1; omega
    have hsum_pair : 2 ^ (b * pr.lo) * pr.color + 2 ^ (b * (pr.lo + pr.dist)) * pr.color ≤ x := by
      rw [← hbsum]
      obtain ⟨l1, l2, hl⟩ := List.mem_iff_append.mp hmem_lo
      have hmem_hi' : (⟨pr.lo + pr.dist, pr.color⟩ : Block Nat) ∈ l1 ++ l2 := by
        rw [hl, List.mem_append, List.mem_cons] at hmem_hi
        rcases hmem_hi with h | h | h
        · exact List.mem_append_left _ h
        · exfalso; have := congrArg Block.pos h; dsimp at this; omega
        · exact List.mem_append_right _ h
      obtain ⟨m1, m2, hm⟩ := List.mem_iff_append.mp hmem_hi'
      have p1 : (l1 ++ ⟨pr.lo, pr.color⟩ :: l2).Perm (⟨pr.lo, pr.color⟩ :: (l1 ++ l2)) :=
        List.perm_middle
      rw [← hl] at p1; rw [hm] at p1
      have hprest := p1.trans (List.perm_middle.cons _)
      have := perm_sum_nat (hprest.map (fun bl : Block Nat => 2 ^ (b * bl.pos) * bl.color))
      unfold blockSum; rw [this]; simp only [List.map_cons, List.sum_cons]; omega
    have hfac : 2 ^ (b * pr.lo) * pr.color * (1 + 2 ^ (b * pr.dist)) =
        2 ^ (b * pr.lo) * pr.color + 2 ^ (b * (pr.lo + pr.dist)) * pr.color := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add b pr.lo pr.dist, Nat.pow_add]
      have : 2 ^ (b * pr.lo) * pr.color * 2 ^ (b * pr.dist) =
          2 ^ (b * pr.lo) * 2 ^ (b * pr.dist) * pr.color := by ac_rfl
      omega
    have hpos_fac : 0 < 2 ^ (b * pr.lo) * pr.color :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (hbrng _ hmem_lo).2.2.1
    have hle : 1 + 2 ^ (b * pr.dist) ≤ 2 ^ (b * pr.lo) * pr.color * (1 + 2 ^ (b * pr.dist)) :=
      Nat.le_mul_of_pos_left _ hpos_fac
    omega
  obtain ⟨a0, ok0, len0, tab0⟩ := buildDistTableSupp ds
    (fun d hd => (hds_rng d hd).1) hds_lim hb
  have hdist_tab : ∀ pr ∈ ps,
      UnsignedSuppReady a0 (1 + 2 ^ (b * pr.dist)) 1 [0, b * pr.dist] ∧ 0 < pr.dist := by
    intro pr hpr
    have hm : pr.dist ∈ ds := (hds_spec.2 pr.dist).mpr (List.mem_map_of_mem hpr)
    exact ⟨tab0 pr.dist hm, (hds_rng pr.dist hm).1⟩
  have hp_in : ∀ pr ∈ ps, pr.color ∈ cs := by
    intro pr hpr
    have hmem : (⟨pr.lo, pr.color⟩ : Block Nat) ∈ blocks :=
      hpair.perm.mem_iff.mp (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_self ..⟩))
    exact (hcs_spec.2 pr.color).mpr (List.mem_map_of_mem hmem)
  have hu_in : ∀ bl ∈ us, bl.color ∈ cs := by
    intro bl hbl
    exact (hcs_spec.2 bl.color).mpr (List.mem_map_of_mem (hpair.perm.mem_iff.mp (List.mem_append_right _ hbl)))
  have hsum_all : blockSum b (pairsToBlocks ps ++ us) = x := by
    rw [← hbsum]; exact perm_sum_nat (hpair.perm.map _)
  have hwt_all : blockWeight (pairsToBlocks ps ++ us) = wt x := by
    rw [← hbwt]; exact perm_sum_nat (hpair.perm.map _)
  have hcnt : 2 * ps.length + us.length ≤ N := by rw [hpair.countEq]; exact hblen
  obtain ⟨a1, pkts, ok1, _, cost1, plen1, bin1, nd1, snd1, _, _, raw1, room1⟩ :=
    compile_all_colors_supp (N := N) hb a0 ok0 cs hcs_spec.1 hcs_rng ps us hdist_tab hp_in hu_in
      hpair.posNodup (by omega) (by omega) (by rw [hsum_all]; exact Nat.le_refl _)
  rw [hsum_all] at raw1; rw [hwt_all] at room1
  obtain ⟨a2, suppOut, ok2, ready2, _, cost2⟩ :=
    finish_supp_bits ok1 bin1 nd1 snd1 (by rw [raw1]; exact Nat.le_refl _)
      (by rw [raw1]; exact odd) (by rw [room1]; exact rank_spec (wt x))
  rw [raw1] at ready2
  obtain ⟨phys, trim_le⟩ := unsignedSuppTrim ok2 ready2
  have hplen_bound : pkts.length ≤ 2 * (2 ^ b - 1) * b * (N.log2 + 1) := by
    have h1 := Nat.mul_le_mul_right (2 * (N.log2 + 1) * b) hcs_len
    have h2 : (2 ^ b - 1) * (2 * (N.log2 + 1) * b) = 2 * (2 ^ b - 1) * b * (N.log2 + 1) := by ac_rfl
    omega
  refine ⟨unsignedSuppClip (rank (wt x)) a2, suppOut, ps.length, us.length, phys, hcnt,
    hpair.singletonsBound, ?_⟩
  change (unsignedSuppClip (rank (wt x)) a2).length ≤
    D + ps.length + us.length + 2 * (2 ^ b - 1) * b * (N.log2 + 1)
  omega

/-- Unsigned per-gate disjoint-support construction for ALL `0 < x < 2^w` (odd or even). -/
theorem exact_unsigned_supp_all {x w b D : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let N := ceilQuot w b
    ∃ (a : UnsignedSuppPlan) (t : Nat) (supp : List Nat) (p u : Nat),
      UnsignedSuppOutput x (rank (wt x)) a t supp ∧
      2 * p + u ≤ N ∧
      u ≤ (2 ^ b - 1) * ceilQuot N D ∧
      a.length ≤ D + p + u + 2 * (2 ^ b - 1) * b * (N.log2 + 1) := by
  dsimp only
  let t := oddExp x
  let xOdd := oddPart x
  obtain ⟨a, suppOdd, p, u, hphys, hpu, hu, hlen⟩ :=
    exact_unsigned_supp_odd (oddPart_odd hx) (oddPart_lt_pow hw) hb hD
  have hwt : wt xOdd = wt x := wt_oddPart x
  rw [hwt] at hphys
  exact ⟨a, t, shiftBits t suppOdd, p, u, ⟨xOdd, suppOdd, oddDecomp_eq x, rfl, hphys⟩,
    hpu, hu, hlen⟩

/-- Unsigned per-gate disjoint-support asymptotic-threshold theorem for ALL `0 < x < 2^w`. -/
theorem exact_unsigned_supp_asymp {x w : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hL_big : 256 ≤ w.log2) :
    let L := w.log2
    let h := rank L
    ∃ (a : UnsignedSuppPlan) (t : Nat) (supp : List Nat),
      UnsignedSuppOutput x (rank (wt x)) a t supp ∧
      2 * (L * L) * a.length ≤ L * w + 24 * w * h := by
  dsimp only
  let L := w.log2
  let h := rank L
  let b := L - 4 * h
  let D := w / (L * L)
  have h8h : 8 * h ≤ L := eight_mul_rank_le L hL_big
  have hb_pos : 0 < b := by
    change 256 ≤ L at hL_big
    omega
  have hD_pos : 0 < D := by
    have hL_pow : 2 ^ L ≤ w := Nat.log2_self_le (by intro hz; rw [hz] at hL_big; simp at hL_big)
    have hL2 : L * L ≤ 2 ^ L := by
      have hr : L ≤ 2 ^ h := rank_spec L
      have h2 : L * L ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul hr hr
      rw [← Nat.pow_add] at h2
      exact Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.div_pos (Nat.le_trans hL2 hL_pow) (Nat.mul_pos (by omega) (by omega))
  obtain ⟨a, t, supp, p, u, hphys, hpu, hu, hlen⟩ :=
    exact_unsigned_supp_all hx hw hb_pos hD_pos
  have hu' : u ≤ 2 * 2 ^ b * ceilQuot (ceilQuot w b) D :=
    Nat.le_trans hu (Nat.mul_le_mul_right _ (by omega : 2 ^ b - 1 ≤ 2 * 2 ^ b))
  have hbound := exact_transpose_cost_bound (W := w) (K := 2) (p := p) (u := u)
    hL_big (by decide) hpu hu'
  have hlen' : a.length ≤ D + p + u + 2 * 2 ^ b * b * ((ceilQuot w b).log2 + 1) := by
    have hmul : 2 * (2 ^ b - 1) * b * ((ceilQuot w b).log2 + 1) ≤
        2 * 2 ^ b * b * ((ceilQuot w b).log2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)))
    omega
  exact ⟨a, t, supp, hphys, Nat.le_trans (Nat.mul_le_mul_left _ hlen') hbound⟩

/-! ## 3. Signed positioned supports, gate orientation, and refined disjoint-support plan -/

/-- Flip the sign bit of every digit in a signed support list when `neg = true`. -/
def flipNAF (neg : Bool) (l : List SDigit) : List SDigit :=
  l.map (fun t => (t.1, xor neg t.2))

theorem evalNAF_flip (neg : Bool) (l : List SDigit) :
    evalNAF (flipNAF neg l) = Shift.Depth.signed neg (evalNAF l) := by
  induction l with
  | nil => cases neg <;> simp [flipNAF, Shift.Depth.signed]
  | cons t rest ih =>
    simp only [flipNAF, List.map_cons, evalNAF_cons]
    change sdigitVal (t.1, xor neg t.2) + evalNAF (flipNAF neg rest) =
      Shift.Depth.signed neg (sdigitVal t + evalNAF rest)
    rw [ih]
    cases t with
    | mk p b =>
      cases neg <;> cases b <;> simp [sdigitVal, Shift.Depth.signed] <;> omega

theorem flipNAF_map_fst (neg : Bool) (l : List SDigit) :
    (flipNAF neg l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [flipNAF, List.map_cons]
    exact congrArg (List.cons t.1) ih

theorem flipNAF_false (l : List SDigit) : flipNAF false l = l := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    change (t.1, xor false t.2) :: flipNAF false rest = t :: rest
    rw [ih]
    cases t with | mk _ b => cases b <;> rfl

theorem flipNAF_flipNAF (b1 b2 : Bool) (l : List SDigit) :
    flipNAF b1 (flipNAF b2 l) = flipNAF (xor b1 b2) l := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [flipNAF, List.map_cons]
    change (t.1, xor b1 (xor b2 t.2)) :: flipNAF b1 (flipNAF b2 rest) =
      (t.1, xor (xor b1 b2) t.2) :: flipNAF (xor b1 b2) rest
    rw [ih]
    cases b1 <;> cases b2 <;> cases t.2 <;> rfl

theorem flipNAF_shiftNAF (neg : Bool) (k : Nat) (l : List SDigit) :
    flipNAF neg (shiftNAF k l) = shiftNAF k (flipNAF neg l) := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [flipNAF, shiftNAF, List.map_cons]
    exact congrArg (List.cons (t.1 + k, xor neg t.2)) ih

theorem flipNAF_append (neg : Bool) (l r : List SDigit) :
    flipNAF neg (l ++ r) = flipNAF neg l ++ flipNAF neg r := by
  simp [flipNAF]

theorem shiftNAF_zero (l : List SDigit) : shiftNAF 0 l = l := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [shiftNAF, List.map_cons, Nat.add_zero]
    exact congrArg (List.cons t) ih

theorem shiftNAF_append (k : Nat) (l r : List SDigit) :
    shiftNAF k (l ++ r) = shiftNAF k l ++ shiftNAF k r := by
  simp [shiftNAF]

theorem shiftNAF_shiftNAF (k m : Nat) (l : List SDigit) :
    shiftNAF k (shiftNAF m l) = shiftNAF (m + k) l := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [shiftNAF, List.map_cons]
    change (t.1 + m + k, t.2) :: shiftNAF k (shiftNAF m rest) =
      (t.1 + (m + k), t.2) :: shiftNAF (m + k) rest
    rw [ih, Nat.add_assoc]

theorem shiftNAF_map_fst (k : Nat) (l : List SDigit) :
    (shiftNAF k l).map Prod.fst = shiftBits k (l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [shiftNAF, shiftBits, List.map_cons]
    exact congrArg (List.cons (t.1 + k)) ih

/-- Orientation sign placed on `g.low` so the gate's combined support evaluates to `+g.val`. -/
def SignedGate.orientLo (g : SignedGate) : Bool :=
  g.sub && decide (g.low < 2 ^ g.shift * g.high)

/-- Orientation sign placed on `2^g.shift * g.high` so the combined support evaluates to `+g.val`. -/
def SignedGate.orientHi (g : SignedGate) : Bool :=
  g.sub && decide (2 ^ g.shift * g.high ≤ g.low)

theorem SignedGate.eval_orient (g : SignedGate) :
    Shift.Depth.signed g.orientLo (g.low : Int) +
    Shift.Depth.signed g.orientHi ((2 : Int) ^ g.shift * (g.high : Int)) = (g.val : Int) := by
  unfold SignedGate.orientLo SignedGate.orientHi SignedGate.val
  have hpow : ((2 ^ g.shift * g.high : Nat) : Int) = (2 : Int) ^ g.shift * (g.high : Int) := by
    push_cast; rfl
  cases g.sub
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, Shift.Depth.signed]
    push_cast; omega
  · by_cases hle : 2 ^ g.shift * g.high ≤ g.low
    · have hnotlt : ¬ g.low < 2 ^ g.shift * g.high := by omega
      simp only [Bool.true_and, hle, hnotlt, decide_true, decide_false, ite_true,
        Bool.false_eq_true, ite_false, Shift.Depth.signed]
      rw [Int.ofNat_sub hle, hpow]
      omega
    · have hlt : g.low < 2 ^ g.shift * g.high := by omega
      simp only [Bool.true_and, hle, hlt, decide_true, decide_false, ite_true,
        Bool.false_eq_true, ite_false, Shift.Depth.signed]
      rw [Int.ofNat_sub (Nat.le_of_lt hlt), hpow]
      omega

theorem SignedGate.xor_outNeg_orient (g : SignedGate) (sLo sHi : Bool)
    (halign : g.sub = false → sLo = sHi) (hdiff : g.sub = true → sLo ≠ sHi) :
    xor (g.outNeg sLo sHi) g.orientLo = sLo ∧
    xor (g.outNeg sLo sHi) g.orientHi = sHi := by
  unfold SignedGate.outNeg SignedGate.orientLo SignedGate.orientHi
  cases hsub : g.sub
  · have he := halign hsub
    subst he
    cases sLo <;> simp
  · have hd := hdiff hsub
    by_cases hle : 2 ^ g.shift * g.high ≤ g.low
    · have hnotlt : ¬ g.low < 2 ^ g.shift * g.high := by omega
      cases sLo <;> cases sHi <;> simp [hle, hnotlt] at hd ⊢
    · have hlt : g.low < 2 ^ g.shift * g.high := by omega
      cases sLo <;> cases sHi <;> simp [hle, hlt] at hd ⊢

/-- A timed signed gate annotated with its wire's positioned signed support. -/
structure SignedSuppRow where
  gate : SignedGate
  depth : Nat
  supp : List SDigit
deriving Repr, DecidableEq

abbrev SignedSuppPlan := List SignedSuppRow

/-- Forget support annotations, recovering the exact `SignedPlan`. -/
def forgetSignedSupp (a : SignedSuppPlan) : SignedPlan :=
  a.map (fun r => (r.gate, r.depth))

@[simp] theorem forgetSignedSupp_length (a : SignedSuppPlan) :
    (forgetSignedSupp a).length = a.length := by
  simp [forgetSignedSupp]

def SignedSuppReady (a : SignedSuppPlan) (u d : Nat) (supp : List SDigit) : Prop :=
  u % 2 = 1 ∧ ((u = 1 ∧ supp = [(0, false)]) ∨
    ∃ row ∈ a, row.gate.val = u ∧ row.depth ≤ d ∧ row.supp = supp)

/-- Inductive validity of a signed support-annotated plan: at every gate,
the aligned low and high supports have pairwise disjoint exponent positions,
and the output support is their oriented disjoint union evaluating to `+g.val`. -/
inductive SignedSuppTimed (cap : Nat) : SignedSuppPlan → Prop where
  | empty : SignedSuppTimed cap []
  | step {a : SignedSuppPlan} {g : SignedGate} {d : Nat} {suppLo suppHi : List SDigit}
      (h : SignedSuppTimed cap a)
      (lo : SignedSuppReady a g.low d suppLo)
      (hi : SignedSuppReady a g.high d suppHi)
      (pos : 0 < g.shift)
      (boundVal : g.val < cap)
      (boundLow : g.low < cap)
      (boundShift : 2 ^ g.shift * g.high < cap)
      (disjoint : ∀ e ∈ suppLo.map Prod.fst, e ∉ (shiftNAF g.shift suppHi).map Prod.fst) :
      SignedSuppTimed cap
        (⟨g, d + 1, flipNAF g.orientLo suppLo ++ shiftNAF g.shift (flipNAF g.orientHi suppHi)⟩ :: a)

theorem SignedSuppReady.unit (a : SignedSuppPlan) (d : Nat) :
    SignedSuppReady a 1 d [(0, false)] := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem SignedSuppReady.mono {a c : SignedSuppPlan} {u d : Nat} {supp : List SDigit}
    (h : SignedSuppReady a u d supp) (sub : a ⊆ c) : SignedSuppReady c u d supp := by
  rcases h with ⟨odd, h1 | ⟨r, hr, ev, le, hs⟩⟩
  · exact ⟨odd, Or.inl h1⟩
  · exact ⟨odd, Or.inr ⟨r, sub hr, ev, le, hs⟩⟩

theorem SignedSuppReady.later {a : SignedSuppPlan} {u d e : Nat} {supp : List SDigit}
    (h : SignedSuppReady a u d supp) (de : d ≤ e) : SignedSuppReady a u e supp := by
  rcases h with ⟨odd, h1 | ⟨r, hr, ev, le, hs⟩⟩
  · exact ⟨odd, Or.inl h1⟩
  · exact ⟨odd, Or.inr ⟨r, hr, ev, Nat.le_trans le de, hs⟩⟩

theorem SignedSuppReady.head {a : SignedSuppPlan} {g : SignedGate} {d : Nat}
    {supp : List SDigit} (ho : g.val % 2 = 1) :
    SignedSuppReady (⟨g, d, supp⟩ :: a) g.val d supp :=
  ⟨ho, Or.inr ⟨⟨g, d, supp⟩, List.mem_cons_self .., rfl, Nat.le_refl _, rfl⟩⟩

theorem SignedSuppReady.forget {a : SignedSuppPlan} {u d : Nat} {supp : List SDigit}
    (h : SignedSuppReady a u d supp) : SignedReady (forgetSignedSupp a) u d := by
  rcases h with ⟨odd, ⟨rfl, _⟩ | ⟨r, hr, ev, le, _⟩⟩
  · exact ⟨odd, Or.inl rfl⟩
  · exact ⟨odd, Or.inr ⟨(r.gate, r.depth), List.mem_map_of_mem hr, ev, le⟩⟩

theorem SignedSuppTimed.forget {cap : Nat} {a : SignedSuppPlan}
    (h : SignedSuppTimed cap a) : SignedTimed cap (forgetSignedSupp a) := by
  induction h with
  | empty => exact .empty
  | step _ lo hi pos bv bl bs _ ih =>
    exact .step ih lo.forget hi.forget pos bv bl bs

/-- Soundness of signed support annotations: every ready wire's support has
distinct exponent positions (no overlap/cancellation), preserves exponent `0`,
and evaluates to the wire's exact positive odd magnitude `+(u : Int)`. -/
theorem SignedSuppTimed.sound {cap : Nat} {a : SignedSuppPlan}
    (ok : SignedSuppTimed cap a) {u d : Nat} {supp : List SDigit}
    (r : SignedSuppReady a u d supp) :
    (supp.map Prod.fst).Nodup ∧ 0 ∈ supp.map Prod.fst ∧ evalNAF supp = (u : Int) := by
  induction ok generalizing u d supp with
  | empty =>
    rcases r.2 with ⟨rfl, rfl⟩ | ⟨_, h, _⟩
    · exact ⟨by simp, by simp, by simp [sdigitVal, Shift.Depth.signed]⟩
    · cases h
  | @step a g m suppLo suppHi _ lo hi pos _ _ _ dis ih =>
    rcases r.2 with ⟨rfl, rfl⟩ | ⟨row, mem, ev, le, hs⟩
    · exact ⟨by simp, by simp, by simp [sdigitVal, Shift.Depth.signed]⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · have ⟨ndLo, zLo, evLo⟩ := ih lo
      have ⟨ndHi, _, evHi⟩ := ih hi
      subst hs
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_append, List.nodup_append, flipNAF_map_fst,
          shiftNAF_map_fst, flipNAF_map_fst, ← shiftNAF_map_fst]
        refine ⟨ndLo, ?_, fun x hx y hy heq => dis x hx (heq ▸ hy)⟩
        rw [shiftNAF_map_fst]; exact shiftBits_nodup g.shift ndHi
      · rw [List.map_append, flipNAF_map_fst]
        exact List.mem_append_left _ zLo
      · rw [evalNAF_append, evalNAF_flip, evalNAF_shift, evalNAF_flip, evLo, evHi, ← ev]
        have hcom : (2 : Int) ^ g.shift * Shift.Depth.signed g.orientHi (g.high : Int) =
            Shift.Depth.signed g.orientHi ((2 : Int) ^ g.shift * (g.high : Int)) := by
          cases g.orientHi <;> simp [Shift.Depth.signed, Int.mul_neg]
        rw [hcom]
        exact g.eval_orient
    · exact ih ⟨r.1, Or.inr ⟨row, tail, ev, le, hs⟩⟩

/-- Explicit per-gate disjoint aligned support readout for every gate in a signed plan. -/
theorem SignedSuppTimed.all_gates_disjoint {cap : Nat} {a : SignedSuppPlan}
    (ok : SignedSuppTimed cap a) :
    ∀ row ∈ a, ∃ suppLo suppHi : List SDigit,
      (suppLo.map Prod.fst).Nodup ∧ (suppHi.map Prod.fst).Nodup ∧
      evalNAF suppLo = (row.gate.low : Int) ∧
      evalNAF suppHi = (row.gate.high : Int) ∧
      (∀ e ∈ suppLo.map Prod.fst, e ∉ (shiftNAF row.gate.shift suppHi).map Prod.fst) ∧
      row.supp = flipNAF row.gate.orientLo suppLo ++
        shiftNAF row.gate.shift (flipNAF row.gate.orientHi suppHi) := by
  induction ok with
  | empty => simp
  | @step a g m suppLo suppHi okPrev lo hi _ _ _ _ dis ih =>
    intro row hrow
    rcases List.mem_cons.mp hrow with rfl | tail
    · have ⟨ndLo, _, evLo⟩ := okPrev.sound lo
      have ⟨ndHi, _, evHi⟩ := okPrev.sound hi
      exact ⟨suppLo, suppHi, ndLo, ndHi, evLo, evHi, dis, rfl⟩
    · exact ih row tail

def signedSuppClip (d : Nat) (a : SignedSuppPlan) : SignedSuppPlan :=
  a.filter (fun r => decide (r.depth ≤ d))

theorem forgetSignedSupp_clip (d : Nat) (a : SignedSuppPlan) :
    forgetSignedSupp (signedSuppClip d a) = signedClip d (forgetSignedSupp a) := by
  induction a with
  | nil => rfl
  | cons r rest ih =>
    simp only [forgetSignedSupp, signedSuppClip, signedClip, List.filter_cons, List.map_cons]
    by_cases h : r.depth ≤ d
    · simp only [h, decide_true]
      exact congrArg _ ih
    · simp only [h, decide_false]
      exact ih

theorem SignedSuppReady.clip {a : SignedSuppPlan} {u d t : Nat} {supp : List SDigit}
    (h : SignedSuppReady a u d supp) (ht : d ≤ t) :
    SignedSuppReady (signedSuppClip t a) u d supp := by
  rcases h with ⟨odd, h1 | ⟨r, hr, ev, le, hs⟩⟩
  · exact ⟨odd, Or.inl h1⟩
  · exact ⟨odd, Or.inr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true (Nat.le_trans le ht)⟩,
      ev, le, hs⟩⟩

theorem SignedSuppTimed.clip {cap : Nat} {a : SignedSuppPlan}
    (ok : SignedSuppTimed cap a) (t : Nat) :
    SignedSuppTimed cap (signedSuppClip t a) := by
  induction ok with
  | empty => exact .empty
  | @step a g d suppLo suppHi _ lo hi pos bv bl bs dis ih =>
    by_cases ht : d + 1 ≤ t
    · have dt : d ≤ t := by omega
      simpa [signedSuppClip, ht] using
        SignedSuppTimed.step ih (lo.clip dt) (hi.clip dt) pos bv bl bs dis
    · simpa [signedSuppClip, ht] using ih

def SignedSuppAtMost (cap D x : Nat) (a : SignedSuppPlan) (supp : List SDigit) : Prop :=
  SignedSuppTimed cap a ∧ SignedSuppReady a x D supp ∧ ∀ row ∈ a, row.depth ≤ D

theorem SignedSuppAtMost.forget {cap D x : Nat} {a : SignedSuppPlan} {supp : List SDigit}
    (h : SignedSuppAtMost cap D x a supp) : SignedAtMost cap D x (forgetSignedSupp a) :=
  ⟨h.1.forget, h.2.1.forget, fun r hr => by
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    exact h.2.2 row hrow⟩

theorem signedSuppTrim {cap d x : Nat} {a : SignedSuppPlan} {supp : List SDigit}
    (ok : SignedSuppTimed cap a) (h : SignedSuppReady a x d supp) :
    SignedSuppAtMost cap d x (signedSuppClip d a) supp ∧
      (signedSuppClip d a).length ≤ a.length :=
  ⟨⟨ok.clip d, h.clip (Nat.le_refl d), fun _ hr =>
      of_decide_eq_true (List.mem_filter.mp hr).2⟩,
    List.length_filter_le _ _⟩

/-- Arbitrary positive target `x = 2^t * u` with free final output shift `2^t`,
exact output support `supp = shiftNAF t suppOdd`, and per-gate disjoint aligned supports. -/
def SignedSuppOutput (cap D x : Nat) (a : SignedSuppPlan) (t : Nat) (supp : List SDigit) : Prop :=
  ∃ (u : Nat) (suppOdd : List SDigit),
    x = 2 ^ t * u ∧ supp = shiftNAF t suppOdd ∧ SignedSuppAtMost cap D u a suppOdd

theorem SignedSuppOutput.forget {cap D x t : Nat} {a : SignedSuppPlan} {supp : List SDigit}
    (h : SignedSuppOutput cap D x a t supp) :
    SignedOutput cap D x (forgetSignedSupp a) t := by
  obtain ⟨u, _, hx, _, hat⟩ := h
  exact ⟨u, hx, hat.forget⟩

theorem SignedSuppOutput.eval {cap D x t : Nat} {a : SignedSuppPlan} {supp : List SDigit}
    (h : SignedSuppOutput cap D x a t supp) :
    (supp.map Prod.fst).Nodup ∧ evalNAF supp = (x : Int) := by
  obtain ⟨u, suppOdd, hx, rfl, hat⟩ := h
  have ⟨nd, _, ev⟩ := hat.1.sound hat.2.1
  refine ⟨by rw [shiftNAF_map_fst]; exact shiftBits_nodup t nd, ?_⟩
  rw [evalNAF_shift, ev]
  exact_mod_cast hx.symm

theorem SignedSuppOutput.to_signedDyadic {cap D x t : Nat} {a : SignedSuppPlan}
    {supp : List SDigit} (h : SignedSuppOutput cap D x a t supp) :
    SignedDyadicCircuit D (DyadicInt.ofNat x) :=
  h.forget.to_signedDyadic

/-! ## 4. Embedding positive `UnsignedSuppPlan` into `SignedSuppPlan` -/

def embedSuppPlan (a : UnsignedSuppPlan) : SignedSuppPlan :=
  a.map (fun r => ⟨⟨r.gate.low, r.gate.high, r.gate.shift, false⟩, r.depth,
    r.supp.map (fun e => (e, false))⟩)

@[simp] theorem embedSuppPlan_length (a : UnsignedSuppPlan) :
    (embedSuppPlan a).length = a.length := by
  simp [embedSuppPlan]

theorem embed_supp_ready {a : UnsignedSuppPlan} {u d : Nat} {supp : List Nat}
    (h : UnsignedSuppReady a u d supp) :
    SignedSuppReady (embedSuppPlan a) u d (supp.map (fun e => (e, false))) := by
  rcases h with ⟨odd, ⟨rfl, rfl⟩ | ⟨r, hr, ev, le, hs⟩⟩
  · exact ⟨odd, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨odd, Or.inr ⟨⟨⟨r.gate.low, r.gate.high, r.gate.shift, false⟩, r.depth,
      r.supp.map (fun e => (e, false))⟩, List.mem_map_of_mem hr, ?_, le, ?_⟩⟩
    · dsimp [SignedGate.val, Gate.val] at ev ⊢; exact ev
    · rw [hs]

theorem embed_supp_timed {x cap : Nat} {a : UnsignedSuppPlan}
    (ok : UnsignedSuppTimed x a) (hx : x < cap) :
    SignedSuppTimed cap (embedSuppPlan a) := by
  induction ok with
  | empty => exact .empty
  | @step a g d suppLo suppHi _ lo hi pos bd dis ih =>
    have hlow_le : g.low ≤ x := Nat.le_trans (Nat.le_add_right _ _) bd
    have hsh_le : 2 ^ g.shift * g.high ≤ x := Nat.le_trans (Nat.le_add_left _ _) bd
    let sg : SignedGate := ⟨g.low, g.high, g.shift, false⟩
    have hdis' : ∀ e ∈ (suppLo.map (fun e => (e, false))).map Prod.fst,
        e ∉ (shiftNAF sg.shift (suppHi.map (fun e => (e, false)))).map Prod.fst := by
      have h1 : (suppLo.map (fun e => (e, false))).map Prod.fst = suppLo := by
        rw [List.map_map]
        have hid : (Prod.fst ∘ fun e : Nat => (e, false)) = id := rfl
        rw [hid, List.map_id]
      have h2 : (shiftNAF sg.shift (suppHi.map (fun e => (e, false)))).map Prod.fst =
          shiftBits g.shift suppHi := by
        rw [shiftNAF_map_fst, List.map_map]
        have hid : (Prod.fst ∘ fun e : Nat => (e, false)) = id := rfl
        rw [hid, List.map_id]
      rw [h1, h2]
      exact dis
    have hstep := SignedSuppTimed.step ih (embed_supp_ready lo) (embed_supp_ready hi) pos
      (by dsimp [sg, SignedGate.val, Gate.val] at bd ⊢; omega)
      (by dsimp [sg]; omega) (by dsimp [sg]; omega) hdis'
    have hsupp_eq : flipNAF sg.orientLo (suppLo.map (fun e => (e, false))) ++
        shiftNAF sg.shift (flipNAF sg.orientHi (suppHi.map (fun e => (e, false)))) =
        (suppLo ++ shiftBits g.shift suppHi).map (fun e => (e, false)) := by
      have ho1 : sg.orientLo = false := rfl
      have ho2 : sg.orientHi = false := rfl
      rw [ho1, ho2, flipNAF_false, flipNAF_false, List.map_append]
      congr 1
      unfold shiftNAF shiftBits
      rw [List.map_map, List.map_map]
      rfl
    rw [hsupp_eq] at hstep
    simpa [embedSuppPlan, sg] using hstep

/-! ## 5. Signed support-tracking packet merge and exact NAF disjoint-support theorem -/

private theorem signed_combine_supp {cap p q u v d : Nat} {sU sV : Bool} {x y : Int}
    {a : SignedSuppPlan} {wsU wsV : List SDigit}
    (ok : SignedSuppTimed cap a)
    (hu : SignedSuppReady a u d wsU) (hv : SignedSuppReady a v d wsV)
    (ex : x = Shift.Depth.signed sU ((2 : Int) ^ p * (u : Int)))
    (ey : y = Shift.Depth.signed sV ((2 : Int) ^ q * (v : Int)))
    (ne : p ≠ q)
    (hsum_lt : (x + y).natAbs / 2 ^ min p q < cap)
    (hu_lt : u < cap) (hv_lt : v < cap)
    (hal_lt : if p < q then 2 ^ (q - p) * v < cap else 2 ^ (p - q) * u < cap)
    (hdis : ∀ e ∈ (shiftNAF p (flipNAF sU wsU)).map Prod.fst,
      e ∉ (shiftNAF q (flipNAF sV wsV)).map Prod.fst) :
    ∃ (g : SignedGate) (sOut : Bool) (suppOut : List SDigit),
      SignedSuppTimed cap (⟨g, d + 1, suppOut⟩ :: a) ∧
      SignedSuppReady (⟨g, d + 1, suppOut⟩ :: a) g.val (d + 1) suppOut ∧
      x + y = Shift.Depth.signed sOut ((2 : Int) ^ min p q * (g.val : Int)) ∧
      (shiftNAF (min p q) (flipNAF sOut suppOut) =
        shiftNAF p (flipNAF sU wsU) ++ shiftNAF q (flipNAF sV wsV) ∨
       shiftNAF (min p q) (flipNAF sOut suppOut) =
        shiftNAF q (flipNAF sV wsV) ++ shiftNAF p (flipNAF sU wsU)) := by
  have hput : ∀ {p1 p2 u1 u2 : Nat} {s1 s2 : Bool} {z1 z2 : Int} {ws1 ws2 : List SDigit},
      SignedSuppReady a u1 d ws1 → SignedSuppReady a u2 d ws2 →
      z1 = Shift.Depth.signed s1 ((2 : Int) ^ p1 * (u1 : Int)) →
      z2 = Shift.Depth.signed s2 ((2 : Int) ^ p2 * (u2 : Int)) →
      p1 < p2 → (z1 + z2).natAbs / 2 ^ p1 < cap → u1 < cap → 2 ^ (p2 - p1) * u2 < cap →
      (∀ e ∈ (shiftNAF p1 (flipNAF s1 ws1)).map Prod.fst,
        e ∉ (shiftNAF p2 (flipNAF s2 ws2)).map Prod.fst) →
      ∃ (g : SignedGate) (sOut : Bool) (suppOut : List SDigit),
        SignedSuppTimed cap (⟨g, d + 1, suppOut⟩ :: a) ∧
        SignedSuppReady (⟨g, d + 1, suppOut⟩ :: a) g.val (d + 1) suppOut ∧
        z1 + z2 = Shift.Depth.signed sOut ((2 : Int) ^ p1 * (g.val : Int)) ∧
        shiftNAF p1 (flipNAF sOut suppOut) =
          shiftNAF p1 (flipNAF s1 ws1) ++ shiftNAF p2 (flipNAF s2 ws2) := by
    intro p1 p2 u1 u2 s1 s2 z1 z2 ws1 ws2 h1 h2 ez1 ez2 hlt hbd hu1 hsh hdis12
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
        · rw [← hp2]; cases s2 <;> simp [Shift.Depth.signed, Int.mul_neg, Int.mul_assoc]
      rw [hfac, ← g.eval_int s1 s2 hsame hdiff]
      cases g.outNeg s1 s2 <;> simp [Shift.Depth.signed, Int.mul_neg]
    have hg_eq : g.val = (z1 + z2).natAbs / 2 ^ p1 := by
      have habs : (z1 + z2).natAbs = 2 ^ p1 * g.val := by
        rw [heval]; cases g.outNeg s1 s2 <;> simp [Shift.Depth.signed, Int.natAbs_mul]
      rw [habs, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
    have hbv : g.val < cap := by rw [hg_eq]; exact hbd
    have hdis_g : ∀ e ∈ ws1.map Prod.fst, e ∉ (shiftNAF g.shift ws2).map Prod.fst := by
      intro e he hm
      rw [shiftNAF_map_fst] at hm
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
      have h1m : e + p1 ∈ (shiftNAF p1 (flipNAF s1 ws1)).map Prod.fst := by
        rw [shiftNAF_map_fst, flipNAF_map_fst]; exact List.mem_map_of_mem he
      have h2m : e + p1 ∈ (shiftNAF p2 (flipNAF s2 ws2)).map Prod.fst := by
        rw [shiftNAF_map_fst, flipNAF_map_fst]
        apply List.mem_map.mpr
        refine ⟨e', he', ?_⟩
        dsimp only [g] at heq; omega
      exact hdis12 _ h1m h2m
    have hok' := SignedSuppTimed.step ok h1 h2 hpos hbv hu1 hsh hdis_g
    let sOut := g.outNeg s1 s2
    let suppOut := flipNAF g.orientLo ws1 ++ shiftNAF g.shift (flipNAF g.orientHi ws2)
    have ⟨hxo1, hxo2⟩ := g.xor_outNeg_orient s1 s2 hsame hdiff
    have hreconstruct : shiftNAF p1 (flipNAF sOut suppOut) =
        shiftNAF p1 (flipNAF s1 ws1) ++ shiftNAF p2 (flipNAF s2 ws2) := by
      dsimp only [suppOut]
      rw [flipNAF_append, shiftNAF_append, flipNAF_flipNAF, hxo1, flipNAF_shiftNAF,
        flipNAF_flipNAF, hxo2, shiftNAF_shiftNAF]
      congr 2
      dsimp only [g]; omega
    exact ⟨g, sOut, suppOut, hok', SignedSuppReady.head (signed_odd_join _ _ _ _ h1.1 hpos),
      heval, hreconstruct⟩
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · rw [Nat.min_eq_left (Nat.le_of_lt h)] at hsum_lt ⊢
    simp only [h, ite_true] at hal_lt
    obtain ⟨g, sO, suppO, hok, hr, hev, hrec⟩ := hput hu hv ex ey h hsum_lt hu_lt hal_lt hdis
    exact ⟨g, sO, suppO, hok, hr, hev, Or.inl hrec⟩
  · rw [Nat.min_eq_right (Nat.le_of_lt h)] at hsum_lt ⊢
    rw [Int.add_comm x y] at hsum_lt ⊢
    have hnlt : ¬ p < q := by omega
    simp only [hnlt, ite_false] at hal_lt
    have hdis' : ∀ e ∈ (shiftNAF q (flipNAF sV wsV)).map Prod.fst,
        e ∉ (shiftNAF p (flipNAF sU wsU)).map Prod.fst := fun e h1 h2 => hdis e h2 h1
    obtain ⟨g, sO, suppO, hok, hr, hev, hrec⟩ := hput hv hu ey ex h hsum_lt hv_lt hal_lt hdis'
    exact ⟨g, sO, suppO, hok, hr, hev, Or.inr hrec⟩

def SBitServesSupp (W : Nat) (a : SignedSuppPlan) (p : SBitPacket) : Prop :=
  p.supp ≠ [] ∧
  evalNAF p.supp = p.raw ∧
  (∀ t ∈ p.supp, p.bit ≤ t.1) ∧
  ∃ (u : Nat) (s : Bool) (ws : List SDigit),
    u % 2 = 1 ∧ u < 2 ^ W ∧ SignedSuppReady a u p.level ws ∧
    p.raw = Shift.Depth.signed s ((2 : Int) ^ p.bit * (u : Int)) ∧
    p.supp = shiftNAF p.bit (flipNAF s ws)

theorem SBitServesSupp.mono {W : Nat} {a c : SignedSuppPlan} {p : SBitPacket}
    (h : SBitServesSupp W a p) (sub : a ⊆ c) : SBitServesSupp W c p := by
  obtain ⟨hne, hev, hmin, u, s, ws, ho, hlt, hr, eq, hs⟩ := h
  exact ⟨hne, hev, hmin, u, s, ws, ho, hlt, hr.mono sub, eq, hs⟩

def SBitBinSupp (W : Nat) (a : SignedSuppPlan) (l : List SBitPacket) : Prop :=
  ∀ p ∈ l, SBitServesSupp W a p

private theorem join_sbit_packets_supp {W : Nat} {a : SignedSuppPlan} {p q : SBitPacket}
    (ok : SignedSuppTimed (2 ^ W) a) (hp : SBitServesSupp W a p) (hq : SBitServesSupp W a q)
    (hne : p.bit ≠ q.bit) (hsub : SubNAF W (p.supp ++ q.supp)) :
    ∃ (z : SBitPacket) (row : SignedSuppRow),
      SignedSuppTimed (2 ^ W) (row :: a) ∧ SBitServesSupp W (row :: a) z ∧
      z.raw = p.raw + q.raw ∧ z.level = max p.level q.level + 1 ∧
      z.supp.Perm (p.supp ++ q.supp) ∧ (z.bit = p.bit ∨ z.bit = q.bit) := by
  obtain ⟨hp_ne, hp_ev, hp_min, u, sU, wsU, hu_odd, hu_lt, hu_r, hp_eq, hp_s⟩ := hp
  obtain ⟨hq_ne, hq_ev, hq_min, v, sV, wsV, hv_odd, hv_lt, hv_r, hq_eq, hq_s⟩ := hq
  have _ := hu_odd; have _ := hv_odd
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
  have hnd_pq := List.nodup_append.mp (by rw [← List.map_append]; exact hsub.2.1)
  have hp_sub : SubNAF W p.supp :=
    ⟨fun t ht => hsub.1 t (List.mem_append_left _ ht), hnd_pq.1,
      fun t ht x hx => hsub.2.2 t (List.mem_append_left _ ht) x (List.mem_append_left _ hx)⟩
  have hq_sub : SubNAF W q.supp :=
    ⟨fun t ht => hsub.1 t (List.mem_append_right _ ht), hnd_pq.2.1,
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
  have hdis_pq : ∀ e ∈ (shiftNAF p.bit (flipNAF sU wsU)).map Prod.fst,
      e ∉ (shiftNAF q.bit (flipNAF sV wsV)).map Prod.fst := by
    rw [← hp_s, ← hq_s]
    intro e h1 h2; exact hnd_pq.2.2 e h1 e h2 rfl
  obtain ⟨g, sOut, suppOut, hok, hr, heq, hrec⟩ := signed_combine_supp (d := d) ok
    (hu_r.later (Nat.le_max_left _ _)) (hv_r.later (Nat.le_max_right _ _))
    hp_eq hq_eq hne hsum_div_lt hu_lt hv_lt hal_lt hdis_pq
  have hg_lt : g.val < 2 ^ W := by
    have habs : (p.raw + q.raw).natAbs = 2 ^ min p.bit q.bit * g.val := by
      rw [heq]; cases sOut <;> simp [Shift.Depth.signed, Int.natAbs_mul]
    have hle : g.val ≤ 2 ^ min p.bit q.bit * g.val :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
    omega
  have hbit_or : min p.bit q.bit = p.bit ∨ min p.bit q.bit = q.bit := by
    by_cases hlt : p.bit ≤ q.bit
    · exact Or.inl (Nat.min_eq_left hlt)
    · exact Or.inr (Nat.min_eq_right (by omega))
  rcases hrec with hrec1 | hrec2
  · rw [← hp_s, ← hq_s] at hrec1
    let z : SBitPacket := ⟨min p.bit q.bit, p.raw + q.raw, d + 1, p.supp ++ q.supp⟩
    have hmin_all : ∀ t ∈ p.supp ++ q.supp, min p.bit q.bit ≤ t.1 := fun t ht =>
      (List.mem_append.mp ht).elim
        (fun h => Nat.le_trans (Nat.min_le_left _ _) (hp_min t h))
        (fun h => Nat.le_trans (Nat.min_le_right _ _) (hq_min t h))
    exact ⟨z, ⟨g, d + 1, suppOut⟩, hok,
      ⟨by simp [z, hp_ne], hsum_ev, hmin_all, g.val, sOut, suppOut, hr.1, hg_lt, hr, heq, hrec1.symm⟩,
      rfl, rfl, .refl _, hbit_or⟩
  · rw [← hp_s, ← hq_s] at hrec2
    let z : SBitPacket := ⟨min p.bit q.bit, p.raw + q.raw, d + 1, q.supp ++ p.supp⟩
    have hmin_all : ∀ t ∈ q.supp ++ p.supp, min p.bit q.bit ≤ t.1 := fun t ht =>
      (List.mem_append.mp ht).elim
        (fun h => Nat.le_trans (Nat.min_le_right _ _) (hq_min t h))
        (fun h => Nat.le_trans (Nat.min_le_left _ _) (hp_min t h))
    have hev2 : evalNAF (q.supp ++ p.supp) = p.raw + q.raw := by
      rw [evalNAF_append, hp_ev, hq_ev]; omega
    exact ⟨z, ⟨g, d + 1, suppOut⟩, hok,
      ⟨by simp [z, hq_ne], hev2, hmin_all, g.val, sOut, suppOut, hr.1, hg_lt, hr, heq, hrec2.symm⟩,
      rfl, rfl, List.perm_append_comm, hbit_or⟩

private theorem least_sbit_s {l : List SBitPacket} (ne : l ≠ []) :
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

private theorem divides_sbit_s {n : Nat} {l : List SBitPacket}
    (le : ∀ p ∈ l, n ≤ p.level) : 2 ^ n ∣ sbitCash SBitPacket.room l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [sbitCash_cons]
    exact Nat.dvd_add (Nat.pow_dvd_pow _ (le p (List.mem_cons_self ..)))
      (ih (fun q hq => le _ (List.mem_cons_of_mem _ hq)))

private theorem budget_step_sbit_s {d : Nat} {p q z : SBitPacket} {r : List SBitPacket}
    (h : sbitCash SBitPacket.room (p :: q :: r) ≤ 2 ^ d)
    (min1 : p.level ≤ q.level) (min2 : ∀ x ∈ r, q.level ≤ x.level)
    (eq : z.level = max p.level q.level + 1) :
    sbitCash SBitPacket.room (z :: r) ≤ 2 ^ d := by
  have pos : 0 < 2 ^ p.level := Nat.pow_pos (by decide)
  simp only [sbitCash_cons, SBitPacket.room] at h ⊢
  rw [eq, Nat.max_eq_right min1, Nat.pow_succ]
  have le : q.level ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  obtain ⟨m, hm⟩ := divides_sbit_s min2
  obtain ⟨n, hn⟩ := Nat.pow_dvd_pow 2 le
  have less : m + 1 < n := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ q.level)
    rw [Nat.mul_succ]; omega
  have enough := Nat.mul_le_mul_left (2 ^ q.level) (show m + 2 ≤ n by omega)
  rw [Nat.mul_add] at enough
  omega

private theorem finish_sbits_supp_aux {W d : Nat} {a : SignedSuppPlan}
    {l : List SBitPacket} (fuel : Nat) (hf : l.length ≤ fuel)
    (ok : SignedSuppTimed (2 ^ W) a) (all : SBitBinSupp W a l)
    (dist : (l.map SBitPacket.bit).Nodup)
    (hsub : SubNAF W (l.flatMap SBitPacket.supp))
    (hpos : 0 < sbitSum l) (hodd : (sbitSum l).natAbs % 2 = 1)
    (budget : sbitCash SBitPacket.room l ≤ 2 ^ d) :
    ∃ (c : SignedSuppPlan) (suppOut : List SDigit),
      SignedSuppTimed (2 ^ W) c ∧
      SignedSuppReady c (sbitSum l).natAbs d suppOut ∧
      suppOut.Perm (l.flatMap SBitPacket.supp) ∧
      c.length + 1 ≤ a.length + l.length := by
  induction fuel generalizing a l with
  | zero =>
    have : l = [] := by simpa using hf
    simp [this] at hpos
  | succ n ih =>
    have neu : l ≠ [] := by intro h; simp [h] at hpos
    obtain ⟨p, s, perm, min1⟩ := least_sbit_s neu
    by_cases last : s = []
    · subst s
      have av := all p (perm.mem_iff.mpr (List.mem_cons_self ..))
      have val : sbitSum l = p.raw := by rw [sbitSum_perm perm]; simp
      have room : sbitCash SBitPacket.room l = 2 ^ p.level := by
        rw [sbitCash_perm _ perm]; simp [SBitPacket.room]
      rw [room] at budget
      obtain ⟨_, _, _, u, sP, ws, hu_odd, _, hr, peq, hps⟩ := av
      rw [val] at hpos hodd ⊢
      have hp_abs : p.raw.natAbs = 2 ^ p.bit * u := by
        rw [peq]; cases sP <;> simp [Shift.Depth.signed, Int.natAbs_mul]
      have hbit0 : p.bit = 0 := by
        cases hpb : p.bit with
        | zero => rfl
        | succ k =>
          rw [hpb, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc] at hp_abs
          omega
      have hsP : sP = false := by
        cases hsb : sP with
        | false => rfl
        | true =>
          rw [peq, hsb, hbit0] at hpos
          simp only [Shift.Depth.signed, ite_true, Int.pow_zero, Int.one_mul] at hpos
          omega
      have hu_eq : p.raw.natAbs = u := by rw [hp_abs, hbit0]; simp
      rw [hbit0, hsP, flipNAF_false, shiftNAF_zero] at hps
      have hperm_s : ws.Perm (l.flatMap SBitPacket.supp) := by
        rw [← hps]
        have hp := perm_flatMap_s SBitPacket.supp perm.symm
        simpa using hp
      have count := perm.length_eq
      rw [hu_eq]
      exact ⟨a, ws, ok, hr.later ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp budget),
        hperm_s, by rw [count]; simp⟩
    obtain ⟨q, r, rest, min2⟩ := least_sbit_s last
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
      have hp := perm_flatMap_s SBitPacket.supp pair.symm
      simpa only [List.flatMap_cons, List.append_assoc] using hp
    have hsub_all := hsub.perm hperm_supp.symm
    have hsub_pq : SubNAF W (p.supp ++ q.supp) :=
      ⟨fun t ht => hsub_all.1 t (List.mem_append_left _ ht),
        (List.nodup_append.mp (by rw [← List.map_append]; exact hsub_all.2.1)).1,
        fun t ht x hx => hsub_all.2.2 t (List.mem_append_left _ ht) x (List.mem_append_left _ hx)⟩
    obtain ⟨z, row, h, bz, val, lev, zperm, pos⟩ :=
      join_sbit_packets_supp ok first second nd.1.1 hsub_pq
    have bin : SBitBinSupp W (row :: a) (z :: r) := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hr
      · exact bz
      · exact (all _ (pair.mem_iff.mpr (by simp [hr]))).mono (fun _ hu => List.mem_cons_of_mem _ hu)
    have nd' : ((z :: r).map SBitPacket.bit).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      exact ⟨by rcases pos with e | e <;> rw [e]; exact nd.1.2; exact nd.2.1, nd.2.2⟩
    have val' : sbitSum (z :: r) = sbitSum l := by rw [sbitSum_cons]; omega
    have hperm_zr : ((z :: r).flatMap SBitPacket.supp).Perm (l.flatMap SBitPacket.supp) := by
      rw [List.flatMap_cons]
      exact (zperm.append_right _).trans hperm_supp
    have hsub' : SubNAF W ((z :: r).flatMap SBitPacket.supp) := hsub.perm hperm_zr.symm
    have size := pair.length_eq
    simp only [List.length_cons] at size
    rw [sbitCash_perm _ pair] at budget
    obtain ⟨c, suppOut, okc, ready, permOut, price⟩ := ih (l := z :: r)
      (by rw [List.length_cons]; omega) h bin nd' hsub'
      (by rw [val']; exact hpos) (by rw [val']; exact hodd)
      (budget_step_sbit_s budget pq min2 lev)
    rw [val'] at ready
    simp only [List.length_cons] at price
    exact ⟨c, suppOut, okc, ready, permOut.trans hperm_zr, by omega⟩

theorem finish_sbits_supp {W d : Nat} {a : SignedSuppPlan} {l : List SBitPacket}
    (ok : SignedSuppTimed (2 ^ W) a) (all : SBitBinSupp W a l)
    (dist : (l.map SBitPacket.bit).Nodup)
    (hsub : SubNAF W (l.flatMap SBitPacket.supp))
    (hpos : 0 < sbitSum l) (hodd : (sbitSum l).natAbs % 2 = 1)
    (budget : sbitCash SBitPacket.room l ≤ 2 ^ d) :
    ∃ (c : SignedSuppPlan) (suppOut : List SDigit),
      SignedSuppTimed (2 ^ W) c ∧
      SignedSuppReady c (sbitSum l).natAbs d suppOut ∧
      suppOut.Perm (l.flatMap SBitPacket.supp) ∧
      c.length + 1 ≤ a.length + l.length :=
  finish_sbits_supp_aux l.length (Nat.le_refl _) ok all dist hsub hpos hodd budget

private def repDigitSuppS (b : Nat) (ts : List Nat) (d : SDigit) : List SDigit :=
  ts.map (fun t => (b * t + d.1, d.2))

private theorem evalNAF_repDigitS (b : Nat) (ts : List Nat) (d : SDigit) :
    evalNAF (repDigitSuppS b ts d) =
      Shift.Depth.signed d.2 ((2 : Int) ^ d.1 * (groupSum b ts : Int)) := by
  induction ts with
  | nil =>
    cases d.2 <;> simp [repDigitSuppS, groupSum, Shift.Depth.signed]
  | cons t rest ih =>
    simp only [repDigitSuppS, List.map_cons, evalNAF_cons, groupSum_cons] at ih ⊢
    rw [ih, Int.natCast_add, Int.mul_add]
    have hpow : ((2 ^ (b * t) : Nat) : Int) = (2 : Int) ^ (b * t) := by push_cast; rfl
    rw [hpow]
    cases d.2
    · simp only [sdigitVal, Shift.Depth.signed, Bool.false_eq_true, ite_false, Int.pow_add]
      have hc : (2 : Int) ^ (b * t) * (2 : Int) ^ d.1 = (2 : Int) ^ d.1 * (2 : Int) ^ (b * t) :=
        Int.mul_comm _ _
      omega
    · simp only [sdigitVal, Shift.Depth.signed, ite_true, Int.pow_add]
      have hc : (2 : Int) ^ (b * t) * (2 : Int) ^ d.1 = (2 : Int) ^ d.1 * (2 : Int) ^ (b * t) :=
        Int.mul_comm _ _
      omega

private theorem transpose_signed_groups_supp {b W : Nat} (hb : 0 < b)
    (sa : SignedSuppPlan) (c : List SDigit) (outs : List GroupWire)
    (hc_na : NonAdj c) (hc_lt : ∀ d ∈ c, d.1 < b)
    (hvalid : ∀ o ∈ outs,
      o.minPos ∈ o.ts ∧ (∀ t ∈ o.ts, o.minPos ≤ t) ∧ o.ts.Nodup ∧
      groupSum b o.ts = 2 ^ (b * o.minPos) * o.val ∧
      o.ts.length = 2 ^ o.level ∧
      SignedSuppReady sa o.val o.level ((groupWireSupp b o).map (fun e => (e, false))) ∧
      o.val < 2 ^ W)
    (hdis : (outs.flatMap GroupWire.ts).Nodup) :
    ∃ pkts : List SBitPacket,
      SBitBinSupp W sa pkts ∧
      pkts.length = outs.length * c.length ∧
      (pkts.map SBitPacket.bit).Nodup ∧
      (∀ e ∈ pkts.map SBitPacket.bit, ∃ t ∈ outs.flatMap GroupWire.ts, ∃ r < b, e = b * t + r) ∧
      (pkts.flatMap SBitPacket.supp).Perm
        ((outs.flatMap GroupWire.ts).flatMap (fun t => shiftNAF (b * t) c)) ∧
      sbitCash SBitPacket.room pkts = c.length * (outs.flatMap GroupWire.ts).length := by
  have hc_nd : (c.map Prod.fst).Nodup := by
    have hmono : ∀ {u : SDigit} {ls : List SDigit}, NonAdj (u :: ls) → ∀ v ∈ ls, u.1 < v.1 := by
      intro u ls hna
      induction ls generalizing u with
      | nil => simp
      | cons w wr ihw =>
        cases hna with
        | cons g tl =>
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · omega
          · have := ihw tl v hv'; omega
    induction hc_na with
    | nil => simp
    | single _ => simp
    | @cons x y rr gap tl iht =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, iht (fun d hd => hc_lt d (List.mem_cons_of_mem _ hd))⟩
      intro hm
      obtain ⟨z, hz, heq⟩ := List.mem_map.mp hm
      have := hmono (.cons gap tl) z hz; omega
  have haux : ∀ (ls : List GroupWire),
      (∀ o ∈ ls,
        o.minPos ∈ o.ts ∧ (∀ t ∈ o.ts, o.minPos ≤ t) ∧ o.ts.Nodup ∧
        groupSum b o.ts = 2 ^ (b * o.minPos) * o.val ∧
        o.ts.length = 2 ^ o.level ∧
        SignedSuppReady sa o.val o.level ((groupWireSupp b o).map (fun e => (e, false))) ∧
        o.val < 2 ^ W) →
      (ls.flatMap GroupWire.ts).Nodup →
      ∃ pkts : List SBitPacket,
        SBitBinSupp W sa pkts ∧
        pkts.length = ls.length * c.length ∧
        (pkts.map SBitPacket.bit).Nodup ∧
        (∀ e ∈ pkts.map SBitPacket.bit, ∃ t ∈ ls.flatMap GroupWire.ts, ∃ r < b, e = b * t + r) ∧
        (pkts.flatMap SBitPacket.supp).Perm
          ((ls.flatMap GroupWire.ts).flatMap (fun t => shiftNAF (b * t) c)) ∧
        sbitCash SBitPacket.room pkts = c.length * (ls.flatMap GroupWire.ts).length := by
    intro ls
    induction ls with
    | nil =>
      intro _ _
      exact ⟨[], by simp [SBitBinSupp], by simp, by simp, by simp, .refl _, by simp⟩
    | cons o rest iho =>
      intro hv hd
      rw [List.flatMap_cons, List.nodup_append] at hd
      have ho := hv o (List.mem_cons_self ..)
      obtain ⟨rpkts, hrbin, hrlen, hrnd, hrbit, hrsupp, hrroom⟩ :=
        iho (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hd.2.1
      let mkPkt : SDigit → SBitPacket := fun d =>
        ⟨b * o.minPos + d.1,
          Shift.Depth.signed d.2 ((2 : Int) ^ d.1 * (groupSum b o.ts : Int)),
          o.level,
          repDigitSuppS b o.ts d⟩
      let opkts : List SBitPacket := c.map mkPkt
      have hots_ne : o.ts ≠ [] := fun h => by rw [h] at ho; simp at ho
      have hop_bin : SBitBinSupp W sa opkts := by
        intro p hp
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
        refine ⟨by simp [mkPkt, repDigitSuppS, hots_ne], evalNAF_repDigitS b o.ts d, ?_,
          o.val, d.2, (groupWireSupp b o).map (fun e => (e, false)),
          ho.2.2.2.2.2.1.1, ho.2.2.2.2.2.2, ho.2.2.2.2.2.1, ?_, ?_⟩
        · intro u hu
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
          have hmt := ho.2.1 t ht
          have hbm : b * o.minPos ≤ b * t := Nat.mul_le_mul_left b hmt
          dsimp only [mkPkt]; omega
        · dsimp only [mkPkt]
          have hgs : (groupSum b o.ts : Int) = (2 : Int) ^ (b * o.minPos) * (o.val : Int) := by
            exact_mod_cast ho.2.2.2.1
          rw [hgs, Int.pow_add]
          congr 1; ac_rfl
        · dsimp only [mkPkt, repDigitSuppS, shiftNAF, flipNAF, groupWireSupp]
          rw [List.map_map, List.map_map, List.map_map]
          apply List.map_congr_left
          intro t ht
          have hmt := ho.2.1 t ht
          have h1 : b * (t - o.minPos) + b * o.minPos = b * t := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hmt]
          simp only [Function.comp_apply]
          cases d.2 <;> congr 1 <;> omega
      have hop_len : opkts.length = c.length := by simp [opkts]
      have hop_nd : (opkts.map SBitPacket.bit).Nodup := by
        have heq : opkts.map SBitPacket.bit = (c.map Prod.fst).map (fun r => b * o.minPos + r) := by
          simp [opkts, mkPkt, List.map_map]
        rw [heq]
        exact nodup_map_inj_s (fun _ _ _ _ h => by omega) hc_nd
      have hop_bit : ∀ e ∈ opkts.map SBitPacket.bit, ∃ t ∈ o.ts, ∃ r < b, e = b * t + r := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hp
        exact ⟨o.minPos, ho.1, d.1, hc_lt d hd', rfl⟩
      have hdis_or : ∀ e1 ∈ opkts.map SBitPacket.bit,
          ∀ e2 ∈ rpkts.map SBitPacket.bit, e1 ≠ e2 := by
        intro e1 h1 e2 h2 heq
        obtain ⟨t1, ht1, r1, hr1, rfl⟩ := hop_bit e1 h1
        obtain ⟨t2, ht2, r2, hr2, rfl⟩ := hrbit e2 h2
        have hteq : t1 = t2 := by
          have hd1 := mul_add_div_s hb hr1 (x := t1)
          have hd2 := mul_add_div_s hb hr2 (x := t2)
          rw [← hd1, ← hd2, heq]
        exact hd.2.2 t1 ht1 t2 ht2 hteq
      have hop_supp : (opkts.flatMap SBitPacket.supp).Perm
          (o.ts.flatMap (fun t => shiftNAF (b * t) c)) := by
        have hswap : ∀ (ds' : List SDigit) (ts' : List Nat),
            (ds'.flatMap (fun d => ts'.map (fun t => (b * t + d.1, d.2)))).Perm
            (ts'.flatMap (fun t => ds'.map (fun d => (d.1 + b * t, d.2)))) := by
          intro ds'
          induction ds' with
          | nil => intro ts'; induction ts' with | nil => simp | cons _ _ _ => simp
          | cons d dr ihd =>
            intro ts'
            induction ts' with
            | nil => simp
            | cons t tr iht =>
              simp only [List.flatMap_cons, List.map_cons] at ihd iht ⊢
              have hhead : (b * t + d.1, d.2) = (d.1 + b * t, d.2) := by congr 1; omega
              rw [hhead]
              have h1 := (ihd (t :: tr)).append_left (tr.map (fun t' => (b * t' + d.1, d.2)))
              have hstep : (tr.map (fun t' => (b * t' + d.1, d.2)) ++
                  dr.flatMap (fun d' => (t :: tr).map (fun t' => (b * t' + d'.1, d'.2)))).Perm
                  (dr.map (fun d' => (d'.1 + b * t, d'.2)) ++
                    (tr.map (fun t' => (b * t' + d.1, d.2)) ++
                      dr.flatMap (fun d' => tr.map (fun t' => (b * t' + d'.1, d'.2))))) := by
                have hsplit_dr : (dr.flatMap (fun d' => (t :: tr).map (fun t' => (b * t' + d'.1, d'.2)))).Perm
                    (dr.map (fun d' => (d'.1 + b * t, d'.2)) ++
                      dr.flatMap (fun d' => tr.map (fun t' => (b * t' + d'.1, d'.2)))) := by
                  clear h1 ihd iht
                  induction dr with
                  | nil => simp
                  | cons d' dr' ihdr =>
                    simp only [List.flatMap_cons, List.map_cons]
                    have hh : (b * t + d'.1, d'.2) = (d'.1 + b * t, d'.2) := by congr 1; omega
                    rw [hh]
                    have ha := ihdr.append_left (tr.map (fun t' => (b * t' + d'.1, d'.2)))
                    have hb' : ((d'.1 + b * t, d'.2) :: (tr.map (fun t' => (b * t' + d'.1, d'.2)) ++
                        (dr'.map (fun x => (x.1 + b * t, x.2)) ++
                          dr'.flatMap (fun x => tr.map (fun t' => (b * t' + x.1, x.2)))))).Perm
                        ((d'.1 + b * t, d'.2) :: (dr'.map (fun x => (x.1 + b * t, x.2)) ++
                          (tr.map (fun t' => (b * t' + d'.1, d'.2)) ++
                            dr'.flatMap (fun x => tr.map (fun t' => (b * t' + x.1, x.2)))))) := by
                      apply List.Perm.cons
                      have p1 : (tr.map (fun t' => (b * t' + d'.1, d'.2)) ++
                          (dr'.map (fun x => (x.1 + b * t, x.2)) ++
                            dr'.flatMap (fun x => tr.map (fun t' => (b * t' + x.1, x.2))))).Perm
                          ((tr.map (fun t' => (b * t' + d'.1, d'.2)) ++
                            dr'.map (fun x => (x.1 + b * t, x.2))) ++
                            dr'.flatMap (fun x => tr.map (fun t' => (b * t' + x.1, x.2)))) := by
                        simp only [List.append_assoc]; exact .refl _
                      have p2 : ((dr'.map (fun x => (x.1 + b * t, x.2)) ++
                            tr.map (fun t' => (b * t' + d'.1, d'.2))) ++
                            dr'.flatMap (fun x => tr.map (fun t' => (b * t' + x.1, x.2)))).Perm
                          (dr'.map (fun x => (x.1 + b * t, x.2)) ++
                            (tr.map (fun t' => (b * t' + d'.1, d'.2)) ++
                              dr'.flatMap (fun x => tr.map (fun t' => (b * t' + x.1, x.2))))) := by
                        simp only [List.append_assoc]; exact .refl _
                      exact p1.trans ((List.perm_append_comm.append_right _).trans p2)
                    exact (ha.cons _).trans hb'
                have p1 := hsplit_dr.append_left (tr.map (fun t' => (b * t' + d.1, d.2)))
                have p2 : (tr.map (fun t' => (b * t' + d.1, d.2)) ++
                    (dr.map (fun d' => (d'.1 + b * t, d'.2)) ++
                      dr.flatMap (fun d' => tr.map (fun t' => (b * t' + d'.1, d'.2))))).Perm
                    ((tr.map (fun t' => (b * t' + d.1, d.2)) ++
                      dr.map (fun d' => (d'.1 + b * t, d'.2))) ++
                      dr.flatMap (fun d' => tr.map (fun t' => (b * t' + d'.1, d'.2)))) := by
                  simp only [List.append_assoc]; exact .refl _
                have p3 : ((dr.map (fun d' => (d'.1 + b * t, d'.2)) ++
                      tr.map (fun t' => (b * t' + d.1, d.2))) ++
                      dr.flatMap (fun d' => tr.map (fun t' => (b * t' + d'.1, d'.2)))).Perm
                    (dr.map (fun d' => (d'.1 + b * t, d'.2)) ++
                      (tr.map (fun t' => (b * t' + d.1, d.2)) ++
                        dr.flatMap (fun d' => tr.map (fun t' => (b * t' + d'.1, d'.2))))) := by
                  simp only [List.append_assoc]; exact .refl _
                exact p1.trans (p2.trans ((List.perm_append_comm.append_right _).trans p3))
              have hfin : (tr.map (fun t' => (b * t' + d.1, d.2)) ++
                  dr.flatMap (fun d' => tr.map (fun t' => (b * t' + d'.1, d'.2)))).Perm
                  (tr.flatMap (fun t' => (d.1 + b * t', d.2) :: dr.map (fun d' => (d'.1 + b * t', d'.2)))) := by
                simpa only [List.flatMap_cons, List.map_cons] using iht
              exact (hstep.trans (hfin.append_left _)).cons _
        have hflat : opkts.flatMap SBitPacket.supp =
            c.flatMap (fun d => o.ts.map (fun t => (b * t + d.1, d.2))) := by
          simp [opkts, mkPkt, repDigitSuppS, List.flatMap_map]
        rw [hflat]
        simpa [shiftNAF] using hswap c o.ts
      have hop_room : sbitCash SBitPacket.room opkts = c.length * o.ts.length := by
        have hsum_r : ∀ ds' : List SDigit,
            sbitCash SBitPacket.room (ds'.map mkPkt) = ds'.length * 2 ^ o.level := by
          intro ds'
          induction ds' with
          | nil => simp
          | cons _ rr ihr =>
            simp only [List.map_cons, sbitCash_cons, SBitPacket.room, mkPkt,
              List.length_cons, ihr, Nat.succ_mul]; omega
        rw [show opkts = c.map mkPkt from rfl, hsum_r, ← ho.2.2.2.2.1]
      refine ⟨opkts ++ rpkts,
        fun p hp => (List.mem_append.mp hp).elim (hop_bin p) (hrbin p),
        by rw [List.length_append, hop_len, hrlen, List.length_cons, Nat.succ_mul]; omega,
        by rw [List.map_append, List.nodup_append]; exact ⟨hop_nd, hrnd, hdis_or⟩,
        fun e he => by
          rw [List.map_append, List.mem_append] at he; rw [List.flatMap_cons]
          rcases he with h | h
          · obtain ⟨t, ht, r, hr, rfl⟩ := hop_bit e h; exact ⟨t, List.mem_append_left _ ht, r, hr, rfl⟩
          · obtain ⟨t, ht, r, hr, rfl⟩ := hrbit e h; exact ⟨t, List.mem_append_right _ ht, r, hr, rfl⟩,
        by rw [List.flatMap_append, List.flatMap_cons, List.flatMap_append]; exact hop_supp.append hrsupp,
        by rw [sbitCash_append, hop_room, hrroom, List.flatMap_cons, List.length_append, Nat.mul_add]⟩
  exact haux outs hvalid hdis

private theorem groupSum_lt_pow_s {b W : Nat} (hb : 0 < b) (ts : List Nat)
    (hnd : ts.Nodup) (hlt : ∀ t ∈ ts, b * t < W) : groupSum b ts < 2 ^ W := by
  have haux : ∀ (M : Nat) (ls : List Nat), ls.Nodup → (∀ t ∈ ls, b * t < M) →
      groupSum b ls < 2 ^ M := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih =>
      intro ls hnd' hlt'
      by_cases h0 : ls = []
      · subst h0; simp [groupSum]; exact Nat.pow_pos (by decide)
      have hex_max : ∃ mx ∈ ls, ∀ t ∈ ls, t ≤ mx := by
        clear ih hnd' hlt'
        induction ls with
        | nil => contradiction
        | cons a rest ihr =>
          cases rest with
          | nil => exact ⟨a, List.mem_cons_self .., by simp⟩
          | cons c rr =>
            obtain ⟨m, hm, hle⟩ := ihr (by simp)
            by_cases hab : m ≤ a
            · exact ⟨a, List.mem_cons_self .., fun u hu =>
                (List.mem_cons.mp hu).elim (fun e => e ▸ Nat.le_refl _) (fun h => Nat.le_trans (hle u h) hab)⟩
            · exact ⟨m, List.mem_cons_of_mem _ hm, fun u hu =>
                (List.mem_cons.mp hu).elim (fun e => by omega) (hle u)⟩
      obtain ⟨mx, hmx_mem, hmx_max⟩ := hex_max
      obtain ⟨s1, s2, heq⟩ := List.mem_iff_append.mp hmx_mem
      let rest := s1 ++ s2
      have hperm : ls.Perm (mx :: rest) := by rw [heq]; exact List.perm_middle
      have hnd_r : rest.Nodup := (List.nodup_cons.mp (hperm.nodup hnd')).2
      have hnot_mem : mx ∉ rest := (List.nodup_cons.mp (hperm.nodup hnd')).1
      have hrest_lt : ∀ t ∈ rest, b * t < b * mx := by
        intro t ht
        have htm : t ∈ ls := hperm.mem_iff.mpr (List.mem_cons_of_mem _ ht)
        have hle := hmx_max t htm
        have hne : t ≠ mx := fun e => hnot_mem (e ▸ ht)
        exact Nat.mul_lt_mul_of_pos_left (by omega) hb
      have hmx_lt : b * mx < M := hlt' mx hmx_mem
      have hrec := ih (b * mx) hmx_lt rest hnd_r hrest_lt
      have hsum_eq : groupSum b ls = 2 ^ (b * mx) + groupSum b rest := by
        rw [groupSum_perm b hperm, groupSum_cons]
      have hpow_le : 2 ^ (b * mx + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at hpow_le
      omega
  exact haux W ts hnd hlt

private theorem build_scolor_groups_supp {b W N : Nat} (hb : 0 < b)
    {a : UnsignedSuppPlan} (ps : List (Pair (List SDigit))) (us : List (Block (List SDigit)))
    (ok : UnsignedSuppTimed (2 ^ W - 1) a)
    (hdist_tab : ∀ p ∈ ps, UnsignedSuppReady a (1 + 2 ^ (b * p.dist)) 1 [0, b * p.dist] ∧ 0 < p.dist)
    (hnd : ((pairsToBlocks ps ++ us).map Block.pos).Nodup)
    (hplen : ps.length ≤ N) (hulen : us.length ≤ N)
    (hlt_W : ∀ t ∈ (pairsToBlocks ps ++ us).map Block.pos, b * t < W) :
    ∃ (a' : UnsignedSuppPlan) (outs : List GroupWire),
      UnsignedSuppTimed (2 ^ W - 1) a' ∧ a ⊆ a' ∧
      a'.length ≤ a.length + ps.length + us.length ∧
      outs.length ≤ 2 * (N.log2 + 1) ∧
      (∀ o ∈ outs, GroupValidSupp b a' o ∧ o.ts.length = 2 ^ o.level) ∧
      (outs.flatMap GroupWire.ts).Perm ((pairsToBlocks ps ++ us).map Block.pos) := by
  rw [List.map_append, List.nodup_append] at hnd
  let mkPair : Pair (List SDigit) → GroupWire :=
    fun p => GroupWire.mk [p.lo, p.lo + p.dist] p.lo (1 + 2 ^ (b * p.dist)) 1
  let pairWires : List GroupWire := ps.map mkPair
  have hpw_flat : pairWires.flatMap GroupWire.ts = (pairsToBlocks ps).map Block.pos := by
    have haux : ∀ ls : List (Pair (List SDigit)),
        (ls.map mkPair).flatMap GroupWire.ts = (pairsToBlocks ls).map Block.pos := by
      intro ls
      induction ls with
      | nil => simp
      | cons p rest ihr =>
        simp only [List.map_cons, List.flatMap_cons, pairsToBlocks_cons, mkPair,
          List.cons_append, List.nil_append, ihr]
    exact haux ps
  have hpw_sum : (pairWires.map (fun g => groupSum b g.ts)).sum =
      groupSum b ((pairsToBlocks ps).map Block.pos) := by
    rw [← hpw_flat]
    clear hpw_flat hdist_tab hnd hplen hulen hlt_W
    induction pairWires with
    | nil => simp
    | cons g rest ihr => simp [ihr]
  have hpw_valid : ∀ g ∈ pairWires, GroupValidSupp b a g ∧ g.level = 1 ∧ g.ts.length = 2 ^ 1 := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hready, hdpos⟩ := hdist_tab p hp
    have hnd_pair : ([p.lo, p.lo + p.dist] : List Nat).Nodup := by simp; omega
    have hmin_pair : ∀ t ∈ ([p.lo, p.lo + p.dist] : List Nat), p.lo ≤ t := by
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> omega
    have hgsupp : groupWireSupp b (mkPair p) = [0, b * p.dist] := by simp [groupWireSupp, mkPair]
    have hsum_pair : groupSum b [p.lo, p.lo + p.dist] =
        2 ^ (b * p.lo) * (1 + 2 ^ (b * p.dist)) := by
      simp only [groupSum_cons, groupSum_nil, Nat.add_zero, Nat.mul_add, Nat.mul_one]
      rw [Nat.pow_add]
    exact ⟨⟨List.mem_cons_self .., hmin_pair, hnd_pair, hgsupp ▸ hready, hsum_pair⟩, rfl, rfl⟩
  have hpw_dis : (pairWires.flatMap GroupWire.ts).Nodup := by rw [hpw_flat]; exact hnd.1
  have hpw_lim : (pairWires.map (fun g => groupSum b g.ts)).sum ≤ 2 ^ W - 1 := by
    rw [hpw_sum]
    have hlt := groupSum_lt_pow_s hb ((pairsToBlocks ps).map Block.pos) hnd.1
      (fun t ht => hlt_W t (by rw [List.map_append]; exact List.mem_append_left _ ht))
    omega
  obtain ⟨a1, pouts, ok1, sub1, plen1, pcnt1, pval1, pperm1⟩ :=
    build_uniform_pow2_groups_supp hb 1 pairWires ok hpw_valid hpw_dis hpw_lim
  let singWires : List GroupWire := us.map (fun u => ⟨[u.pos], u.pos, 1, 0⟩)
  have hsw_flat : singWires.flatMap GroupWire.ts = us.map Block.pos := by
    have haux : ∀ ls : List (Block (List SDigit)),
        (ls.map (fun u => ({ ts := [u.pos], minPos := u.pos, val := 1, level := 0 } : GroupWire))).flatMap
          GroupWire.ts = ls.map Block.pos := by
      intro ls
      induction ls with
      | nil => simp
      | cons u rest ihu =>
        simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, ihu]
    exact haux us
  have hsw_sum : (singWires.map (fun g => groupSum b g.ts)).sum = groupSum b (us.map Block.pos) := by
    rw [← hsw_flat]
    clear hsw_flat hpw_flat hpw_sum hpw_valid hpw_dis hpw_lim hdist_tab hnd hplen hulen hlt_W
    induction singWires with
    | nil => simp
    | cons g rest ihr => simp [ihr]
  have hsw_valid : ∀ g ∈ singWires, GroupValidSupp b a1 g ∧ g.level = 0 ∧ g.ts.length = 2 ^ 0 := by
    intro g hg
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
    have hgsupp : groupWireSupp b ⟨[u.pos], u.pos, 1, 0⟩ = [0] := by simp [groupWireSupp]
    exact ⟨⟨List.mem_cons_self .., by simp, by simp, hgsupp ▸ UnsignedSuppReady.unit a1 0,
      by simp [groupSum]⟩, rfl, rfl⟩
  have hsw_dis : (singWires.flatMap GroupWire.ts).Nodup := by rw [hsw_flat]; exact hnd.2.1
  have hsw_lim : (singWires.map (fun g => groupSum b g.ts)).sum ≤ 2 ^ W - 1 := by
    rw [hsw_sum]
    have hlt := groupSum_lt_pow_s hb (us.map Block.pos) hnd.2.1
      (fun t ht => hlt_W t (by rw [List.map_append]; exact List.mem_append_right _ ht))
    omega
  obtain ⟨a2, souts, ok2, sub2, slen2, scnt2, sval2, sperm2⟩ :=
    build_uniform_pow2_groups_supp hb 0 singWires ok1 hsw_valid hsw_dis hsw_lim
  have hp_log : pairWires.length.log2 ≤ N.log2 := by
    rw [show pairWires.length = ps.length by simp [pairWires]]; exact log2_le_s hplen
  have hs_log : singWires.length.log2 ≤ N.log2 := by
    rw [show singWires.length = us.length by simp [singWires]]; exact log2_le_s hulen
  have hcost : a2.length ≤ a.length + ps.length + us.length := by
    have hl1 : pairWires.length = ps.length := by simp [pairWires]
    have hl2 : singWires.length = us.length := by simp [singWires]
    omega
  refine ⟨a2, pouts ++ souts, ok2, fun _ h => sub2 (sub1 h), hcost,
    by rw [List.length_append]; omega, ?_, ?_⟩
  · intro o ho
    rcases List.mem_append.mp ho with h | h
    · exact ⟨(pval1 o h).1.mono sub2, (pval1 o h).2⟩
    · exact sval2 o h
  · rw [List.flatMap_append, List.map_append]
    exact (hpw_flat ▸ pperm1).append (hsw_flat ▸ sperm2)

private theorem compile_all_scolors_supp {b W N : Nat} (hb : 0 < b)
    (a : UnsignedSuppPlan) (ok : UnsignedSuppTimed (2 ^ W - 1) a)
    (cs : List (List SDigit)) (hcs_nd : cs.Nodup)
    (hcs_ok : ∀ c ∈ cs, c ≠ [] ∧ NonAdj c ∧ ∀ d ∈ c, d.1 < b)
    (ps : List (Pair (List SDigit))) (us : List (Block (List SDigit)))
    (hdist_tab : ∀ p ∈ ps, UnsignedSuppReady a (1 + 2 ^ (b * p.dist)) 1 [0, b * p.dist] ∧ 0 < p.dist)
    (hp_in : ∀ p ∈ ps, p.color ∈ cs)
    (hu_in : ∀ u ∈ us, u.color ∈ cs)
    (hnd : ((pairsToBlocks ps ++ us).map Block.pos).Nodup)
    (hplen : ps.length ≤ N) (hulen : us.length ≤ N)
    (hlt_W : ∀ t ∈ (pairsToBlocks ps ++ us).map Block.pos, b * t < W) :
    ∃ (a' : UnsignedSuppPlan) (groups : List (List SDigit × List GroupWire)),
      UnsignedSuppTimed (2 ^ W - 1) a' ∧ a ⊆ a' ∧
      a'.length ≤ a.length + ps.length + us.length ∧
      groups.length = cs.length ∧
      (∀ g ∈ groups, g.1 ∈ cs ∧ g.2.length ≤ 2 * (N.log2 + 1) ∧
        g.2.flatMap GroupWire.ts ⊆ (pairsToBlocks ps ++ us).map Block.pos ∧
        ∀ o ∈ g.2, GroupValidSupp b a' o ∧ o.ts.length = 2 ^ o.level) ∧
      (groups.flatMap (fun g => g.2.flatMap GroupWire.ts)).Nodup ∧
      (groups.flatMap (fun g =>
        (g.2.flatMap GroupWire.ts).flatMap (fun t => shiftNAF (b * t) g.1))).Perm
        (sblocksToDigits b (pairsToBlocks ps ++ us)) := by
  induction cs generalizing a ps us with
  | nil =>
    have hp0 : ps = [] := by
      cases ps with
      | nil => rfl
      | cons p _ => exfalso; exact absurd (hp_in p (List.mem_cons_self ..)) (by simp)
    have hu0 : us = [] := by
      cases us with
      | nil => rfl
      | cons u _ => exfalso; exact absurd (hu_in u (List.mem_cons_self ..)) (by simp)
    subst hp0; subst hu0
    exact ⟨a, [], ok, fun _ h => h, by simp, by simp, by simp, by simp, by simp [sblocksToDigits]⟩
  | cons c rest ih =>
    have hnd_c := List.nodup_cons.mp hcs_nd
    let p_c := ps.filter (fun p => decide (p.color = c))
    let p_r := ps.filter (fun p => !decide (p.color = c))
    let u_c := us.filter (fun u => decide (u.color = c))
    let u_r := us.filter (fun u => !decide (u.color = c))
    have hp_perm : (p_c ++ p_r).Perm ps := List.filter_append_perm _ ps
    have hu_perm : (u_c ++ u_r).Perm us := List.filter_append_perm _ us
    have hblk_perm : ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).Perm
        (pairsToBlocks ps ++ us) := by
      have hp_b : (pairsToBlocks p_c ++ pairsToBlocks p_r).Perm (pairsToBlocks ps) := by
        rw [← pairsToBlocks_append]; exact perm_flatMap_s Pair.toBlocks hp_perm
      have hmid : (u_c ++ pairsToBlocks p_r).Perm (pairsToBlocks p_r ++ u_c) := List.perm_append_comm
      have hr : ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).Perm
          ((pairsToBlocks p_c ++ pairsToBlocks p_r) ++ (u_c ++ u_r)) := by
        have h1 : ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).Perm
            (pairsToBlocks p_c ++ ((u_c ++ pairsToBlocks p_r) ++ u_r)) := by
          simp only [List.append_assoc]; exact .refl _
        have h2 : (pairsToBlocks p_c ++ ((pairsToBlocks p_r ++ u_c) ++ u_r)).Perm
            ((pairsToBlocks p_c ++ pairsToBlocks p_r) ++ (u_c ++ u_r)) := by
          simp only [List.append_assoc]; exact .refl _
        exact h1.trans (((hmid.append_right u_r).append_left _).trans h2)
      exact hr.trans (hp_b.append hu_perm)
    have hnd_split := (hblk_perm.symm.map Block.pos).nodup hnd
    rw [List.map_append, List.nodup_append] at hnd_split
    have hp_len_split : p_c.length + p_r.length = ps.length := by
      have := hp_perm.length_eq; rwa [List.length_append] at this
    have hu_len_split : u_c.length + u_r.length = us.length := by
      have := hu_perm.length_eq; rwa [List.length_append] at this
    have hlt_c : ∀ t ∈ (pairsToBlocks p_c ++ u_c).map Block.pos, b * t < W := fun t ht =>
      hlt_W t ((hblk_perm.map Block.pos).mem_iff.mp (by rw [List.map_append]; exact List.mem_append_left _ ht))
    have hlt_r : ∀ t ∈ (pairsToBlocks p_r ++ u_r).map Block.pos, b * t < W := fun t ht =>
      hlt_W t ((hblk_perm.map Block.pos).mem_iff.mp (by rw [List.map_append]; exact List.mem_append_right _ ht))
    obtain ⟨a1, outs_c, ok1, sub1, cost1, olen_c, oval_c, operm_c⟩ :=
      build_scolor_groups_supp (W := W) (N := N) hb p_c u_c ok
        (fun p hp => hdist_tab p (List.mem_filter.mp hp).1) hnd_split.1 (by omega) (by omega) hlt_c
    have hdist_r : ∀ p ∈ p_r,
        UnsignedSuppReady a1 (1 + 2 ^ (b * p.dist)) 1 [0, b * p.dist] ∧ 0 < p.dist := fun p hp =>
      have h := hdist_tab p (List.mem_filter.mp hp).1
      ⟨h.1.mono sub1, h.2⟩
    have hp_r_in : ∀ p ∈ p_r, p.color ∈ rest := fun p hp => by
      have hm := List.mem_filter.mp hp
      have hne : p.color ≠ c := by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hm.2
      exact (List.mem_cons.mp (hp_in p hm.1)).resolve_left hne
    have hu_r_in : ∀ u ∈ u_r, u.color ∈ rest := fun u hu => by
      have hm := List.mem_filter.mp hu
      have hne : u.color ≠ c := by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hm.2
      exact (List.mem_cons.mp (hu_in u hm.1)).resolve_left hne
    obtain ⟨a2, groups_r, ok2, sub2, cost2, glen_r, gval_r, gnd_r, gsupp_r⟩ :=
      ih a1 ok1 hnd_c.2 (fun x hx => hcs_ok x (List.mem_cons_of_mem _ hx))
        p_r u_r hdist_r hp_r_in hu_r_in hnd_split.2.1 (by omega) (by omega) hlt_r
    have hblk_col_c : ∀ bl ∈ pairsToBlocks p_c ++ u_c, bl.color = c := by
      intro bl hbl
      rcases List.mem_append.mp hbl with h | h
      · obtain ⟨p, hp, hbp⟩ := List.mem_flatMap.mp h
        have hpc := of_decide_eq_true (List.mem_filter.mp hp).2
        unfold Pair.toBlocks at hbp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbp
        rcases hbp with rfl | rfl <;> exact hpc
      · exact of_decide_eq_true (List.mem_filter.mp h).2
    have hsupp_c : ((outs_c.flatMap GroupWire.ts).flatMap (fun t => shiftNAF (b * t) c)).Perm
        (sblocksToDigits b (pairsToBlocks p_c ++ u_c)) := by
      have hp1 := perm_flatMap_s (fun t => shiftNAF (b * t) c) operm_c
      have hp2 : (((pairsToBlocks p_c ++ u_c).map Block.pos).flatMap (fun t => shiftNAF (b * t) c)) =
          sblocksToDigits b (pairsToBlocks p_c ++ u_c) := by
        unfold sblocksToDigits
        rw [List.flatMap_map]
        have haux : ∀ bs : List (Block (List SDigit)), (∀ bl ∈ bs, bl.color = c) →
            bs.flatMap (fun bl => shiftNAF (b * bl.pos) c) =
            bs.flatMap (fun bl => shiftNAF (b * bl.pos) bl.color) := by
          intro bs hbs
          induction bs with
          | nil => simp
          | cons bl rr ihb =>
            simp only [List.flatMap_cons]
            rw [hbs bl (List.mem_cons_self ..),
              ihb (fun x hx => hbs x (List.mem_cons_of_mem _ hx))]
        exact haux (pairsToBlocks p_c ++ u_c) hblk_col_c
      rw [← hp2]; exact hp1
    have hr_sub_pos : groups_r.flatMap (fun g => g.2.flatMap GroupWire.ts) ⊆
        (pairsToBlocks p_r ++ u_r).map Block.pos := by
      intro t ht
      obtain ⟨g, hg, htg⟩ := List.mem_flatMap.mp ht
      exact (gval_r g hg).2.2.1 htg
    refine ⟨a2, (c, outs_c) :: groups_r, ok2, fun _ h => sub2 (sub1 h), by omega,
      by simp [glen_r], ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · refine ⟨List.mem_cons_self .., olen_c, ?_, fun o ho => ⟨(oval_c o ho).1.mono sub2, (oval_c o ho).2⟩⟩
        intro t ht
        have ht' : t ∈ ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).map Block.pos := by
          rw [List.map_append]; exact List.mem_append_left _ (operm_c.mem_iff.mp ht)
        exact (hblk_perm.map Block.pos).mem_iff.mp ht'
      · have h := gval_r g hmem
        refine ⟨List.mem_cons_of_mem _ h.1, h.2.1, ?_, h.2.2.2⟩
        intro t ht
        have ht' : t ∈ ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).map Block.pos := by
          rw [List.map_append]; exact List.mem_append_right _ (h.2.2.1 ht)
        exact (hblk_perm.map Block.pos).mem_iff.mp ht'
    · simp only [List.flatMap_cons, List.nodup_append]
      exact ⟨operm_c.symm.nodup hnd_split.1, gnd_r,
        fun x hx y hy => hnd_split.2.2 x (operm_c.mem_iff.mp hx) y (hr_sub_pos hy)⟩
    · simp only [List.flatMap_cons]
      have hperm_sd : (sblocksToDigits b (pairsToBlocks p_c ++ u_c) ++
          sblocksToDigits b (pairsToBlocks p_r ++ u_r)).Perm
          (sblocksToDigits b (pairsToBlocks ps ++ us)) := by
        unfold sblocksToDigits; rw [← List.flatMap_append]; exact perm_flatMap_s _ hblk_perm
      exact (hsupp_c.append gsupp_r).trans hperm_sd

/-- Signed NAF per-gate disjoint-support construction for every positive odd `x < 2^w`. -/
theorem exact_signed_supp_odd {x w b D : Nat} (odd : x % 2 = 1) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let W := w + 1
    let N := ceilQuot W b
    ∃ (a : SignedSuppPlan) (supp : List SDigit) (p u : Nat),
      SignedSuppAtMost (2 ^ W) (rank (nafWt x)) x a supp ∧
      supp.Perm (toNAF x) ∧
      2 * p + u ≤ N ∧
      u ≤ 2 * 2 ^ b * ceilQuot N D ∧
      a.length ≤ D + p + u + 4 * 2 ^ b * b * (N.log2 + 1) := by
  let W := w + 1
  let N := ceilQuot W b
  have hnaf_ev := toNAF_eval x
  have hnaf_na := toNAF_nonAdj x
  have hnaf_pos : ∀ t ∈ toNAF x, t.1 < b * N := by
    intro t ht
    have h1 := toNAF_pos_bound (Nat.le_of_lt hw) t ht
    have h2 : W ≤ b * N := by rw [Nat.mul_comm]; exact cover_ceil hb W
    omega
  have hnaf_W : ∀ t ∈ toNAF x, t.1 < W := fun t ht => by
    have := toNAF_pos_bound (Nat.le_of_lt hw) t ht; omega
  obtain ⟨hbrng, hbnd, hblen, hbsd_perm⟩ := extractSBlocks_spec (b := b) (N := N) hb hnaf_na hnaf_pos
  let blocks := extractSBlocks b N (toNAF x)
  have hblock_pos_W : ∀ bl ∈ blocks, b * bl.pos < W := by
    intro bl hbl
    have hne := (hbrng bl hbl).2.1
    cases hc : bl.color with
    | nil => contradiction
    | cons d _ =>
      have hmem : (d.1 + b * bl.pos, d.2) ∈ sblocksToDigits b blocks :=
        List.mem_flatMap.mpr ⟨bl, hbl, by rw [hc]; simp [shiftNAF]⟩
      have hlt := hnaf_W _ (hbsd_perm.mem_iff.mp hmem)
      omega
  have hcolors_bound : ∀ (l : List (Block (List SDigit))),
      (l.map Block.color).Nodup → l ⊆ blocks → l.length ≤ 2 ^ (b + 1) - 1 := by
    intro l hlnd hlsub
    simpa using naf_colors_le (b := b) (l.map Block.color) hlnd
      (fun p hp => by obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp hp; exact (hbrng bl (hlsub hbl)).2.1)
      (fun p hp => by obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp hp; exact (hbrng bl (hlsub hbl)).2.2.1)
      (fun p hp => by obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp hp; exact (hbrng bl (hlsub hbl)).2.2.2)
  let res := pairAll D (ceilQuot N D) blocks
  let ps := res.1; let us := res.2
  have hpair : GlobalPairing D (2 ^ (b + 1) - 1) blocks ps us (ceilQuot N D) :=
    pairAll_ceil blocks hD (fun bl hbl => (hbrng bl hbl).1) hbnd hcolors_bound
  let cs := dedupS (blocks.map Block.color)
  have hcs_spec := dedupS_spec (blocks.map Block.color)
  have hcs_ok : ∀ c ∈ cs, c ≠ [] ∧ NonAdj c ∧ ∀ d ∈ c, d.1 < b := fun c hc => by
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp ((hcs_spec.2 c).mp hc)
    exact (hbrng bl hbl).2
  have hcs_len : cs.length ≤ 2 ^ (b + 1) - 1 :=
    naf_colors_le cs hcs_spec.1 (fun c hc => (hcs_ok c hc).1)
      (fun c hc => (hcs_ok c hc).2.1) (fun c hc => (hcs_ok c hc).2.2)
  let ds := dedupS (ps.map Pair.dist)
  have hds_spec := dedupS_spec (ps.map Pair.dist)
  have hds_rng : ∀ d ∈ ds, 0 < d ∧ d < D := fun d hd => by
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ((hds_spec.2 d).mp hd)
    exact hpair.distBound pr hpr
  have hds_len : ds.length ≤ D - 1 := dist_list_le_s hds_spec.1 hds_rng
  have hW_ge_2 : 2 ≤ W := by
    have : 1 ≤ w := by cases w with | zero => rw [Nat.pow_zero] at hw; omega | succ _ => omega
    omega
  have hds_lim : ∀ d ∈ ds, 1 + 2 ^ (b * d) ≤ 2 ^ W - 1 := by
    intro d hd
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ((hds_spec.2 d).mp hd)
    have hhi_mem : (⟨pr.lo + pr.dist, pr.color⟩ : Block (List SDigit)) ∈ blocks :=
      hpair.perm.mem_iff.mp (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
    have hlt_W : b * (pr.lo + pr.dist) < W := hblock_pos_W _ hhi_mem
    have hbd_lt : b * pr.dist < W := by
      have := Nat.mul_le_mul_left b (Nat.le_add_left pr.dist pr.lo); omega
    have hpow_le : 2 ^ (b * pr.dist) ≤ 2 ^ (W - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_W : 2 ^ W = 2 * 2 ^ (W - 1) := by
      calc 2 ^ W = 2 ^ ((W - 1) + 1) := by congr 1
        _ = 2 * 2 ^ (W - 1) := by rw [Nat.pow_succ]; omega
    have hpos_W1 : 2 ≤ 2 ^ (W - 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨a0, ok0, len0, tab0⟩ := buildDistTableSupp ds (fun d hd => (hds_rng d hd).1) hds_lim hb
  have hdist_tab : ∀ pr ∈ ps,
      UnsignedSuppReady a0 (1 + 2 ^ (b * pr.dist)) 1 [0, b * pr.dist] ∧ 0 < pr.dist := fun pr hpr => by
    have hm : pr.dist ∈ ds := (hds_spec.2 pr.dist).mpr (List.mem_map_of_mem hpr)
    exact ⟨tab0 pr.dist hm, (hds_rng pr.dist hm).1⟩
  have hp_in : ∀ pr ∈ ps, pr.color ∈ cs := fun pr hpr =>
    (hcs_spec.2 pr.color).mpr (List.mem_map_of_mem (hpair.perm.mem_iff.mp
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_self ..⟩))))
  have hu_in : ∀ bl ∈ us, bl.color ∈ cs := fun bl hbl =>
    (hcs_spec.2 bl.color).mpr (List.mem_map_of_mem (hpair.perm.mem_iff.mp (List.mem_append_right _ hbl)))
  have hlt_W_all : ∀ t ∈ (pairsToBlocks ps ++ us).map Block.pos, b * t < W := fun t ht => by
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp ht
    exact hblock_pos_W bl (hpair.perm.mem_iff.mp hbl)
  have hcnt : 2 * ps.length + us.length ≤ N := by rw [hpair.countEq]; exact hblen
  obtain ⟨a1, groups, ok1, _, cost1, glen, gvalid, gnd, gsupp⟩ :=
    compile_all_scolors_supp (W := W) (N := N) hb a0 ok0 cs hcs_spec.1 hcs_ok ps us
      hdist_tab hp_in hu_in hpair.posNodup (by omega) (by omega) hlt_W_all
  let sa1 : SignedSuppPlan := embedSuppPlan a1
  have hcap_lt : 2 ^ W - 1 < 2 ^ W := by have : 0 < 2 ^ W := Nat.pow_pos (by decide); omega
  have hsok1 : SignedSuppTimed (2 ^ W) sa1 := embed_supp_timed ok1 hcap_lt
  have hsalen1 : sa1.length = a1.length := embedSuppPlan_length a1
  have htrans_all : ∀ (gs : List (List SDigit × List GroupWire)),
      (∀ g ∈ gs, g.1 ∈ cs ∧ g.2.length ≤ 2 * (N.log2 + 1) ∧
        g.2.flatMap GroupWire.ts ⊆ (pairsToBlocks ps ++ us).map Block.pos ∧
        ∀ o ∈ g.2, GroupValidSupp b a1 o ∧ o.ts.length = 2 ^ o.level) →
      (gs.flatMap (fun g => g.2.flatMap GroupWire.ts)).Nodup →
      ∃ pkts : List SBitPacket,
        SBitBinSupp W sa1 pkts ∧
        pkts.length ≤ gs.length * (2 * (N.log2 + 1) * b) ∧
        (pkts.map SBitPacket.bit).Nodup ∧
        (∀ e ∈ pkts.map SBitPacket.bit,
          ∃ t ∈ gs.flatMap (fun g => g.2.flatMap GroupWire.ts), ∃ r < b, e = b * t + r) ∧
        (pkts.flatMap SBitPacket.supp).Perm
          (gs.flatMap (fun g => (g.2.flatMap GroupWire.ts).flatMap (fun t => shiftNAF (b * t) g.1))) ∧
        sbitCash SBitPacket.room pkts =
          (gs.flatMap (fun g => (g.2.flatMap GroupWire.ts).flatMap (fun t => shiftNAF (b * t) g.1))).length := by
    intro gs
    induction gs with
    | nil =>
      intro _ _
      exact ⟨[], by simp [SBitBinSupp], by simp, by simp, by simp, .refl _, by simp⟩
    | cons g rest ihg =>
      intro hgv hgd
      simp only [List.flatMap_cons, List.nodup_append] at hgd
      have hg := hgv g (List.mem_cons_self ..)
      have hc_ok := hcs_ok g.1 hg.1
      have hvalid_o : ∀ o ∈ g.2,
          o.minPos ∈ o.ts ∧ (∀ t ∈ o.ts, o.minPos ≤ t) ∧ o.ts.Nodup ∧
          groupSum b o.ts = 2 ^ (b * o.minPos) * o.val ∧ o.ts.length = 2 ^ o.level ∧
          SignedSuppReady sa1 o.val o.level ((groupWireSupp b o).map (fun e => (e, false))) ∧
          o.val < 2 ^ W := by
        intro o ho
        obtain ⟨hv, hlen_o⟩ := hg.2.2.2 o ho
        have hsr := embed_supp_ready hv.2.2.2.1
        have hv_bd : o.val ≤ 2 ^ W - 1 := by
          rcases hv.2.2.2.1.forget with ⟨_, eq1 | ⟨row, hmem, hev, _⟩⟩
          · rw [eq1]
            have h4 : 4 ≤ 2 ^ W := by
              calc 4 = 2 ^ 2 := by decide
                _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW_ge_2
            omega
          · have := ok1.forget.legal.gates row.1 (List.mem_map_of_mem hmem)
            rw [← hev]; exact this.2.2.1
        exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2, hlen_o, hsr, by omega⟩
      obtain ⟨pkts_g, pbin_g, plen_g, pnd_g, pbit_g, psupp_g, proom_g⟩ :=
        transpose_signed_groups_supp hb sa1 g.1 g.2 hc_ok.2.1 hc_ok.2.2 hvalid_o hgd.1
      obtain ⟨pkts_r, pbin_r, plen_r, pnd_r, pbit_r, psupp_r, proom_r⟩ :=
        ihg (fun x hx => hgv x (List.mem_cons_of_mem _ hx)) hgd.2.1
      have hdis_gr : ∀ e1 ∈ pkts_g.map SBitPacket.bit,
          ∀ e2 ∈ pkts_r.map SBitPacket.bit, e1 ≠ e2 := by
        intro e1 h1 e2 h2 heq
        obtain ⟨t1, ht1, r1, hr1, rfl⟩ := pbit_g e1 h1
        obtain ⟨t2, ht2, r2, hr2, rfl⟩ := pbit_r e2 h2
        have hteq : t1 = t2 := by
          have hd1 := mul_add_div_s hb hr1 (x := t1)
          have hd2 := mul_add_div_s hb hr2 (x := t2)
          rw [← hd1, ← hd2, heq]
        exact hgd.2.2 t1 ht1 t2 ht2 hteq
      have hclen_le_b : g.1.length ≤ b := by
        have hmono : ∀ {u : SDigit} {ls' : List SDigit}, NonAdj (u :: ls') → ∀ v ∈ ls', u.1 < v.1 := by
          intro u ls' hna'
          induction ls' generalizing u with
          | nil => simp
          | cons w wr ihw =>
            cases hna' with
            | cons g' tl' =>
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · omega
              · have := ihw tl' v hv'; omega
        have hnd_pos : (g.1.map Prod.fst).Nodup := by
          have haux : ∀ ls : List SDigit, NonAdj ls → (ls.map Prod.fst).Nodup := by
            intro ls hna
            induction hna with
            | nil => simp
            | single _ => simp
            | @cons x y rr gap tl iht =>
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, iht⟩
              intro hm; obtain ⟨z, hz, heq⟩ := List.mem_map.mp hm
              have := hmono (.cons gap tl) z hz; omega
          exact haux g.1 hc_ok.2.1
        have hsub : g.1.map Prod.fst ⊆ List.range b := fun p hp => by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
          exact List.mem_range.mpr (hc_ok.2.2 d hd)
        simpa using hnd_pos.length_le_of_subset hsub
      have hplen_g' : pkts_g.length ≤ 2 * (N.log2 + 1) * b := by
        rw [plen_g]; exact Nat.mul_le_mul hg.2.1 hclen_le_b
      have hsupp_len_g : (g.2.flatMap GroupWire.ts).length * g.1.length =
          ((g.2.flatMap GroupWire.ts).flatMap (fun t => shiftNAF (b * t) g.1)).length := by
        clear pbin_g plen_g pnd_g pbit_g psupp_g proom_g pbin_r plen_r pnd_r pbit_r psupp_r proom_r
        induction (g.2.flatMap GroupWire.ts) with
        | nil => simp
        | cons t tr iht =>
          simp only [List.length_cons, List.flatMap_cons, List.length_append, shiftNAF,
            List.length_map, Nat.succ_mul, iht]
          omega
      refine ⟨pkts_g ++ pkts_r,
        fun p hp => (List.mem_append.mp hp).elim (pbin_g p) (pbin_r p),
        by rw [List.length_append, List.length_cons, Nat.succ_mul]; omega,
        by rw [List.map_append, List.nodup_append]; exact ⟨pnd_g, pnd_r, hdis_gr⟩,
        fun e he => by
          rw [List.map_append, List.mem_append] at he; rw [List.flatMap_cons]
          rcases he with h | h
          · obtain ⟨t, ht, r, hr, rfl⟩ := pbit_g e h; exact ⟨t, List.mem_append_left _ ht, r, hr, rfl⟩
          · obtain ⟨t, ht, r, hr, rfl⟩ := pbit_r e h; exact ⟨t, List.mem_append_right _ ht, r, hr, rfl⟩,
        by rw [List.flatMap_append, List.flatMap_cons]; exact psupp_g.append psupp_r,
        by rw [sbitCash_append, proom_g, proom_r, List.flatMap_cons, List.length_append,
            Nat.mul_comm g.1.length _, hsupp_len_g]⟩
  obtain ⟨pkts, pbin, plen, pnd, _, psupp, proom⟩ := htrans_all groups gvalid gnd
  have hsd_perm : (sblocksToDigits b (pairsToBlocks ps ++ us)).Perm (sblocksToDigits b blocks) :=
    perm_flatMap_s _ hpair.perm
  have hfull_perm : (pkts.flatMap SBitPacket.supp).Perm (toNAF x) :=
    psupp.trans (gsupp.trans (hsd_perm.trans hbsd_perm))
  have hsub_naf : SubNAF W (pkts.flatMap SBitPacket.supp) := by
    have hna_pos : ∀ ls : List SDigit, NonAdj ls → (∀ t ∈ ls, t.1 < W) → SubNAF W ls := by
      have hmono : ∀ {u : SDigit} {ls' : List SDigit}, NonAdj (u :: ls') → ∀ v ∈ ls', u.1 < v.1 := by
        intro u ls' hna'
        induction ls' generalizing u with
        | nil => simp
        | cons w wr ihw =>
          cases hna' with
          | cons g' tl' =>
            intro v hv; rcases List.mem_cons.mp hv with rfl | hv'
            · omega
            · have := ihw tl' v hv'; omega
      intro ls hna hlt
      refine ⟨hlt, ?_, ?_⟩
      · induction hna with
        | nil => simp
        | single _ => simp
        | @cons a c rr gap tl iht =>
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, iht (fun d hd => hlt d (List.mem_cons_of_mem _ hd))⟩
          intro hm; obtain ⟨z, hz, heq⟩ := List.mem_map.mp hm
          have := hmono (.cons gap tl) z hz; omega
      · intro a ha c hc hne
        have hpair_gap : ∀ ls' : List SDigit, NonAdj ls' →
            ∀ u ∈ ls', ∀ v ∈ ls', u ≠ v → u.1 + 2 ≤ v.1 ∨ v.1 + 2 ≤ u.1 := by
          intro ls' hna'
          induction hna' with
          | nil => simp
          | single _ => intro u hu v hv h; simp at hu hv; exact absurd (hu.trans hv.symm) h
          | @cons p q rr gap tl iht =>
            have hrest_ge : ∀ z ∈ q :: rr, p.1 + 2 ≤ z.1 := fun z hz =>
              (List.mem_cons.mp hz).elim (fun e => e ▸ gap) (fun hz' => by have := hmono tl z hz'; omega)
            intro u hu v hv hne'
            rcases List.mem_cons.mp hu with rfl | hu' <;>
              rcases List.mem_cons.mp hv with rfl | hv'
            · exact absurd rfl hne'
            · exact Or.inl (hrest_ge v hv')
            · exact Or.inr (hrest_ge u hu')
            · exact iht u hu' v hv' hne'
        exact hpair_gap ls hna a ha c hc hne
    exact (hna_pos (toNAF x) hnaf_na hnaf_W).perm hfull_perm.symm
  have hsum_eq : sbitSum pkts = (x : Int) := by
    have haux_sum : ∀ ps' : List SBitPacket, (∀ p ∈ ps', evalNAF p.supp = p.raw) →
        sbitSum ps' = evalNAF (ps'.flatMap SBitPacket.supp) := by
      intro ps' hps'
      induction ps' with
      | nil => simp [sbitSum, evalNAF]
      | cons p rr ihr =>
        rw [sbitSum_cons, List.flatMap_cons, evalNAF_append, hps' p (List.mem_cons_self ..),
          ihr (fun q hq => hps' q (List.mem_cons_of_mem _ hq))]
    rw [haux_sum pkts (fun p hp => (pbin p hp).2.1),
      show evalNAF (pkts.flatMap SBitPacket.supp) = evalNAF (toNAF x) from
        perm_sum_int_s (hfull_perm.map sdigitVal), hnaf_ev]
  have hroom_eq : sbitCash SBitPacket.room pkts = nafWt x := by
    rw [proom]; exact (psupp.symm.trans hfull_perm).length_eq
  obtain ⟨sa2, suppOut, hsok2, hready2, hpermOut, hcost2⟩ :=
    finish_sbits_supp hsok1 pbin pnd hsub_naf
      (by rw [hsum_eq]; omega) (by rw [hsum_eq]; simpa using odd)
      (by rw [hroom_eq]; exact rank_spec (nafWt x))
  rw [hsum_eq] at hready2
  simp only [Int.natAbs_natCast] at hready2
  obtain ⟨phys, htrim_le⟩ := signedSuppTrim hsok2 hready2
  have hcs_2b : cs.length ≤ 2 * 2 ^ b := by
    have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
    omega
  have hpkts_bd : pkts.length ≤ 4 * 2 ^ b * b * (N.log2 + 1) := by
    rw [glen] at plen
    have h1 := Nat.mul_le_mul_right (2 * (N.log2 + 1) * b) hcs_2b
    have h2 : (2 * 2 ^ b) * (2 * (N.log2 + 1) * b) = 4 * 2 ^ b * b * (N.log2 + 1) := by
      have h4 : 2 * 2 = 4 := rfl
      calc (2 * 2 ^ b) * (2 * (N.log2 + 1) * b)
          = (2 * 2) * 2 ^ b * b * (N.log2 + 1) := by ac_rfl
        _ = 4 * 2 ^ b * b * (N.log2 + 1) := by rw [h4]
    omega
  refine ⟨signedSuppClip (rank (nafWt x)) sa2, suppOut, ps.length, us.length, phys,
    hpermOut.trans hfull_perm, hcnt, ?_, ?_⟩
  · have : 2 ^ (b + 1) - 1 ≤ 2 * 2 ^ b := by
      have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
      omega
    exact Nat.le_trans hpair.singletonsBound (Nat.mul_le_mul_right _ this)
  · change (signedSuppClip (rank (nafWt x)) sa2).length ≤
      D + ps.length + us.length + 4 * 2 ^ b * b * (N.log2 + 1)
    omega

/-- Signed NAF per-gate disjoint-support construction for ALL `0 < x < 2^w` (odd or even). -/
theorem exact_signed_supp_all {x w b D : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let W := w + 1
    let N := ceilQuot W b
    ∃ (a : SignedSuppPlan) (t : Nat) (supp : List SDigit) (p u : Nat),
      SignedSuppOutput (2 ^ W) (rank (nafWt x)) x a t supp ∧
      2 * p + u ≤ N ∧
      u ≤ 2 * 2 ^ b * ceilQuot N D ∧
      a.length ≤ D + p + u + 4 * 2 ^ b * b * (N.log2 + 1) := by
  dsimp only
  let t := oddExp x
  let xOdd := oddPart x
  obtain ⟨a, suppOdd, p, u, hphys, _, hpu, hu, hlen⟩ :=
    exact_signed_supp_odd (oddPart_odd hx) (oddPart_lt_pow hw) hb hD
  have hwt : nafWt xOdd = nafWt x := nafWt_oddPart x
  rw [hwt] at hphys
  exact ⟨a, t, shiftNAF t suppOdd, p, u, ⟨xOdd, suppOdd, oddDecomp_eq x, rfl, hphys⟩,
    hpu, hu, hlen⟩

/-- Signed NAF per-gate disjoint-support asymptotic-threshold theorem for ALL `0 < x < 2^w`. -/
theorem exact_signed_supp_asymp {x w : Nat} (hx : 0 < x) (hw : x < 2 ^ w)
    (hL_big : 256 ≤ (w + 1).log2) :
    let W := w + 1
    let L := W.log2
    let h := rank L
    ∃ (a : SignedSuppPlan) (t : Nat) (supp : List SDigit),
      SignedSuppOutput (2 ^ W) (rank (nafWt x)) x a t supp ∧
      2 * (L * L) * a.length ≤ L * W + 34 * W * h := by
  dsimp only
  let W := w + 1
  let L := W.log2
  let h := rank L
  let b := L - 4 * h
  let D := W / (L * L)
  have h8h : 8 * h ≤ L := eight_mul_rank_le L hL_big
  have hb_pos : 0 < b := by
    change 256 ≤ L at hL_big
    omega
  have hD_pos : 0 < D := by
    have hL_pow : 2 ^ L ≤ W := Nat.log2_self_le (by
      intro hz; have : L = 0 := by change W.log2 = 0; rw [hz]; simp
      omega)
    have hL2 : L * L ≤ 2 ^ L := by
      have hr : L ≤ 2 ^ h := rank_spec L
      have h2 : L * L ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul hr hr
      rw [← Nat.pow_add] at h2
      exact Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.div_pos (Nat.le_trans hL2 hL_pow) (Nat.mul_pos (by omega) (by omega))
  obtain ⟨a, t, supp, p, u, hphys, hpu, hu, hlen⟩ :=
    exact_signed_supp_all hx hw hb_pos hD_pos
  have hu' : u ≤ 4 * 2 ^ b * ceilQuot (ceilQuot W b) D :=
    Nat.le_trans hu (Nat.mul_le_mul_right _ (by omega : 2 * 2 ^ b ≤ 4 * 2 ^ b))
  have hbound := exact_transpose_cost_bound (W := W) (K := 4) (p := p) (u := u)
    hL_big (by decide) hpu hu'
  have hmul_len : 2 * (L * L) * a.length ≤
      2 * (L * L) * (D + p + u + 4 * 2 ^ b * b * ((ceilQuot W b).log2 + 1)) :=
    Nat.mul_le_mul_left _ hlen
  exact ⟨a, t, supp, hphys, Nat.le_trans hmul_len hbound⟩

#print axioms UnsignedSuppTimed.forget
#print axioms UnsignedSuppTimed.sound
#print axioms UnsignedSuppTimed.all_gates_disjoint
#print axioms UnsignedSuppOutput.forget
#print axioms UnsignedSuppOutput.eval
#print axioms UnsignedSuppOutput.to_posDyadic
#print axioms finish_supp_bits
#print axioms build_uniform_pow2_groups_supp
#print axioms exact_unsigned_supp_odd
#print axioms exact_unsigned_supp_all
#print axioms exact_unsigned_supp_asymp
#print axioms SignedGate.eval_orient
#print axioms SignedGate.xor_outNeg_orient
#print axioms SignedSuppTimed.forget
#print axioms SignedSuppTimed.sound
#print axioms SignedSuppTimed.all_gates_disjoint
#print axioms SignedSuppOutput.forget
#print axioms SignedSuppOutput.eval
#print axioms SignedSuppOutput.to_signedDyadic
#print axioms embed_supp_timed
#print axioms finish_sbits_supp
#print axioms exact_signed_supp_odd
#print axioms exact_signed_supp_all
#print axioms exact_signed_supp_asymp

end Shift.Exact
