import SuDepthReview
import AgExactPairs

/-!
# A01 Unsigned Exact Minimum Depth (exact-transpose)

For every positive odd `x < 2^w`, this module constructs an explicit
addition-only, positive-odd normalized, strictly left-shifted circuit
(`Shift.Positive.AtMost x (rank (wt x)) a`) attaining the **exact**
per-target minimum depth `rank (wt x) = ceil(log₂ (wt x))` with NO `+1`
slack and gate count

  `a.length ≤ D + p + u + 2 * (2^b - 1) * b * (N.log2 + 1)`

where `N = ceilQuot w b`, `2 * p + u ≤ N`, and
`u ≤ (2^b - 1) * ceilQuot N D`.

Choosing `b = L - 4*h` and `D = w / L^2` (`L = w.log2`, `h = rank L`)
yields `w / (2*L) + O(w * h / L^2)` (explicit finite inequality proven
below without floating point or external libraries).
-/
namespace Shift.Exact

open Shift.Positive

/-! ## 0. Small Std helpers (Lean 4.36.0) -/

private theorem perm_sum_eq {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

private theorem perm_flatMap {α β : Type} (f : α → List β) {l r : List α} (p : l.Perm r) :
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

private theorem flatMap_assoc {α β γ : Type} (xs : List α) (f : α → List β) (g : β → List γ) :
    (xs.flatMap f).flatMap g = xs.flatMap (fun a => (f a).flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.flatMap_append, ih]

private theorem log2_le_of_le {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases hm : m = 0
  · subst hm; simp
  have hn : n ≠ 0 := by omega
  exact (Nat.le_log2 hn).mpr (Nat.le_trans (Nat.log2_self_le hm) h)

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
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

private theorem mul_add_div_eq {b x u : Nat} (hb : 0 < b) (hu : u < b) :
    (b * x + u) / b = x := by
  rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hu, Nat.add_zero]

/-! ## 1. Bit-indexed packets and exact dyadic prefix merge -/

structure BitPacket where
  bit : Nat
  raw : Nat
  level : Nat
deriving Repr, DecidableEq

def BitPacket.room (p : BitPacket) : Nat := 2 ^ p.level

def bitCash (f : BitPacket → Nat) (l : List BitPacket) : Nat := (l.map f).sum

@[simp] theorem bitCash_nil (f : BitPacket → Nat) : bitCash f [] = 0 := rfl

@[simp] theorem bitCash_cons (f : BitPacket → Nat) (p : BitPacket) (l : List BitPacket) :
    bitCash f (p :: l) = f p + bitCash f l := by simp [bitCash]

@[simp] theorem bitCash_append (f : BitPacket → Nat) (l r : List BitPacket) :
    bitCash f (l ++ r) = bitCash f l + bitCash f r := by simp [bitCash]

theorem bitCash_perm {l r : List BitPacket} (f : BitPacket → Nat) (p : l.Perm r) :
    bitCash f l = bitCash f r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [bitCash_cons, ih]
  | swap _ _ _ => simp only [bitCash_cons]; omega
  | trans _ _ i j => exact i.trans j

def BitServes (a : Plan) (p : BitPacket) : Prop :=
  ∃ u : Nat, Ready a u p.level ∧ p.raw = 2 ^ p.bit * u

theorem BitServes.mono {a c : Plan} {p : BitPacket} (h : BitServes a p) (sub : a ⊆ c) :
    BitServes c p := by
  obtain ⟨u, hu, eq⟩ := h
  exact ⟨u, hu.mono sub, eq⟩

def BitBin (a : Plan) (l : List BitPacket) : Prop := ∀ p ∈ l, BitServes a p

theorem BitBin.mono {a c : Plan} {l : List BitPacket} (h : BitBin a l) (sub : a ⊆ c) :
    BitBin c l := fun p hp => (h p hp).mono sub

theorem BitServes.exit {a : Plan} {p : BitPacket} (h : BitServes a p) (odd : p.raw % 2 = 1) :
    Ready a p.raw p.level := by
  obtain ⟨u, hu, eq⟩ := h
  rw [odd_shift_zero odd eq, Nat.pow_zero, Nat.one_mul] at eq
  rw [eq]
  exact hu

private theorem join_bit_packets {cap : Nat} {a : Plan} {p q : BitPacket}
    (ok : Timed cap a) (hp : BitServes a p) (hq : BitServes a q)
    (ne : p.bit ≠ q.bit) (lim : p.raw + q.raw ≤ cap) :
    ∃ (z : BitPacket) (row : Gate × Nat),
      Timed cap (row :: a) ∧ BitServes (row :: a) z ∧
      z.raw = p.raw + q.raw ∧ z.level = max p.level q.level + 1 ∧
      (z.bit = p.bit ∨ z.bit = q.bit) := by
  obtain ⟨u, hu, eu⟩ := hp
  obtain ⟨v, hv, ev⟩ := hq
  let d := max p.level q.level
  obtain ⟨g, hg, ready, eq⟩ := combine (d := d) ok
    (hu.later (Nat.le_max_left _ _)) (hv.later (Nat.le_max_right _ _)) eu ev ne lim
  by_cases hlt : p.bit < q.bit
  · rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at eq
    exact ⟨⟨p.bit, p.raw + q.raw, d + 1⟩, (g, d + 1), hg, ⟨g.val, ready, eq⟩,
      rfl, rfl, Or.inl rfl⟩
  · rw [Nat.min_eq_right (by omega)] at eq
    exact ⟨⟨q.bit, p.raw + q.raw, d + 1⟩, (g, d + 1), hg, ⟨g.val, ready, eq⟩,
      rfl, rfl, Or.inr rfl⟩

private theorem least_bit {l : List BitPacket} (ne : l ≠ []) :
    ∃ p r, l.Perm (p :: r) ∧ ∀ q ∈ r, p.level ≤ q.level := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    by_cases hl : l = []
    · subst l
      exact ⟨p, [], .refl _, by simp⟩
    obtain ⟨q, r, perm, min⟩ := ih hl
    by_cases h : p.level ≤ q.level
    · refine ⟨p, q :: r, perm.cons p, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hr
      · exact h
      · exact Nat.le_trans h (min _ hr)
    · refine ⟨q, p :: r, (perm.cons p).trans (List.Perm.swap _ _ _), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hr
      · omega
      · exact min _ hr

private theorem divides_bit {n : Nat} {l : List BitPacket}
    (le : ∀ p ∈ l, n ≤ p.level) : 2 ^ n ∣ bitCash BitPacket.room l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [bitCash_cons]
    exact Nat.dvd_add (Nat.pow_dvd_pow _ (le p (List.mem_cons_self ..)))
      (ih (fun q hq => le _ (List.mem_cons_of_mem _ hq)))

private theorem budget_step_bit {d : Nat} {p q z : BitPacket} {r : List BitPacket}
    (h : bitCash BitPacket.room (p :: q :: r) ≤ 2 ^ d)
    (min1 : p.level ≤ q.level) (min2 : ∀ x ∈ r, q.level ≤ x.level)
    (eq : z.level = max p.level q.level + 1) :
    bitCash BitPacket.room (z :: r) ≤ 2 ^ d := by
  have pos : 0 < 2 ^ p.level := Nat.pow_pos (by decide)
  simp only [bitCash_cons, BitPacket.room] at h ⊢
  rw [eq, Nat.max_eq_right min1, Nat.pow_succ]
  have le : q.level ≤ d :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  obtain ⟨m, hm⟩ := divides_bit min2
  obtain ⟨n, hn⟩ := Nat.pow_dvd_pow 2 le
  have less : m + 1 < n := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ q.level)
    rw [Nat.mul_succ]
    omega
  have enough := Nat.mul_le_mul_left (2 ^ q.level) (show m + 2 ≤ n by omega)
  rw [Nat.mul_add] at enough
  omega

private theorem finish_bits_aux {d cap : Nat} {a : Plan} {l : List BitPacket}
    (fuel : Nat) (hf : l.length ≤ fuel)
    (ok : Timed cap a) (all : BitBin a l)
    (dist : (l.map BitPacket.bit).Nodup) (lim : bitCash BitPacket.raw l ≤ cap)
    (odd : bitCash BitPacket.raw l % 2 = 1) (budget : bitCash BitPacket.room l ≤ 2 ^ d) :
    ∃ c : Plan, Timed cap c ∧ Ready c (bitCash BitPacket.raw l) d ∧
      c.length + 1 ≤ a.length + l.length := by
  induction fuel generalizing a l with
  | zero =>
    have : l = [] := by simpa using hf
    simp [this] at odd
  | succ n ih =>
    have neu : l ≠ [] := by intro h; simp [h] at odd
    obtain ⟨p, s, perm, min1⟩ := least_bit neu
    by_cases last : s = []
    · subst s
      have av := all p (perm.mem_iff.mpr (List.mem_cons_self ..))
      have value : bitCash BitPacket.raw l = p.raw := by rw [bitCash_perm _ perm]; simp
      rw [value] at odd ⊢
      have room : bitCash BitPacket.room l = 2 ^ p.level := by
        rw [bitCash_perm _ perm]; simp [BitPacket.room]
      rw [room] at budget
      have count := perm.length_eq
      exact ⟨a, ok, (av.exit odd).later ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp budget),
        by rw [count]; simp⟩
    obtain ⟨q, r, rest, min2⟩ := least_bit last
    have pair := perm.trans (rest.cons p)
    have pq := min1 q (rest.mem_iff.mpr (List.mem_cons_self ..))
    have nd := (pair.map BitPacket.bit).nodup dist
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd
    have vals := bitCash_perm BitPacket.raw pair
    simp only [bitCash_cons] at vals
    have first := all p (pair.mem_iff.mpr (List.mem_cons_self ..))
    have second := all q (pair.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    obtain ⟨z, row, h, bz, val, lev, pos⟩ := join_bit_packets ok first second nd.1.1 (by omega)
    have bin : BitBin (row :: a) (z :: r) := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hr
      · exact bz
      · exact (all _ (pair.mem_iff.mpr (by simp [hr]))).mono (fun _ hu => List.mem_cons_of_mem _ hu)
    have nd' : ((z :: r).map BitPacket.bit).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      exact ⟨by rcases pos with e | e <;> rw [e]; exact nd.1.2; exact nd.2.1, nd.2.2⟩
    have val' : bitCash BitPacket.raw (z :: r) = bitCash BitPacket.raw l := by
      rw [bitCash_cons]; omega
    have size := pair.length_eq
    simp only [List.length_cons] at size
    rw [bitCash_perm _ pair] at budget
    obtain ⟨c, okc, ready, price⟩ := ih (l := z :: r) (by rw [List.length_cons]; omega)
      h bin nd' (by rw [val']; exact lim) (by rw [val']; exact odd)
      (budget_step_bit budget pq min2 lev)
    rw [val'] at ready
    simp only [List.length_cons] at price
    exact ⟨c, okc, ready, by omega⟩

theorem finish_bits {d cap : Nat} {a : Plan} {l : List BitPacket}
    (ok : Timed cap a) (all : BitBin a l)
    (dist : (l.map BitPacket.bit).Nodup) (lim : bitCash BitPacket.raw l ≤ cap)
    (odd : bitCash BitPacket.raw l % 2 = 1) (budget : bitCash BitPacket.room l ≤ 2 ^ d) :
    ∃ c : Plan, Timed cap c ∧ Ready c (bitCash BitPacket.raw l) d ∧
      c.length + 1 ≤ a.length + l.length :=
  finish_bits_aux l.length (Nat.le_refl _) ok all dist lim odd budget

/-! ## 2. Block extraction and bit positions of a color -/

def blockSum (b : Nat) (bs : List (Block Nat)) : Nat :=
  (bs.map (fun bl => 2 ^ (b * bl.pos) * bl.color)).sum

def blockWeight (bs : List (Block Nat)) : Nat :=
  (bs.map (fun bl => wt bl.color)).sum

def extractBlocks (b : Nat) : Nat → Nat → Nat → List (Block Nat)
  | _, 0, _ => []
  | i, n + 1, x =>
    let d := x % 2 ^ b
    let rest := extractBlocks b (i + 1) n (x / 2 ^ b)
    if d = 0 then rest else ⟨i, d⟩ :: rest

theorem extractBlocks_spec (b i n x : Nat) (hx : x < 2 ^ (b * n)) :
    let bs := extractBlocks b i n x
    (∀ bl ∈ bs, i ≤ bl.pos ∧ bl.pos < i + n ∧ 0 < bl.color ∧ bl.color < 2 ^ b) ∧
    (bs.map Block.pos).Nodup ∧
    bs.length ≤ n ∧
    blockSum b bs = 2 ^ (b * i) * x ∧
    blockWeight bs = wt x := by
  induction n generalizing i x with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at hx
    have : x = 0 := by omega
    subst x
    simp [extractBlocks, blockSum, blockWeight]
  | succ n ih =>
    have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide)
    have hdiv : x / 2 ^ b < 2 ^ (b * n) := by
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      rw [Nat.mul_succ, Nat.pow_add] at hx
      exact hx
    obtain ⟨hb, hnd, hlen, hsum, hwt⟩ := ih (i + 1) (x / 2 ^ b) hdiv
    dsimp only [extractBlocks]
    have hval : 2 ^ (b * i) * (x % 2 ^ b) + 2 ^ (b * (i + 1)) * (x / 2 ^ b) =
        2 ^ (b * i) * x := by
      rw [Nat.mul_succ b i, Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add]
      exact congrArg (2 ^ (b * i) * ·) (Nat.mod_add_div x (2 ^ b))
    have hmw : wt (x % 2 ^ b) + wt (x / 2 ^ b) = wt x := (wt_cut x b).symm
    by_cases hz : x % 2 ^ b = 0
    · simp only [hz, ite_true] at hval hmw ⊢
      refine ⟨?_, hnd, by omega, ?_, ?_⟩
      · intro bl hbl
        have := hb bl hbl
        exact ⟨by omega, by omega, this.2.2.1, this.2.2.2⟩
      · rw [hsum]; omega
      · rw [hwt]; simp only [wt_zero, Nat.zero_add] at hmw; exact hmw
    · simp only [hz, ite_false]
      refine ⟨?_, ?_, by simp; omega, ?_, ?_⟩
      · intro bl hbl
        rcases List.mem_cons.mp hbl with rfl | hmem
        · exact ⟨Nat.le_refl i, by dsimp; omega, Nat.pos_of_ne_zero hz, Nat.mod_lt _ hpos⟩
        · have := hb bl hmem
          exact ⟨by omega, by omega, this.2.2.1, this.2.2.2⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hm
        obtain ⟨bl, hbl, heq⟩ := List.mem_map.mp hm
        have := hb bl hbl
        dsimp only at heq
        omega
      · simp only [blockSum, List.map_cons, List.sum_cons] at hsum ⊢
        rw [hsum]; exact hval
      · simp only [blockWeight, List.map_cons, List.sum_cons] at hwt ⊢
        rw [hwt]; exact hmw

/-- Relative set bit positions `r < b` of a natural number `c`. -/
def bitPositions : Nat → Nat → Nat → List Nat
  | _, 0, _ => []
  | r, b + 1, c =>
    let rest := bitPositions (r + 1) b (c / 2)
    if c % 2 = 1 then r :: rest else rest

theorem bitPositions_spec (r b c : Nat) (hc : c < 2 ^ b) :
    let ps := bitPositions r b c
    (∀ e ∈ ps, r ≤ e ∧ e < r + b) ∧
    ps.Nodup ∧
    ps.length = wt c ∧
    (ps.map (fun e => 2 ^ e)).sum = 2 ^ r * c := by
  induction b generalizing r c with
  | zero =>
    simp only [Nat.pow_zero] at hc
    have : c = 0 := by omega
    subst c
    simp [bitPositions]
  | succ b ih =>
    rw [Nat.pow_succ] at hc
    obtain ⟨hb, hnd, hlen, hsum⟩ := ih (r + 1) (c / 2) (by omega)
    dsimp only [bitPositions]
    have hstep := wt_step c
    have hval : (if c % 2 = 1 then 2 ^ r else 0) + 2 ^ (r + 1) * (c / 2) = 2 ^ r * c := by
      have hp2 : 2 ^ (r + 1) * (c / 2) = 2 ^ r * (2 * (c / 2)) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hp2]
      by_cases ho : c % 2 = 1
      · simp only [ho, ite_true]
        have : c = 2 * (c / 2) + 1 := by omega
        calc 2 ^ r + 2 ^ r * (2 * (c / 2))
            = 2 ^ r * (2 * (c / 2) + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ = 2 ^ r * c := by rw [← this]
      · have he : c % 2 = 0 := by omega
        simp only [he, Nat.zero_ne_one, ite_false, Nat.zero_add]
        have : c = 2 * (c / 2) := by omega
        rw [← this]
    by_cases ho : c % 2 = 1
    · simp only [ho, ite_true] at hstep hval ⊢
      refine ⟨?_, ?_, by simp [hlen]; omega, by simp [hsum]; exact hval⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | hm
        · exact ⟨Nat.le_refl e, by omega⟩
        · have := hb e hm; exact ⟨by omega, by omega⟩
      · rw [List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hm
        have := hb r hm
        omega
    · have he : c % 2 = 0 := by omega
      simp only [ho, ite_false] at hstep hval ⊢
      refine ⟨?_, hnd, by omega, by rw [hsum]; omega⟩
      intro e hm
      have := hb e hm
      exact ⟨by omega, by omega⟩

/-! ## 3. Distance table (depth 1) -/

private theorem buildDistTable_aux {b cap : Nat} (ds : List Nat)
    (hpos : ∀ d ∈ ds, 0 < d) (hlim : ∀ d ∈ ds, 1 + 2 ^ (b * d) ≤ cap)
    (hb : 0 < b) :
    ∃ a : Plan, Timed cap a ∧ a.length = ds.length ∧
      ∀ d ∈ ds, Ready a (1 + 2 ^ (b * d)) 1 := by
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
      have := odd_join 1 1 (b * d) rfl hd
      simpa using this
    have ok' : Timed cap ((g, 1) :: a) :=
      .step ok (Ready.unit a 0) (Ready.unit a 0) hd hbd
    refine ⟨(g, 1) :: a, ok', by simp [len], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · rw [← hg_val]; exact Ready.head hodd
    · exact (tab y hmem).mono (fun _ h => List.mem_cons_of_mem _ h)

/-- Deduplicate a list preserving membership. -/
private def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let ys := dedup xs
    if x ∈ ys then ys else x :: ys

private theorem dedup_spec {α : Type} [DecidableEq α] (xs : List α) :
    (dedup xs).Nodup ∧ ∀ x, x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨by simp [dedup], by simp [dedup]⟩
  | cons x xs ih =>
    dsimp only [dedup]
    by_cases hm : x ∈ dedup xs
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

private theorem dist_list_le {D : Nat} {ds : List Nat}
    (hnd : ds.Nodup) (hb : ∀ d ∈ ds, 0 < d ∧ d < D) :
    ds.length ≤ D - 1 := by
  have hsub : ds ⊆ (List.range (D - 1)).map (· + 1) := by
    intro d hd
    have h := hb d hd
    apply List.mem_map.mpr
    exact ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
  have := hnd.length_le_of_subset hsub
  simpa using this

/-! ## 4. Group wires and power-of-two trees -/

def groupSum (b : Nat) (ts : List Nat) : Nat :=
  (ts.map (fun t => 2 ^ (b * t))).sum

@[simp] theorem groupSum_nil (b : Nat) : groupSum b [] = 0 := rfl

@[simp] theorem groupSum_cons (b t : Nat) (ts : List Nat) :
    groupSum b (t :: ts) = 2 ^ (b * t) + groupSum b ts := by simp [groupSum]

@[simp] theorem groupSum_append (b : Nat) (s t : List Nat) :
    groupSum b (s ++ t) = groupSum b s + groupSum b t := by simp [groupSum]

theorem groupSum_perm (b : Nat) {s t : List Nat} (p : s.Perm t) :
    groupSum b s = groupSum b t := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [groupSum_cons, ih]
  | swap _ _ _ => simp only [groupSum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem groupSum_pos {b : Nat} {ts : List Nat} (ne : ts ≠ []) : 0 < groupSum b ts := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    rw [groupSum_cons]
    have : 0 < 2 ^ (b * t) := Nat.pow_pos (by decide)
    omega

/-- A timed physical wire representing `∑_{t ∈ ts} 2^(b * t)` shifted to its
minimum block index `minPos ∈ ts`. -/
structure GroupWire where
  ts : List Nat
  minPos : Nat
  val : Nat
  level : Nat

def GroupValid (b : Nat) (a : Plan) (g : GroupWire) : Prop :=
  g.minPos ∈ g.ts ∧ g.ts.Nodup ∧
  Ready a g.val g.level ∧
  groupSum b g.ts = 2 ^ (b * g.minPos) * g.val

theorem GroupValid.mono {b : Nat} {a c : Plan} {g : GroupWire}
    (h : GroupValid b a g) (sub : a ⊆ c) : GroupValid b c g :=
  ⟨h.1, h.2.1, h.2.2.1.mono sub, h.2.2.2⟩

private theorem join_group_wires {b cap : Nat} {a : Plan} {g1 g2 : GroupWire}
    (hb : 0 < b) (ok : Timed cap a)
    (v1 : GroupValid b a g1) (v2 : GroupValid b a g2)
    (dis : ∀ t ∈ g1.ts, t ∉ g2.ts)
    (lim : groupSum b g1.ts + groupSum b g2.ts ≤ cap) :
    ∃ (g : GroupWire) (row : Gate × Nat),
      Timed cap (row :: a) ∧ GroupValid b (row :: a) g ∧
      g.ts = g1.ts ++ g2.ts ∧ g.level = max g1.level g2.level + 1 := by
  have hne_pos : g1.minPos ≠ g2.minPos := by
    intro eq
    exact dis g1.minPos v1.1 (eq ▸ v2.1)
  have hne_shift : b * g1.minPos ≠ b * g2.minPos := by
    intro eq
    have := Nat.eq_of_mul_eq_mul_left hb eq
    exact hne_pos this
  let d := max g1.level g2.level
  obtain ⟨gate, hg, ready, eq⟩ := combine (d := d) ok
    (v1.2.2.1.later (Nat.le_max_left _ _))
    (v2.2.2.1.later (Nat.le_max_right _ _))
    v1.2.2.2 v2.2.2.2 hne_shift lim
  have hnd : (g1.ts ++ g2.ts).Nodup := by
    rw [List.nodup_append]
    exact ⟨v1.2.1, v2.2.1, fun x hx y hy heq => dis x hx (heq ▸ hy)⟩
  by_cases hlt : g1.minPos < g2.minPos
  · have hbm : b * g1.minPos ≤ b * g2.minPos := Nat.mul_le_mul_left b (Nat.le_of_lt hlt)
    rw [Nat.min_eq_left hbm, ← groupSum_append] at eq
    exact ⟨⟨g1.ts ++ g2.ts, g1.minPos, gate.val, d + 1⟩, (gate, d + 1), hg,
      ⟨List.mem_append_left _ v1.1, hnd, ready, eq⟩, rfl, rfl⟩
  · have hbm : b * g2.minPos ≤ b * g1.minPos := Nat.mul_le_mul_left b (by omega)
    rw [Nat.min_eq_right hbm, ← groupSum_append] at eq
    exact ⟨⟨g1.ts ++ g2.ts, g2.minPos, gate.val, d + 1⟩, (gate, d + 1), hg,
      ⟨List.mem_append_right _ v2.1, hnd, ready, eq⟩, rfl, rfl⟩

/-- Combine a list of `2^k` pairwise-disjoint `GroupWire`s at level `d₀` into
a single `GroupWire` at level `d₀ + k` using `2^k - 1` gates. -/
private theorem build_pow2_tree {b cap : Nat} (hb : 0 < b) (k d0 : Nat)
    {a : Plan} (gs : List GroupWire)
    (hlen : gs.length = 2 ^ k)
    (ok : Timed cap a)
    (hvalid : ∀ g ∈ gs, GroupValid b a g ∧ g.level = d0)
    (hdis : (gs.flatMap GroupWire.ts).Nodup)
    (hlim : (gs.map (fun g => groupSum b g.ts)).sum ≤ cap) :
    ∃ (c : Plan) (out : GroupWire),
      Timed cap c ∧ a ⊆ c ∧ c.length = a.length + (2 ^ k - 1) ∧
      GroupValid b c out ∧ out.ts.Perm (gs.flatMap GroupWire.ts) ∧ out.level = d0 + k := by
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
    have hv1 : ∀ g ∈ gs1, GroupValid b a g ∧ g.level = d0 :=
      fun g hg => hvalid g (hsplit ▸ List.mem_append_left _ hg)
    have hv2 : ∀ g ∈ gs2, GroupValid b a g ∧ g.level = d0 :=
      fun g hg => hvalid g (hsplit ▸ List.mem_append_right _ hg)
    obtain ⟨c1, o1, ok1, sub1, len1, val1, perm1, lev1⟩ :=
      ih gs1 hlen1 ok hv1 hdis.1 (by omega)
    have hv2' : ∀ g ∈ gs2, GroupValid b c1 g ∧ g.level = d0 :=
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
    have hdis12 : ∀ t ∈ o1.ts, t ∉ o2.ts := by
      intro t ht1 ht2
      exact hdis.2.2 t (perm1.mem_iff.mp ht1) t (perm2.mem_iff.mp ht2) rfl
    obtain ⟨out, row, ok3, val3, hts, hlev⟩ :=
      join_group_wires hb ok2 (val1.mono sub2) val2 hdis12 (by omega)
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    refine ⟨row :: c2, out, ok3,
      fun _ h => List.mem_cons_of_mem _ (sub2 (sub1 h)),
      by simp only [List.length_cons, len2, len1, hpow]; omega,
      val3, ?_, by rw [hlev, lev1, lev2, Nat.max_self, Nat.add_assoc]⟩
    rw [hts, ← hsplit, List.flatMap_append]
    exact perm1.append perm2

/-- Build power-of-two group wires where every input `GroupWire` has uniform
block-support size `2^d0` and level `d0` (so `d0 = 0` for singletons, `d0 = 1` for pairs). -/
theorem build_uniform_pow2_groups {b cap : Nat} (hb : 0 < b) (d0 : Nat)
    {a : Plan} (gs : List GroupWire)
    (ok : Timed cap a)
    (hvalid : ∀ g ∈ gs, GroupValid b a g ∧ g.level = d0 ∧ g.ts.length = 2 ^ d0)
    (hdis : (gs.flatMap GroupWire.ts).Nodup)
    (hlim : (gs.map (fun g => groupSum b g.ts)).sum ≤ cap) :
    ∃ (c : Plan) (outs : List GroupWire),
      Timed cap c ∧ a ⊆ c ∧ c.length + outs.length = a.length + gs.length ∧
      outs.length ≤ gs.length.log2 + 1 ∧
      (∀ o ∈ outs, GroupValid b c o ∧ o.ts.length = 2 ^ o.level) ∧
      (outs.flatMap GroupWire.ts).Perm (gs.flatMap GroupWire.ts) := by
  obtain ⟨chunks, sp⟩ := splitPow2_exists gs
  have hchunks_dis : (chunks.flatMap (fun ch => ch.2.flatMap GroupWire.ts)).Nodup := by
    have hp : (chunks.flatMap (fun ch => ch.2.flatMap GroupWire.ts)).Perm
        (gs.flatMap GroupWire.ts) := by
      rw [← flatMap_assoc]
      exact perm_flatMap GroupWire.ts sp.perm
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
    have heq := h1 chunks
    rw [heq]
    have hp := perm_sum_eq (sp.perm.map (fun g => groupSum b g.ts))
    omega
  have hflat_len : ∀ (ls : List GroupWire),
      (∀ g ∈ ls, g.ts.length = 2 ^ d0) →
      (ls.flatMap GroupWire.ts).length = ls.length * 2 ^ d0 := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons g rest ihl =>
      rw [List.flatMap_cons, List.length_append, hls g (List.mem_cons_self ..),
        ihl (fun x hx => hls x (List.mem_cons_of_mem _ hx)), List.length_cons,
        Nat.succ_mul]
      omega
  have haux : ∀ (cs : List (Nat × List GroupWire)) (a0 : Plan),
      Timed cap a0 →
      (∀ g ∈ cs.flatMap Prod.snd, GroupValid b a0 g ∧ g.level = d0 ∧ g.ts.length = 2 ^ d0) →
      (∀ ch ∈ cs, ch.2.length = 2 ^ ch.1) →
      (cs.flatMap (fun ch => ch.2.flatMap GroupWire.ts)).Nodup →
      (cs.map (fun ch => (ch.2.map (fun g => groupSum b g.ts)).sum)).sum ≤ cap →
      ∃ (c : Plan) (outs : List GroupWire),
        Timed cap c ∧ a0 ⊆ c ∧
        c.length + outs.length = a0.length + (cs.flatMap Prod.snd).length ∧
        outs.length = cs.length ∧
        (∀ o ∈ outs, GroupValid b c o ∧ o.ts.length = 2 ^ o.level) ∧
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
      have hch_v : ∀ g ∈ ch.2, GroupValid b a0 g ∧ g.level = d0 := by
        intro g hg
        have := hv0 g (by rw [List.flatMap_cons]; exact List.mem_append_left _ hg)
        exact ⟨this.1, this.2.1⟩
      have hch_sz : ∀ g ∈ ch.2, g.ts.length = 2 ^ d0 := by
        intro g hg
        exact (hv0 g (by rw [List.flatMap_cons]; exact List.mem_append_left _ hg)).2.2
      obtain ⟨c1, o1, ok1, sub1, len1, val1, perm1, lev1⟩ :=
        build_pow2_tree hb ch.1 d0 ch.2 (hsz0 ch (List.mem_cons_self ..)) ok0 hch_v
          hnd0.1 (by omega)
      have hrest_v : ∀ g ∈ rest.flatMap Prod.snd,
          GroupValid b c1 g ∧ g.level = d0 ∧ g.ts.length = 2 ^ d0 := by
        intro g hg
        have := hv0 g (by rw [List.flatMap_cons]; exact List.mem_append_right _ hg)
        exact ⟨this.1.mono sub1, this.2.1, this.2.2⟩
      obtain ⟨c2, outs, ok2, sub2, len2, olen2, ov2, op2⟩ :=
        ihc c1 ok1 hrest_v
          (fun x hx => hsz0 x (List.mem_cons_of_mem _ hx))
          hnd0.2.1 (by omega)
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
      GroupValid b a g ∧ g.level = d0 ∧ g.ts.length = 2 ^ d0 :=
    fun g hg => hvalid g (sp.perm.mem_iff.mp hg)
  obtain ⟨c, outs, okc, subc, lenc, olenc, ovc, opc⟩ :=
    haux chunks a ok hv_chunks sp.sizes hchunks_dis hchunks_lim
  have hchunks_len : (chunks.flatMap Prod.snd).length = gs.length := sp.perm.length_eq
  refine ⟨c, outs, okc, subc, by omega, by rw [olenc]; exact sp.chunks_le, ovc, ?_⟩
  have hperm_flat : (chunks.flatMap (fun ch => ch.2.flatMap GroupWire.ts)).Perm
      (gs.flatMap GroupWire.ts) := by
    rw [← flatMap_assoc]
    exact perm_flatMap GroupWire.ts sp.perm
  exact opc.trans hperm_flat

/-! ## 5. Transpose of group wires and unsigned exact-depth theorem -/

private theorem transpose_group_list {b : Nat} (a : Plan) (c : Nat) (outs : List GroupWire)
    (hc : c < 2 ^ b)
    (hvalid : ∀ o ∈ outs, GroupValid b a o ∧ o.ts.length = 2 ^ o.level)
    (hdis : (outs.flatMap GroupWire.ts).Nodup) :
    ∃ pkts : List BitPacket,
      BitBin a pkts ∧
      pkts.length = outs.length * wt c ∧
      (pkts.map BitPacket.bit).Nodup ∧
      (∀ e ∈ pkts.map BitPacket.bit, ∃ t ∈ outs.flatMap GroupWire.ts, ∃ r ∈ bitPositions 0 b c,
        e = b * t + r) ∧
      bitCash BitPacket.raw pkts = c * groupSum b (outs.flatMap GroupWire.ts) ∧
      bitCash BitPacket.room pkts = wt c * (outs.flatMap GroupWire.ts).length := by
  have hpos_spec := bitPositions_spec 0 b c hc
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at hpos_spec
  let rs := bitPositions 0 b c
  have haux : ∀ (ls : List GroupWire),
      (∀ o ∈ ls, GroupValid b a o ∧ o.ts.length = 2 ^ o.level) →
      (ls.flatMap GroupWire.ts).Nodup →
      ∃ pkts : List BitPacket,
        BitBin a pkts ∧
        pkts.length = ls.length * wt c ∧
        (pkts.map BitPacket.bit).Nodup ∧
        (∀ e ∈ pkts.map BitPacket.bit, ∃ t ∈ ls.flatMap GroupWire.ts, ∃ r ∈ rs,
          e = b * t + r) ∧
        bitCash BitPacket.raw pkts = c * groupSum b (ls.flatMap GroupWire.ts) ∧
        bitCash BitPacket.room pkts = wt c * (ls.flatMap GroupWire.ts).length := by
    intro ls
    induction ls with
    | nil =>
      intro _ _
      exact ⟨[], by simp [BitBin], by simp, by simp, by simp, by simp, by simp⟩
    | cons o rest iho =>
      intro hv hd
      rw [List.flatMap_cons, List.nodup_append] at hd
      have ho := hv o (List.mem_cons_self ..)
      have hrest := iho (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hd.2.1
      obtain ⟨rpkts, hrbin, hrlen, hrnd, hrbit, hrraw, hrroom⟩ := hrest
      let opkts : List BitPacket :=
        rs.map (fun r => ⟨b * o.minPos + r, 2 ^ r * groupSum b o.ts, o.level⟩)
      have hop_bin : BitBin a opkts := by
        intro p hp
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        refine ⟨o.val, ho.1.2.2.1, ?_⟩
        dsimp only
        rw [ho.1.2.2.2, Nat.pow_add, Nat.mul_comm (2 ^ (b * o.minPos)) (2 ^ r), Nat.mul_assoc]
      have hop_len : opkts.length = wt c := by
        simp only [opkts, List.length_map, rs, hpos_spec.2.2.1]
      have hop_nd : (opkts.map BitPacket.bit).Nodup := by
        rw [List.map_map]
        exact nodup_map_inj (fun r1 _ r2 _ h => by
          change b * o.minPos + r1 = b * o.minPos + r2 at h
          omega) hpos_spec.2.1
      have hop_bit : ∀ e ∈ opkts.map BitPacket.bit,
          ∃ t ∈ o.ts, ∃ r ∈ rs, e = b * t + r := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        exact ⟨o.minPos, ho.1.1, r, hr, rfl⟩
      have hdis_op_rp : ∀ e1 ∈ opkts.map BitPacket.bit, ∀ e2 ∈ rpkts.map BitPacket.bit, e1 ≠ e2 := by
        intro e1 h1 e2 h2 heq
        obtain ⟨t1, ht1, r1, hr1, rfl⟩ := hop_bit e1 h1
        obtain ⟨t2, ht2, r2, hr2, rfl⟩ := hrbit e2 h2
        have hlt1 : r1 < b := (hpos_spec.1 r1 hr1).2
        have hlt2 : r2 < b := (hpos_spec.1 r2 hr2).2
        have hb_pos : 0 < b := by omega
        have hteq : t1 = t2 := by
          have hd1 := mul_add_div_eq hb_pos hlt1 (x := t1)
          have hd2 := mul_add_div_eq hb_pos hlt2 (x := t2)
          rw [← hd1, ← hd2, heq]
        exact hd.2.2 t1 ht1 t2 ht2 hteq
      have hop_raw : bitCash BitPacket.raw opkts = c * groupSum b o.ts := by
        have hsum_map : ∀ ls' : List Nat,
            bitCash BitPacket.raw
              (ls'.map (fun r => ⟨b * o.minPos + r, 2 ^ r * groupSum b o.ts, o.level⟩)) =
            (ls'.map (fun r => 2 ^ r)).sum * groupSum b o.ts := by
          intro ls'
          induction ls' with
          | nil => simp
          | cons r rr ihr =>
            simp only [List.map_cons, bitCash_cons, List.sum_cons, ihr, Nat.add_mul]
        rw [show opkts = rs.map (fun r => ⟨b * o.minPos + r, 2 ^ r * groupSum b o.ts, o.level⟩) from rfl,
          hsum_map, hpos_spec.2.2.2]
      have hop_room : bitCash BitPacket.room opkts = wt c * o.ts.length := by
        have hsum_room : ∀ ls' : List Nat,
            bitCash BitPacket.room
              (ls'.map (fun r => ⟨b * o.minPos + r, 2 ^ r * groupSum b o.ts, o.level⟩)) =
            ls'.length * 2 ^ o.level := by
          intro ls'
          induction ls' with
          | nil => simp
          | cons _ rr ihr =>
            simp only [List.map_cons, bitCash_cons, BitPacket.room, List.length_cons, ihr,
              Nat.succ_mul]
            omega
        rw [show opkts = rs.map (fun r => ⟨b * o.minPos + r, 2 ^ r * groupSum b o.ts, o.level⟩) from rfl,
          hsum_room, ← ho.2, hpos_spec.2.2.1]
      refine ⟨opkts ++ rpkts, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact hop_bin p h
        · exact hrbin p h
      · rw [List.length_append, hop_len, hrlen, List.length_cons, Nat.succ_mul]; omega
      · rw [List.map_append, List.nodup_append]
        exact ⟨hop_nd, hrnd, hdis_op_rp⟩
      · intro e he
        rw [List.map_append, List.mem_append] at he
        rw [List.flatMap_cons]
        rcases he with h | h
        · obtain ⟨t, ht, r, hr, rfl⟩ := hop_bit e h
          exact ⟨t, List.mem_append_left _ ht, r, hr, rfl⟩
        · obtain ⟨t, ht, r, hr, rfl⟩ := hrbit e h
          exact ⟨t, List.mem_append_right _ ht, r, hr, rfl⟩
      · rw [bitCash_append, hop_raw, hrraw, List.flatMap_cons, groupSum_append, Nat.mul_add]
      · rw [bitCash_append, hop_room, hrroom, List.flatMap_cons, List.length_append, Nat.mul_add]
  exact haux outs hvalid hdis

/-- Any nodup list of nonzero `b`-bit unsigned colors has length `< 2^b`. -/
private theorem unsigned_colors_le {b : Nat} (l : List Nat)
    (hnd : l.Nodup) (hb : ∀ c ∈ l, 0 < c ∧ c < 2 ^ b) :
    l.length ≤ 2 ^ b - 1 := by
  have hsub : l ⊆ (List.range (2 ^ b - 1)).map (· + 1) := by
    intro c hc
    have h := hb c hc
    apply List.mem_map.mpr
    exact ⟨c - 1, List.mem_range.mpr (by omega), by omega⟩
  have := hnd.length_le_of_subset hsub
  simpa using this

private theorem color_block_sum {b : Nat} (c : Nat) (bs : List (Block Nat))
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

private theorem color_block_weight (c : Nat) (bs : List (Block Nat))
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

/-- Compile all pairs and singletons for one color `c` into transposed `BitPacket`s. -/
private theorem compile_one_color {b cap N : Nat} (hb : 0 < b)
    {a : Plan} (c : Nat) (hc : 0 < c ∧ c < 2 ^ b)
    (ps : List (Pair Nat)) (us : List (Block Nat))
    (ok : Timed cap a)
    (hdist_tab : ∀ p ∈ ps, Ready a (1 + 2 ^ (b * p.dist)) 1 ∧ 0 < p.dist)
    (hpcol : ∀ p ∈ ps, p.color = c)
    (hucol : ∀ u ∈ us, u.color = c)
    (hnd : ((pairsToBlocks ps ++ us).map Block.pos).Nodup)
    (hplen : ps.length ≤ N) (hulen : us.length ≤ N)
    (hlim : c * groupSum b ((pairsToBlocks ps ++ us).map Block.pos) ≤ cap) :
    ∃ (a' : Plan) (pkts : List BitPacket),
      Timed cap a' ∧ a ⊆ a' ∧
      a'.length ≤ a.length + ps.length + us.length ∧
      pkts.length ≤ 2 * (N.log2 + 1) * b ∧
      BitBin a' pkts ∧
      (pkts.map BitPacket.bit).Nodup ∧
      (∀ e ∈ pkts.map BitPacket.bit,
        ∃ t ∈ (pairsToBlocks ps ++ us).map Block.pos, ∃ r ∈ bitPositions 0 b c,
          e = b * t + r) ∧
      bitCash BitPacket.raw pkts = c * groupSum b ((pairsToBlocks ps ++ us).map Block.pos) ∧
      bitCash BitPacket.room pkts = wt c * (pairsToBlocks ps ++ us).length := by
  have _ := hpcol
  have _ := hucol
  rw [List.map_append, List.nodup_append] at hnd
  rw [List.map_append, groupSum_append, Nat.mul_add] at hlim
  have hts_le_cap : ∀ (ts : List Nat),
      (∀ t ∈ ts, t ∈ (pairsToBlocks ps ++ us).map Block.pos) →
      c * groupSum b ts ≤ cap → groupSum b ts ≤ cap := by
    intro ts _ hle
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hc.1) hle
  -- Base pair GroupWires at level 1
  let mkPair : Pair Nat → GroupWire :=
    fun p => GroupWire.mk [p.lo, p.lo + p.dist] p.lo (1 + 2 ^ (b * p.dist)) 1
  let pairWires : List GroupWire := ps.map mkPair
  have hpw_flat : pairWires.flatMap GroupWire.ts = (pairsToBlocks ps).map Block.pos := by
    change (ps.map mkPair).flatMap GroupWire.ts = (pairsToBlocks ps).map Block.pos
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
    clear hpw_flat hdist_tab hpcol hucol hnd hplen hulen hlim hts_le_cap
    induction pairWires with
    | nil => simp
    | cons g rest ihr => simp [ihr]
  have hpw_valid : ∀ g ∈ pairWires, GroupValid b a g ∧ g.level = 1 ∧ g.ts.length = 2 ^ 1 := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hready, hdpos⟩ := hdist_tab p hp
    have hnd_pair : ([p.lo, p.lo + p.dist] : List Nat).Nodup := by
      simp; omega
    have hsum_pair : groupSum b [p.lo, p.lo + p.dist] =
        2 ^ (b * p.lo) * (1 + 2 ^ (b * p.dist)) := by
      simp only [groupSum_cons, groupSum_nil, Nat.add_zero, Nat.mul_add, Nat.mul_one]
      rw [Nat.pow_add]
    exact ⟨⟨List.mem_cons_self .., hnd_pair, hready, hsum_pair⟩, rfl, rfl⟩
  have hpw_dis : (pairWires.flatMap GroupWire.ts).Nodup := by
    rw [hpw_flat]; exact hnd.1
  have hpw_lim : (pairWires.map (fun g => groupSum b g.ts)).sum ≤ cap := by
    rw [hpw_sum]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hc.1) (by omega)
  obtain ⟨a1, pouts, ok1, sub1, plen1, pcnt1, pval1, pperm1⟩ :=
    build_uniform_pow2_groups hb 1 pairWires ok hpw_valid hpw_dis hpw_lim
  -- Base singleton GroupWires at level 0
  let singWires : List GroupWire :=
    us.map (fun u => ⟨[u.pos], u.pos, 1, 0⟩)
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
    clear hsw_flat hpw_flat hpw_sum hpw_valid hpw_dis hpw_lim hdist_tab hpcol hucol hnd
      hplen hulen hlim hts_le_cap
    induction singWires with
    | nil => simp
    | cons g rest ihr => simp [ihr]
  have hsw_valid : ∀ g ∈ singWires, GroupValid b a1 g ∧ g.level = 0 ∧ g.ts.length = 2 ^ 0 := by
    intro g hg
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨⟨List.mem_cons_self .., by simp, Ready.unit a1 0,
      by simp [groupSum]⟩, rfl, rfl⟩
  have hsw_dis : (singWires.flatMap GroupWire.ts).Nodup := by
    rw [hsw_flat]; exact hnd.2.1
  have hsw_lim : (singWires.map (fun g => groupSum b g.ts)).sum ≤ cap := by
    rw [hsw_sum]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hc.1) (by omega)
  obtain ⟨a2, souts, ok2, sub2, slen2, scnt2, sval2, sperm2⟩ :=
    build_uniform_pow2_groups hb 0 singWires ok1 hsw_valid hsw_dis hsw_lim
  -- Transpose both lists of group wires
  have hpo_valid2 : ∀ o ∈ pouts, GroupValid b a2 o ∧ o.ts.length = 2 ^ o.level :=
    fun o ho => ⟨(pval1 o ho).1.mono sub2, (pval1 o ho).2⟩
  have hpo_dis : (pouts.flatMap GroupWire.ts).Nodup :=
    (pperm1.symm.nodup hpw_dis)
  have hso_dis : (souts.flatMap GroupWire.ts).Nodup :=
    (sperm2.symm.nodup hsw_dis)
  obtain ⟨ppkts, ppbin, pplen, ppnd, ppbit, ppraw, pproom⟩ :=
    transpose_group_list a2 c pouts hc.2 hpo_valid2 hpo_dis
  obtain ⟨spkts, spbin, splen, spnd, spbit, spraw, sproom⟩ :=
    transpose_group_list a2 c souts hc.2 sval2 hso_dis
  have hdis_ps : ∀ e1 ∈ ppkts.map BitPacket.bit, ∀ e2 ∈ spkts.map BitPacket.bit, e1 ≠ e2 := by
    intro e1 h1 e2 h2 heq
    obtain ⟨t1, ht1, r1, hr1, rfl⟩ := ppbit e1 h1
    obtain ⟨t2, ht2, r2, hr2, rfl⟩ := spbit e2 h2
    have hpos_sp := (bitPositions_spec 0 b c hc.2).1
    have hlt1 : r1 < b := by simpa using (hpos_sp r1 hr1).2
    have hlt2 : r2 < b := by simpa using (hpos_sp r2 hr2).2
    have hteq : t1 = t2 := by
      have hd1 := mul_add_div_eq hb hlt1 (x := t1)
      have hd2 := mul_add_div_eq hb hlt2 (x := t2)
      rw [← hd1, ← hd2, heq]
    have hm1 : t1 ∈ (pairsToBlocks ps).map Block.pos := hpw_flat ▸ (pperm1.mem_iff.mp ht1)
    have hm2 : t2 ∈ us.map Block.pos := hsw_flat ▸ (sperm2.mem_iff.mp ht2)
    exact hnd.2.2 t1 hm1 t2 hm2 hteq
  have hwt_le_b : wt c ≤ b := wt_width hc.2
  have hp_log : pairWires.length.log2 ≤ N.log2 := by
    have : pairWires.length = ps.length := by simp [pairWires]
    rw [this]; exact log2_le_of_le hplen
  have hs_log : singWires.length.log2 ≤ N.log2 := by
    have : singWires.length = us.length := by simp [singWires]
    rw [this]; exact log2_le_of_le hulen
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
  refine ⟨a2, ppkts ++ spkts, ok2, fun _ h => sub2 (sub1 h), hcost, hpkts_len, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ppbin p h
    · exact spbin p h
  · rw [List.map_append, List.nodup_append]
    exact ⟨ppnd, spnd, hdis_ps⟩
  · intro e he
    rw [List.map_append, List.mem_append] at he
    rw [List.map_append]
    rcases he with h | h
    · obtain ⟨t, ht, r, hr, rfl⟩ := ppbit e h
      exact ⟨t, List.mem_append_left _ (hpw_flat ▸ pperm1.mem_iff.mp ht), r, hr, rfl⟩
    · obtain ⟨t, ht, r, hr, rfl⟩ := spbit e h
      exact ⟨t, List.mem_append_right _ (hsw_flat ▸ sperm2.mem_iff.mp ht), r, hr, rfl⟩
  · rw [bitCash_append, ppraw, spraw,
      groupSum_perm b pperm1, hpw_flat,
      groupSum_perm b sperm2, hsw_flat,
      List.map_append, groupSum_append, Nat.mul_add]
  · rw [bitCash_append, pproom, sproom,
      pperm1.length_eq, hpw_flat, List.length_map,
      sperm2.length_eq, hsw_flat, List.length_map,
      List.length_append, Nat.mul_add]

/-- Combine `compile_one_color` over all distinct color buckets. -/
private theorem compile_all_colors {b cap N : Nat} (hb : 0 < b)
    (a : Plan) (ok : Timed cap a)
    (cs : List Nat) (hcs_nd : cs.Nodup)
    (hcs_rng : ∀ c ∈ cs, 0 < c ∧ c < 2 ^ b)
    (ps : List (Pair Nat)) (us : List (Block Nat))
    (hdist_tab : ∀ p ∈ ps, Ready a (1 + 2 ^ (b * p.dist)) 1 ∧ 0 < p.dist)
    (hp_in : ∀ p ∈ ps, p.color ∈ cs)
    (hu_in : ∀ u ∈ us, u.color ∈ cs)
    (hnd : ((pairsToBlocks ps ++ us).map Block.pos).Nodup)
    (hplen : ps.length ≤ N) (hulen : us.length ≤ N)
    (hlim : blockSum b (pairsToBlocks ps ++ us) ≤ cap) :
    ∃ (a' : Plan) (pkts : List BitPacket),
      Timed cap a' ∧ a ⊆ a' ∧
      a'.length ≤ a.length + ps.length + us.length ∧
      pkts.length ≤ cs.length * (2 * (N.log2 + 1) * b) ∧
      BitBin a' pkts ∧
      (pkts.map BitPacket.bit).Nodup ∧
      (∀ e ∈ pkts.map BitPacket.bit,
        ∃ t ∈ (pairsToBlocks ps ++ us).map Block.pos, ∃ r < b, e = b * t + r) ∧
      bitCash BitPacket.raw pkts = blockSum b (pairsToBlocks ps ++ us) ∧
      bitCash BitPacket.room pkts = blockWeight (pairsToBlocks ps ++ us) := by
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
    exact ⟨a, [], ok, fun _ h => h, by simp, by simp, by simp [BitBin], by simp,
      by simp, by simp [blockSum], by simp [blockWeight]⟩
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
        rw [← pairsToBlocks_append]
        exact perm_flatMap Pair.toBlocks hp_perm
      have hmid : (u_c ++ pairsToBlocks p_r).Perm (pairsToBlocks p_r ++ u_c) :=
        List.perm_append_comm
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
          blockSum b (pairsToBlocks ps ++ us) :=
        perm_sum_eq (hblk_perm.map _)
      rw [← this]
      simp only [blockSum, List.map_append, List.sum_append]
    have hwt_eq : blockWeight (pairsToBlocks p_c ++ u_c) +
        blockWeight (pairsToBlocks p_r ++ u_r) = blockWeight (pairsToBlocks ps ++ us) := by
      have : blockWeight ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)) =
          blockWeight (pairsToBlocks ps ++ us) :=
        perm_sum_eq (hblk_perm.map _)
      rw [← this]
      simp only [blockWeight, List.map_append, List.sum_append]
    have hpcol_c : ∀ p ∈ p_c, p.color = c :=
      fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
    have hucol_c : ∀ u ∈ u_c, u.color = c :=
      fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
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
        c * groupSum b ((pairsToBlocks p_c ++ u_c).map Block.pos) :=
      color_block_sum c _ hblk_col_c
    have hwt_c : blockWeight (pairsToBlocks p_c ++ u_c) =
        wt c * (pairsToBlocks p_c ++ u_c).length :=
      color_block_weight c _ hblk_col_c
    have hp_len_split : p_c.length + p_r.length = ps.length := by
      have := hp_perm.length_eq; rwa [List.length_append] at this
    have hu_len_split : u_c.length + u_r.length = us.length := by
      have := hu_perm.length_eq; rwa [List.length_append] at this
    have hc_rng := hcs_rng c (List.mem_cons_self ..)
    have hp_c_le : p_c.length ≤ N := by omega
    have hu_c_le : u_c.length ≤ N := by omega
    have hlim_c : c * groupSum b ((pairsToBlocks p_c ++ u_c).map Block.pos) ≤ cap := by
      rw [← hsum_c]; omega
    obtain ⟨a1, pkts_c, ok1, sub1, cost1, plen_c, bin_c, nd_c, bit_c, raw_c, room_c⟩ :=
      compile_one_color (N := N) hb c hc_rng p_c u_c ok
        (fun p hp => hdist_tab p (List.mem_filter.mp hp).1)
        hpcol_c hucol_c hnd_split.1 hp_c_le hu_c_le hlim_c
    have hbit_c' : ∀ e ∈ pkts_c.map BitPacket.bit,
        ∃ t ∈ (pairsToBlocks p_c ++ u_c).map Block.pos, ∃ r < b, e = b * t + r := by
      intro e he
      obtain ⟨t, ht, r, hr, rfl⟩ := bit_c e he
      have hr_lt := (bitPositions_spec 0 b c hc_rng.2).1 r hr
      exact ⟨t, ht, r, by simpa using hr_lt.2, rfl⟩
    have hdist_r : ∀ p ∈ p_r, Ready a1 (1 + 2 ^ (b * p.dist)) 1 ∧ 0 < p.dist := by
      intro p hp
      have := hdist_tab p (List.mem_filter.mp hp).1
      exact ⟨this.1.mono sub1, this.2⟩
    have hp_r_in : ∀ p ∈ p_r, p.color ∈ rest := by
      intro p hp
      have hm := List.mem_filter.mp hp
      have hne : p.color ≠ c := by
        simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hm.2
      exact (List.mem_cons.mp (hp_in p hm.1)).resolve_left hne
    have hu_r_in : ∀ u ∈ u_r, u.color ∈ rest := by
      intro u hu
      have hm := List.mem_filter.mp hu
      have hne : u.color ≠ c := by
        simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hm.2
      exact (List.mem_cons.mp (hu_in u hm.1)).resolve_left hne
    obtain ⟨a2, pkts_r, ok2, sub2, cost2, plen_r, bin_r, nd_r, bit_r, raw_r, room_r⟩ :=
      ih a1 ok1 hnd_c.2 (fun x hx => hcs_rng x (List.mem_cons_of_mem _ hx))
        p_r u_r hdist_r hp_r_in hu_r_in hnd_split.2.1 (by omega) (by omega) (by omega)
    have hdis_cr : ∀ e1 ∈ pkts_c.map BitPacket.bit, ∀ e2 ∈ pkts_r.map BitPacket.bit, e1 ≠ e2 := by
      intro e1 h1 e2 h2 heq
      obtain ⟨t1, ht1, r1, hr1, rfl⟩ := hbit_c' e1 h1
      obtain ⟨t2, ht2, r2, hr2, rfl⟩ := bit_r e2 h2
      have hteq : t1 = t2 := by
        have hd1 := mul_add_div_eq hb hr1 (x := t1)
        have hd2 := mul_add_div_eq hb hr2 (x := t2)
        rw [← hd1, ← hd2, heq]
      exact hnd_split.2.2 t1 ht1 t2 ht2 hteq
    have hbit_all : ∀ e ∈ (pkts_c ++ pkts_r).map BitPacket.bit,
        ∃ t ∈ (pairsToBlocks ps ++ us).map Block.pos, ∃ r < b, e = b * t + r := by
      intro e he
      rw [List.map_append, List.mem_append] at he
      rcases he with h | h
      · obtain ⟨t, ht, r, hr, rfl⟩ := hbit_c' e h
        have ht' : t ∈ ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).map Block.pos := by
          rw [List.map_append]; exact List.mem_append_left _ ht
        exact ⟨t, (hblk_perm.map Block.pos).mem_iff.mp ht', r, hr, rfl⟩
      · obtain ⟨t, ht, r, hr, rfl⟩ := bit_r e h
        have ht' : t ∈ ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).map Block.pos := by
          rw [List.map_append]; exact List.mem_append_right _ ht
        exact ⟨t, (hblk_perm.map Block.pos).mem_iff.mp ht', r, hr, rfl⟩
    have hplen_tot : (pkts_c ++ pkts_r).length ≤
        (c :: rest).length * (2 * (N.log2 + 1) * b) := by
      rw [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    refine ⟨a2, pkts_c ++ pkts_r, ok2, fun _ h => sub2 (sub1 h), by omega, hplen_tot,
      fun p hp => (List.mem_append.mp hp).elim (fun h => (bin_c p h).mono sub2) (bin_r p),
      by rw [List.map_append, List.nodup_append]; exact ⟨nd_c, nd_r, hdis_cr⟩,
      hbit_all,
      by rw [bitCash_append, raw_c, raw_r, ← hsum_c, hsum_eq],
      by rw [bitCash_append, room_c, room_r, ← hwt_c, hwt_eq]⟩

/-- Main A01 unsigned theorem (arbitrary `b > 0`, window length `D > 0`):
for every odd `x < 2^w`, there is an addition-only, positive-odd normalized,
strictly left-shifted circuit at **exact** minimum depth `rank (wt x)` (no `+1`!). -/
theorem exact_unsigned_odd {x w b D : Nat} (odd : x % 2 = 1) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let N := ceilQuot w b
    ∃ (a : Plan) (p u : Nat),
      AtMost x (rank (wt x)) a ∧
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
  -- Build the color list from `blocks` directly so every color is in `(0, 2^b)`.
  let cs := dedup (blocks.map Block.color)
  have hcs_spec := dedup_spec (blocks.map Block.color)
  have hcs_rng : ∀ c ∈ cs, 0 < c ∧ c < 2 ^ b := by
    intro c hc
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp ((hcs_spec.2 c).mp hc)
    exact ⟨(hbrng bl hbl).2.2.1, (hbrng bl hbl).2.2.2⟩
  have hcs_len : cs.length ≤ 2 ^ b - 1 := unsigned_colors_le cs hcs_spec.1 hcs_rng
  have hpair : GlobalPairing D (2 ^ b - 1) blocks ps us (ceilQuot N D) := by
    apply pairAll_ceil blocks hD _ hbnd
    · intro l hlnd hlsub
      have hsub_rng : ∀ c ∈ l.map Block.color, 0 < c ∧ c < 2 ^ b := by
        intro c hc
        obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp hc
        exact ⟨(hbrng bl (hlsub hbl)).2.2.1, (hbrng bl (hlsub hbl)).2.2.2⟩
      have := unsigned_colors_le (l.map Block.color) hlnd hsub_rng
      simpa using this
    · intro bl hbl
      exact (hbrng bl hbl).2.1
  -- Distance table at depth 1
  let ds := dedup (ps.map Pair.dist)
  have hds_spec := dedup_spec (ps.map Pair.dist)
  have hds_rng : ∀ d ∈ ds, 0 < d ∧ d < D := by
    intro d hd
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ((hds_spec.2 d).mp hd)
    exact hpair.distBound pr hpr
  have hds_len : ds.length ≤ D - 1 := dist_list_le hds_spec.1 hds_rng
  have hds_lim : ∀ d ∈ ds, 1 + 2 ^ (b * d) ≤ x := by
    intro d hd
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ((hds_spec.2 d).mp hd)
    have hmem_lo : (⟨pr.lo, pr.color⟩ : Block Nat) ∈ blocks :=
      hpair.perm.mem_iff.mp (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_self ..⟩))
    have hmem_hi : (⟨pr.lo + pr.dist, pr.color⟩ : Block Nat) ∈ blocks :=
      hpair.perm.mem_iff.mp (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
    have hne_lo_hi : pr.lo ≠ pr.lo + pr.dist := by
      have := (hpair.distBound pr hpr).1; omega
    have hsum_pair : 2 ^ (b * pr.lo) * pr.color + 2 ^ (b * (pr.lo + pr.dist)) * pr.color ≤ x := by
      rw [← hbsum]
      have hperm2 : ∃ rest, blocks.Perm ((⟨pr.lo, pr.color⟩ : Block Nat) ::
          (⟨pr.lo + pr.dist, pr.color⟩ : Block Nat) :: rest) := by
        obtain ⟨l1, l2, hl⟩ := List.mem_iff_append.mp hmem_lo
        have hmem_hi' : (⟨pr.lo + pr.dist, pr.color⟩ : Block Nat) ∈ l1 ++ l2 := by
          rw [hl, List.mem_append, List.mem_cons] at hmem_hi
          rcases hmem_hi with h | h | h
          · exact List.mem_append_left _ h
          · exfalso; have := congrArg Block.pos h; dsimp at this; omega
          · exact List.mem_append_right _ h
        obtain ⟨m1, m2, hm⟩ := List.mem_iff_append.mp hmem_hi'
        refine ⟨m1 ++ m2, ?_⟩
        rw [hl]
        have p1 : (l1 ++ ⟨pr.lo, pr.color⟩ :: l2).Perm (⟨pr.lo, pr.color⟩ :: (l1 ++ l2)) :=
          List.perm_middle
        rw [hm] at p1
        exact p1.trans (List.perm_middle.cons _)
      obtain ⟨rest, hprest⟩ := hperm2
      have := perm_sum_eq (hprest.map (fun bl : Block Nat => 2 ^ (b * bl.pos) * bl.color))
      unfold blockSum
      rw [this]
      simp only [List.map_cons, List.sum_cons]
      omega
    have hfac : 2 ^ (b * pr.lo) * pr.color * (1 + 2 ^ (b * pr.dist)) =
        2 ^ (b * pr.lo) * pr.color + 2 ^ (b * (pr.lo + pr.dist)) * pr.color := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add b pr.lo pr.dist, Nat.pow_add]
      have : 2 ^ (b * pr.lo) * pr.color * 2 ^ (b * pr.dist) =
          2 ^ (b * pr.lo) * 2 ^ (b * pr.dist) * pr.color := by
        rw [Nat.mul_assoc, Nat.mul_comm pr.color, ← Nat.mul_assoc]
      omega
    have hcol_pos : 0 < pr.color := (hbrng _ hmem_lo).2.2.1
    have hpos_fac : 0 < 2 ^ (b * pr.lo) * pr.color :=
      Nat.mul_pos (Nat.pow_pos (by decide)) hcol_pos
    have hle : 1 + 2 ^ (b * pr.dist) ≤
        2 ^ (b * pr.lo) * pr.color * (1 + 2 ^ (b * pr.dist)) :=
      Nat.le_mul_of_pos_left _ hpos_fac
    omega
  obtain ⟨a0, ok0, len0, tab0⟩ := buildDistTable_aux ds
    (fun d hd => (hds_rng d hd).1) hds_lim hb
  have hdist_tab : ∀ pr ∈ ps, Ready a0 (1 + 2 ^ (b * pr.dist)) 1 ∧ 0 < pr.dist := by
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
    have hmem : bl ∈ blocks := hpair.perm.mem_iff.mp (List.mem_append_right _ hbl)
    exact (hcs_spec.2 bl.color).mpr (List.mem_map_of_mem hmem)
  have hsum_all : blockSum b (pairsToBlocks ps ++ us) = x := by
    rw [← hbsum]
    exact perm_sum_eq (hpair.perm.map _)
  have hwt_all : blockWeight (pairsToBlocks ps ++ us) = wt x := by
    rw [← hbwt]
    exact perm_sum_eq (hpair.perm.map _)
  have hcnt : 2 * ps.length + us.length ≤ N := by
    rw [hpair.countEq]; exact hblen
  have hps_le : ps.length ≤ N := by omega
  have hus_le : us.length ≤ N := by omega
  obtain ⟨a1, pkts, ok1, _, cost1, plen1, bin1, nd1, _, raw1, room1⟩ :=
    compile_all_colors (N := N) hb a0 ok0 cs hcs_spec.1 hcs_rng ps us hdist_tab hp_in hu_in
      hpair.posNodup hps_le hus_le (by rw [hsum_all]; exact Nat.le_refl _)
  rw [hsum_all] at raw1
  rw [hwt_all] at room1
  obtain ⟨a2, ok2, ready2, cost2⟩ :=
    finish_bits ok1 bin1 nd1 (by rw [raw1]; exact Nat.le_refl _)
      (by rw [raw1]; exact odd) (by rw [room1]; exact rank_spec (wt x))
  rw [raw1] at ready2
  obtain ⟨phys, trim_le⟩ := trim ok2 ready2
  have hplen_bound : pkts.length ≤ 2 * (2 ^ b - 1) * b * (N.log2 + 1) := by
    have h1 := Nat.mul_le_mul_right (2 * (N.log2 + 1) * b) hcs_len
    have h2 : (2 ^ b - 1) * (2 * (N.log2 + 1) * b) =
        2 * (2 ^ b - 1) * b * (N.log2 + 1) := by
      ac_rfl
    omega
  refine ⟨clip (rank (wt x)) a2, ps.length, us.length, phys, hcnt,
    hpair.singletonsBound, ?_⟩
  change (clip (rank (wt x)) a2).length ≤ D + ps.length + us.length + 2 * (2 ^ b - 1) * b * (N.log2 + 1)
  omega

/-- Combined unsigned exact minimum depth statement (upper bound + lower bound):
for every odd `x < 2^w`, minimum depth is exactly `rank (wt x)` with NO `+1` slack. -/
theorem exact_unsigned_tight {x w b D : Nat} (odd : x % 2 = 1) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let N := ceilQuot w b
    (∃ (a : Plan) (p u : Nat),
      AtMost x (rank (wt x)) a ∧
      2 * p + u ≤ N ∧
      u ≤ (2 ^ b - 1) * ceilQuot N D ∧
      a.length ≤ D + p + u + 2 * (2 ^ b - 1) * b * (N.log2 + 1)) ∧
    (∀ d a, AtMost x d a → rank (wt x) ≤ d) :=
  ⟨exact_unsigned_odd odd hw hb hD, fun _ _ h => h.minimum⟩

#print axioms finish_bits
#print axioms extractBlocks_spec
#print axioms build_uniform_pow2_groups
#print axioms exact_unsigned_odd
#print axioms exact_unsigned_tight

end Shift.Exact
