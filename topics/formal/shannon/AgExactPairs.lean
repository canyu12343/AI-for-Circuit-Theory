import Std

/-!
# A01 Pairing and Power-of-Two Grouping (exact-transpose)

This module formalizes the combinatorial core of `exact-transpose.md`:
1. Splitting a list of colored block occurrences into windows of length `D`.
2. Pairing equal colors arbitrarily inside each window, leaving at most one
   unpaired singleton per color per window.
3. Proving exact counts `2 * p + u = blocks.length` and
   `u ≤ maxColors * ceilQuot N D`, plus distinctness of all indices and
   window distance bound `1 ≤ dist < D`.
4. Partitioning any list into chunks whose lengths are distinct powers of two,
   with chunk count `≤ list.length.log2 + 1` (when nonempty) and total binary
   merge cost `list.length - chunks.length`.

No `Mathlib` import is used. Everything runs on Lean 4.36.0 `Std` only.
-/
namespace Shift.Exact

def ceilQuot (n k : Nat) : Nat := (n + k - 1) / k

theorem cover_ceil {k : Nat} (hk : 0 < k) (n : Nat) : n ≤ ceilQuot n k * k := by
  have eq := Nat.mod_add_div (n + k - 1) k
  have hi := Nat.mod_lt (n + k - 1) hk
  rw [Nat.mul_comm k] at eq
  unfold ceilQuot
  omega

/-- A nonempty colored block at block index `pos`. -/
structure Block (α : Type) where
  pos : Nat
  color : α
deriving Repr, DecidableEq

/-- A matched pair of blocks of equal `color`, with `lo < hi` and `dist = hi - lo`. -/
structure Pair (α : Type) where
  lo : Nat
  dist : Nat
  color : α
deriving Repr, DecidableEq

def Pair.toBlocks {α : Type} (p : Pair α) : List (Block α) :=
  [⟨p.lo, p.color⟩, ⟨p.lo + p.dist, p.color⟩]

def pairsToBlocks {α : Type} (ps : List (Pair α)) : List (Block α) :=
  ps.flatMap Pair.toBlocks

@[simp] theorem pairsToBlocks_nil {α : Type} : pairsToBlocks ([] : List (Pair α)) = [] := rfl

@[simp] theorem pairsToBlocks_cons {α : Type} (p : Pair α) (ps : List (Pair α)) :
    pairsToBlocks (p :: ps) = ⟨p.lo, p.color⟩ :: ⟨p.lo + p.dist, p.color⟩ :: pairsToBlocks ps := by
  simp [pairsToBlocks, Pair.toBlocks]

@[simp] theorem pairsToBlocks_append {α : Type} (ps qs : List (Pair α)) :
    pairsToBlocks (ps ++ qs) = pairsToBlocks ps ++ pairsToBlocks qs := by
  simp [pairsToBlocks, List.flatMap_append]

theorem pairsToBlocks_length {α : Type} (ps : List (Pair α)) :
    (pairsToBlocks ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons _ ps ih => simp [ih]; omega

/-- Insert one block into the current unmatched pool: if a matching color is
already waiting, pair them; otherwise add it to the unmatched pool. -/
def insertBlock {α : Type} [DecidableEq α]
    (b : Block α) (ps : List (Pair α)) (us : List (Block α)) :
    List (Pair α) × List (Block α) :=
  match us.find? (fun u => decide (u.color = b.color)) with
  | none => (ps, b :: us)
  | some u =>
    let rest := us.erase u
    if b.pos < u.pos then
      (⟨b.pos, u.pos - b.pos, b.color⟩ :: ps, rest)
    else
      (⟨u.pos, b.pos - u.pos, b.color⟩ :: ps, rest)

/-- Window pairing state invariant for blocks inside `[lo, lo + D)`. -/
structure WindowState {α : Type} (D lo : Nat) (input : List (Block α))
    (ps : List (Pair α)) (us : List (Block α)) : Prop where
  perm : (pairsToBlocks ps ++ us).Perm input
  colorsNodup : (us.map Block.color).Nodup
  distBound : ∀ p ∈ ps, 0 < p.dist ∧ p.dist < D
  posRange : ∀ b ∈ input, lo ≤ b.pos ∧ b.pos < lo + D
  posNodup : (input.map Block.pos).Nodup

theorem WindowState.us_subset {α : Type} {D lo : Nat} {input : List (Block α)}
    {ps : List (Pair α)} {us : List (Block α)}
    (st : WindowState D lo input ps us) : us ⊆ input :=
  fun _ h => st.perm.mem_iff.mp (List.mem_append_right _ h)

theorem WindowState.count {α : Type} {D lo : Nat} {input : List (Block α)}
    {ps : List (Pair α)} {us : List (Block α)}
    (st : WindowState D lo input ps us) :
    2 * ps.length + us.length = input.length := by
  have h := st.perm.length_eq
  rw [List.length_append, pairsToBlocks_length] at h
  exact h

private theorem find_some_mem_color {α : Type} [DecidableEq α] {b : Block α}
    {us : List (Block α)} {u : Block α}
    (hf : us.find? (fun x => decide (x.color = b.color)) = some u) :
    u ∈ us ∧ u.color = b.color := by
  have hp := List.find?_some (p := fun x : Block α => decide (x.color = b.color)) hf
  exact ⟨List.mem_of_find?_eq_some hf, of_decide_eq_true hp⟩

private theorem find_none_not_mem_color {α : Type} [DecidableEq α] {b : Block α}
    {us : List (Block α)}
    (hf : us.find? (fun x => decide (x.color = b.color)) = none) :
    b.color ∉ us.map Block.color := by
  intro hm
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp hm
  have := List.find?_eq_none.mp hf u hu
  simp [eq] at this

private theorem perm_erase_cons {α : Type} [DecidableEq α] {us : List α} {u : α}
    (hu : u ∈ us) : (u :: us.erase u).Perm us := by
  exact (List.perm_cons_erase hu).symm

/-- Folding `insertBlock` over a list of blocks inside one window preserves `WindowState`. -/
def pairWindow {α : Type} [DecidableEq α] (input : List (Block α)) :
    List (Pair α) × List (Block α) :=
  input.foldr (fun b acc => insertBlock b acc.1 acc.2) ([], [])

theorem pairWindow_spec {α : Type} [DecidableEq α] {D lo : Nat} (input : List (Block α))
    (hrange : ∀ b ∈ input, lo ≤ b.pos ∧ b.pos < lo + D)
    (hnd : (input.map Block.pos).Nodup) :
    let res := pairWindow input
    WindowState D lo input res.1 res.2 := by
  induction input with
  | nil =>
    exact ⟨.refl _, by simp [pairWindow], by simp [pairWindow], by simp, by simp⟩
  | cons b rest ih =>
    have rrange : ∀ x ∈ rest, lo ≤ x.pos ∧ x.pos < lo + D :=
      fun x hx => hrange x (List.mem_cons_of_mem _ hx)
    have hnd_map : (b.pos :: rest.map Block.pos).Nodup := hnd
    have nd_cons := List.nodup_cons.mp hnd_map
    have st := ih rrange nd_cons.2
    let res := pairWindow rest
    show WindowState D lo (b :: rest) (insertBlock b res.1 res.2).1 (insertBlock b res.1 res.2).2
    unfold insertBlock
    cases hf : res.2.find? (fun u => decide (u.color = b.color)) with
    | none =>
      refine ⟨?_, ?_, st.distBound, hrange, hnd⟩
      · have h1 : (pairsToBlocks res.1 ++ b :: res.2).Perm (b :: (pairsToBlocks res.1 ++ res.2)) :=
          List.perm_middle
        exact h1.trans (st.perm.cons b)
      · exact List.nodup_cons.mpr ⟨find_none_not_mem_color hf, st.colorsNodup⟩
    | some u =>
      obtain ⟨hu, hcol⟩ := find_some_mem_color hf
      have hu_in : u ∈ rest :=
        st.perm.mem_iff.mp (List.mem_append_right _ hu)
      have hbu_ne : b.pos ≠ u.pos := by
        intro eq
        apply nd_cons.1
        rw [eq]
        exact List.mem_map_of_mem hu_in
      have hb_rng := hrange b (List.mem_cons_self ..)
      have hu_rng := rrange u hu_in
      have hperm_u : res.2.Perm (u :: res.2.erase u) := List.perm_cons_erase hu
      have hsub_colors : ((res.2.erase u).map Block.color).Nodup :=
        st.colorsNodup.sublist (List.erase_sublist.map Block.color)
      dsimp only
      by_cases hlt : b.pos < u.pos
      · simp only [hlt, ite_true]
        refine ⟨?_, hsub_colors, ?_, hrange, hnd⟩
        · have e : b.pos + (u.pos - b.pos) = u.pos := by omega
          have bu : (⟨b.pos, b.color⟩ : Block α) = b := rfl
          have uu : (⟨b.pos + (u.pos - b.pos), b.color⟩ : Block α) = u := by
            cases u
            dsimp only at hcol e ⊢
            subst hcol
            simp [e]
          simp only [pairsToBlocks_cons, bu, uu]
          have h1 : (b :: u :: (pairsToBlocks res.1 ++ res.2.erase u)).Perm
              (b :: (pairsToBlocks res.1 ++ (u :: res.2.erase u))) :=
            List.perm_middle.symm.cons b
          have h2 : (b :: (pairsToBlocks res.1 ++ (u :: res.2.erase u))).Perm
              (b :: (pairsToBlocks res.1 ++ res.2)) :=
            (hperm_u.symm.append_left (pairsToBlocks res.1)).cons b
          exact h1.trans (h2.trans (st.perm.cons b))
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact ⟨by dsimp; omega, by dsimp; omega⟩
          · exact st.distBound p hmem
      · simp only [hlt, ite_false]
        refine ⟨?_, hsub_colors, ?_, hrange, hnd⟩
        · have e : u.pos + (b.pos - u.pos) = b.pos := by omega
          have uu : (⟨u.pos, b.color⟩ : Block α) = u := by
            cases u
            dsimp only at hcol ⊢
            subst hcol
            rfl
          have bu : (⟨u.pos + (b.pos - u.pos), b.color⟩ : Block α) = b := by
            cases b
            dsimp only at e ⊢
            simp [e]
          simp only [pairsToBlocks_cons, uu, bu]
          have h1 : (u :: b :: (pairsToBlocks res.1 ++ res.2.erase u)).Perm
              (b :: u :: (pairsToBlocks res.1 ++ res.2.erase u)) :=
            List.Perm.swap _ _ _
          have h2 : (b :: u :: (pairsToBlocks res.1 ++ res.2.erase u)).Perm
              (b :: (pairsToBlocks res.1 ++ (u :: res.2.erase u))) :=
            List.perm_middle.symm.cons b
          have h3 : (b :: (pairsToBlocks res.1 ++ (u :: res.2.erase u))).Perm
              (b :: (pairsToBlocks res.1 ++ res.2)) :=
            (hperm_u.symm.append_left (pairsToBlocks res.1)).cons b
          exact h1.trans (h2.trans (h3.trans (st.perm.cons b)))
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact ⟨by dsimp; omega, by dsimp; omega⟩
          · exact st.distBound p hmem

/-- Global pairing across all windows `[k*D, (k+1)*D)` for `0 ≤ k < W`. -/
def pairAll {α : Type} [DecidableEq α] (D W : Nat) (blocks : List (Block α)) :
    List (Pair α) × List (Block α) :=
  match W with
  | 0 => ([], [])
  | W + 1 =>
    let r := pairAll D W blocks
    let win := blocks.filter (fun b => decide (W * D ≤ b.pos ∧ b.pos < (W + 1) * D))
    let wres := pairWindow win
    (wres.1 ++ r.1, wres.2 ++ r.2)

/-- Result specification for global window pairing across `W` windows of length `D`. -/
structure GlobalPairing {α : Type} (D maxColors : Nat) (blocks : List (Block α))
    (ps : List (Pair α)) (us : List (Block α)) (W : Nat) : Prop where
  perm : (pairsToBlocks ps ++ us).Perm blocks
  distBound : ∀ p ∈ ps, 0 < p.dist ∧ p.dist < D
  countEq : 2 * ps.length + us.length = blocks.length
  singletonsBound : us.length ≤ maxColors * W
  posNodup : ((pairsToBlocks ps ++ us).map Block.pos).Nodup

theorem pairAll_spec {α : Type} [DecidableEq α] {D W maxColors : Nat}
    (blocks : List (Block α))
    (hD : 0 < D)
    (hbound : ∀ b ∈ blocks, b.pos < W * D)
    (hnd : (blocks.map Block.pos).Nodup)
    (hcolors : ∀ (l : List (Block α)), (l.map Block.color).Nodup → l ⊆ blocks → l.length ≤ maxColors) :
    let res := pairAll D W blocks
    GlobalPairing D maxColors blocks res.1 res.2 W := by
  have _ := hD
  suffices aux : ∀ k : Nat,
      let sub := blocks.filter (fun b => decide (b.pos < k * D))
      let res := pairAll D k blocks
      GlobalPairing D maxColors sub res.1 res.2 k by
    have h := aux W
    have heq : blocks.filter (fun b => decide (b.pos < W * D)) = blocks := by
      rw [List.filter_eq_self]
      intro b hb
      exact decide_eq_true (hbound b hb)
    simpa only [heq] using h
  intro k
  induction k with
  | zero =>
    have hnil : blocks.filter (fun b => decide (b.pos < 0 * D)) = [] := by
      simp
    simp only [pairAll, hnil]
    exact ⟨.refl _, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    let prev := blocks.filter (fun b => decide (b.pos < k * D))
    let win := blocks.filter (fun b => decide (k * D ≤ b.pos ∧ b.pos < (k + 1) * D))
    let curr := blocks.filter (fun b => decide (b.pos < (k + 1) * D))
    have hsplit : curr.Perm (win ++ prev) := by
      have hp : (curr.filter (fun b => decide (k * D ≤ b.pos)) ++
          curr.filter (fun b => !decide (k * D ≤ b.pos))).Perm curr :=
        List.filter_append_perm _ curr
      have hf1 : curr.filter (fun b => decide (k * D ≤ b.pos)) = win := by
        simp only [curr, win, List.filter_filter]
        apply List.filter_congr
        intro b _
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hf2 : curr.filter (fun b => !decide (k * D ≤ b.pos)) = prev := by
        simp only [curr, prev, List.filter_filter]
        apply List.filter_congr
        intro b _
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        have : k * D ≤ (k + 1) * D := Nat.mul_le_mul_right D (Nat.le_succ k)
        constructor
        · rintro ⟨h1, _⟩; omega
        · intro h1; exact ⟨by omega, by omega⟩
      rw [hf1, hf2] at hp
      exact hp.symm
    have hsub_curr : curr.Sublist blocks := List.filter_sublist
    have hnd_curr : (curr.map Block.pos).Nodup := hnd.sublist (hsub_curr.map Block.pos)
    have hnd_wp : ((win ++ prev).map Block.pos).Nodup := (hsplit.map Block.pos).nodup hnd_curr
    rw [List.map_append, List.nodup_append] at hnd_wp
    have hwin_rng : ∀ b ∈ win, k * D ≤ b.pos ∧ b.pos < k * D + D := by
      intro b hb
      have := of_decide_eq_true (List.mem_filter.mp hb).2
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have hlo_eq : k * D + D = (k + 1) * D := by rw [Nat.add_mul, Nat.one_mul]
    have hws := pairWindow_spec (D := D) (lo := k * D) win hwin_rng hnd_wp.1
    let wres := pairWindow win
    let pres := pairAll D k blocks
    show GlobalPairing D maxColors curr (wres.1 ++ pres.1) (wres.2 ++ pres.2) (k + 1)
    have hperm_all : (pairsToBlocks (wres.1 ++ pres.1) ++ (wres.2 ++ pres.2)).Perm curr := by
      rw [pairsToBlocks_append]
      have rearr : (pairsToBlocks wres.1 ++ pairsToBlocks pres.1 ++ (wres.2 ++ pres.2)).Perm
          ((pairsToBlocks wres.1 ++ wres.2) ++ (pairsToBlocks pres.1 ++ pres.2)) := by
        have h1 : (pairsToBlocks wres.1 ++ pairsToBlocks pres.1 ++ (wres.2 ++ pres.2)).Perm
            (pairsToBlocks wres.1 ++ (pairsToBlocks pres.1 ++ wres.2) ++ pres.2) := by
          simp only [List.append_assoc]
          exact .refl _
        have h2 : (pairsToBlocks pres.1 ++ wres.2).Perm (wres.2 ++ pairsToBlocks pres.1) :=
          List.perm_append_comm
        have h3 := (h2.append_left (pairsToBlocks wres.1)).append_right pres.2
        exact h1.trans (h3.trans (by simp only [List.append_assoc]; exact .refl _))
      exact rearr.trans ((hws.perm.append ih.perm).trans hsplit.symm)
    refine ⟨hperm_all, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hws.distBound p h
      · exact ih.distBound p h
    · have hl := hperm_all.length_eq
      rw [List.length_append, pairsToBlocks_length] at hl
      exact hl
    · rw [List.length_append, Nat.mul_succ]
      have hwc : wres.2.length ≤ maxColors :=
        hcolors wres.2 hws.colorsNodup (fun b hb => (List.mem_filter.mp (hws.us_subset hb)).1)
      have hpc : pres.2.length ≤ maxColors * k := ih.singletonsBound
      omega
    · exact (hperm_all.symm.map Block.pos).nodup hnd_curr

/-- Convenience corollary with `W = ceilQuot N D` for blocks strictly below `N`. -/
theorem pairAll_ceil {α : Type} [DecidableEq α] {D N maxColors : Nat}
    (blocks : List (Block α))
    (hD : 0 < D)
    (hbound : ∀ b ∈ blocks, b.pos < N)
    (hnd : (blocks.map Block.pos).Nodup)
    (hcolors : ∀ (l : List (Block α)), (l.map Block.color).Nodup → l ⊆ blocks → l.length ≤ maxColors) :
    let res := pairAll D (ceilQuot N D) blocks
    GlobalPairing D maxColors blocks res.1 res.2 (ceilQuot N D) := by
  apply pairAll_spec blocks hD _ hnd hcolors
  intro b hb
  have := hbound b hb
  have hcov := cover_ceil hD N
  omega

/-- Split a list of length divisible by `2^k` into chunks of strictly increasing
distinct power-of-two lengths, matching the binary expansion of `xs.length`. -/
private theorem splitPow2_div {α : Type} (k m : Nat) (xs : List α)
    (hm : xs.length = 2 ^ k * m) :
    ∃ chunks : List (Nat × List α),
      (chunks.flatMap Prod.snd).Perm xs ∧
      (∀ c ∈ chunks, k ≤ c.1 ∧ c.2.length = 2 ^ c.1) ∧
      (chunks.map Prod.fst).Nodup := by
  by_cases h0 : m = 0
  · subst h0
    simp only [Nat.mul_zero] at hm
    have : xs = [] := List.eq_nil_of_length_eq_zero hm
    subst xs
    exact ⟨[], .refl _, by simp, by simp⟩
  by_cases hodd : m % 2 = 1
  · let head := xs.take (2 ^ k)
    let tail := xs.drop (2 ^ k)
    have htake_len : head.length = 2 ^ k := by
      simp only [head, List.length_take]
      have : 2 ^ k ≤ xs.length := by
        rw [hm]
        exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have htail_len : tail.length = 2 ^ (k + 1) * (m / 2) := by
      simp only [tail, List.length_drop, hm, Nat.pow_succ]
      have hdiv : 2 * (m / 2) + 1 = m := by omega
      have hmul : 2 ^ k * m = 2 ^ k * 2 * (m / 2) + 2 ^ k := by
        calc 2 ^ k * m = 2 ^ k * (2 * (m / 2) + 1) := by rw [hdiv]
          _ = 2 ^ k * (2 * (m / 2)) + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
          _ = 2 ^ k * 2 * (m / 2) + 2 ^ k := by rw [Nat.mul_assoc]
      rw [hmul, Nat.add_sub_cancel]
    obtain ⟨cs, hp, hinv, hnd⟩ := splitPow2_div (k + 1) (m / 2) tail htail_len
    refine ⟨(k, head) :: cs, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons]
      have happ : head ++ tail = xs := List.take_append_drop (2 ^ k) xs
      rw [← happ]
      exact hp.append_left head
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact ⟨Nat.le_refl k, htake_len⟩
      · have := hinv c hmem
        exact ⟨by omega, this.2⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      obtain ⟨c, hc, heq⟩ := List.mem_map.mp hmem
      have := (hinv c hc).1
      omega
  · have hm_eq : 2 * (m / 2) = m := by omega
    have hlen' : xs.length = 2 ^ (k + 1) * (m / 2) := by
      calc xs.length = 2 ^ k * m := hm
        _ = 2 ^ k * (2 * (m / 2)) := by rw [hm_eq]
        _ = 2 ^ k * 2 * (m / 2) := by rw [Nat.mul_assoc]
        _ = 2 ^ (k + 1) * (m / 2) := by rw [Nat.pow_succ]
    obtain ⟨cs, hp, hinv, hnd⟩ := splitPow2_div (k + 1) (m / 2) xs hlen'
    exact ⟨cs, hp, fun c hc => ⟨by have := (hinv c hc).1; omega, (hinv c hc).2⟩, hnd⟩
termination_by m
decreasing_by all_goals omega

/-- Public specification for power-of-two chunking of any list `xs`. -/
structure Pow2Split {α : Type} (xs : List α) (chunks : List (Nat × List α)) : Prop where
  perm : (chunks.flatMap Prod.snd).Perm xs
  sizes : ∀ c ∈ chunks, c.2.length = 2 ^ c.1
  expsNodup : (chunks.map Prod.fst).Nodup

theorem splitPow2_exists {α : Type} (xs : List α) :
    ∃ chunks : List (Nat × List α), Pow2Split xs chunks := by
  obtain ⟨cs, hp, hinv, hnd⟩ := splitPow2_div 0 xs.length xs (by simp)
  exact ⟨cs, hp, fun c hc => (hinv c hc).2, hnd⟩

theorem Pow2Split.sum_pow {α : Type} {xs : List α} {chunks : List (Nat × List α)}
    (sp : Pow2Split xs chunks) :
    (chunks.map (fun c => 2 ^ c.1)).sum = xs.length := by
  have hlen := sp.perm.length_eq
  rw [List.length_flatMap] at hlen
  have hmap : chunks.map (fun c => c.2.length) = chunks.map (fun c => 2 ^ c.1) :=
    List.map_congr_left (fun c hc => sp.sizes c hc)
  rw [← hmap]
  exact hlen

theorem Pow2Split.exps_le_log2 {α : Type} {xs : List α} {chunks : List (Nat × List α)}
    (sp : Pow2Split xs chunks) :
    ∀ c ∈ chunks, c.1 ≤ xs.length.log2 := by
  intro c hc
  have hle : 2 ^ c.1 ≤ xs.length := by
    rw [← sp.sum_pow]
    obtain ⟨s, t, heq⟩ := List.mem_iff_append.mp hc
    rw [heq, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have hne : xs.length ≠ 0 := by
    have : 0 < 2 ^ c.1 := Nat.pow_pos (by decide)
    omega
  exact (Nat.le_log2 hne).mpr hle

theorem Pow2Split.chunks_le {α : Type} {xs : List α} {chunks : List (Nat × List α)}
    (sp : Pow2Split xs chunks) :
    chunks.length ≤ xs.length.log2 + 1 := by
  have hsub : chunks.map Prod.fst ⊆ List.range (xs.length.log2 + 1) := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (Nat.lt_succ_of_le (sp.exps_le_log2 c hc))
  simpa using sp.expsNodup.length_le_of_subset hsub

theorem Pow2Split.merge_cost {α : Type} {xs : List α} {chunks : List (Nat × List α)}
    (sp : Pow2Split xs chunks) :
    (chunks.map (fun c => 2 ^ c.1 - 1)).sum + chunks.length = xs.length := by
  rw [← sp.sum_pow]
  clear sp
  induction chunks with
  | nil => simp
  | cons c cs ih =>
    have hpos : 0 < 2 ^ c.1 := Nat.pow_pos (by decide)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Group elements by a key function into distinct-key buckets. -/
def groupByKey {α β : Type} [DecidableEq α] (key : β → α) (xs : List β) :
    List (α × List β) :=
  xs.foldr (fun x acc =>
    let k := key x
    match acc.find? (fun p => decide (p.1 = k)) with
    | none => (k, [x]) :: acc
    | some _ => acc.map (fun p => if p.1 = k then (p.1, x :: p.2) else p)) []

structure KeyGroups {α β : Type} (key : β → α) (xs : List β)
    (gs : List (α × List β)) : Prop where
  perm : (gs.flatMap Prod.snd).Perm xs
  keysNodup : (gs.map Prod.fst).Nodup
  bucketMatch : ∀ g ∈ gs, g.2 ≠ [] ∧ ∀ x ∈ g.2, key x = g.1

private theorem group_insert_spec {α β : Type} [DecidableEq α]
    {key : β → α} {x : β} {rest : List β} {gs : List (α × List β)}
    (st : KeyGroups key rest gs) :
    let k := key x
    let gs' := match gs.find? (fun p => decide (p.1 = k)) with
      | none => (k, [x]) :: gs
      | some _ => gs.map (fun p => if p.1 = k then (p.1, x :: p.2) else p)
    KeyGroups key (x :: rest) gs' := by
  dsimp only
  cases hf : gs.find? (fun p => decide (p.1 = key x)) with
  | none =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.flatMap_cons]
      exact st.perm.cons x
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, st.keysNodup⟩
      intro hm
      obtain ⟨g, hg, heq⟩ := List.mem_map.mp hm
      have := List.find?_eq_none.mp hf g hg
      simp [heq] at this
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hm
      · exact ⟨by simp, by simp⟩
      · exact st.bucketMatch g hm
  | some p =>
    have hp_mem : p ∈ gs := List.mem_of_find?_eq_some hf
    have hp_key : p.1 = key x :=
      of_decide_eq_true (List.find?_some (p := fun q : α × List β => decide (q.1 = key x)) hf)
    have hmap_fst : (gs.map (fun q => if q.1 = key x then (q.1, x :: q.2) else q)).map Prod.fst =
        gs.map Prod.fst := by
      rw [List.map_map]
      apply List.map_congr_left
      intro q _
      show (if q.1 = key x then (q.1, x :: q.2) else q).1 = q.1
      split <;> rfl
    have hperm_step :
        ((gs.map (fun q => if q.1 = key x then (q.1, x :: q.2) else q)).flatMap Prod.snd).Perm
          (x :: gs.flatMap Prod.snd) := by
      obtain ⟨l1, l2, hgs⟩ := List.mem_iff_append.mp hp_mem
      have hnd_keys := st.keysNodup
      rw [hgs, List.map_append, List.map_cons, List.nodup_append] at hnd_keys
      have hne_l1 : ∀ q ∈ l1, q.1 ≠ key x := by
        intro q hq heq
        exact hnd_keys.2.2 q.1 (List.mem_map_of_mem hq) p.fst (List.mem_cons_self ..)
          (heq.trans hp_key.symm)
      have hne_l2 : ∀ q ∈ l2, q.1 ≠ key x := by
        intro q hq heq
        have hnd2 := List.nodup_cons.mp hnd_keys.2.1
        apply hnd2.1
        rw [hp_key, ← heq]
        exact List.mem_map_of_mem hq
      have hmap1 : l1.map (fun q => if q.1 = key x then (q.1, x :: q.2) else q) = l1 := by
        calc l1.map (fun q => if q.1 = key x then (q.1, x :: q.2) else q)
            = l1.map id := List.map_congr_left (fun q hq => by simp [hne_l1 q hq])
          _ = l1 := List.map_id l1
      have hmap2 : l2.map (fun q => if q.1 = key x then (q.1, x :: q.2) else q) = l2 := by
        calc l2.map (fun q => if q.1 = key x then (q.1, x :: q.2) else q)
            = l2.map id := List.map_congr_left (fun q hq => by simp [hne_l2 q hq])
          _ = l2 := List.map_id l2
      rw [hgs, List.map_append, List.map_cons, hmap1, hmap2]
      simp only [hp_key, ite_true, List.flatMap_append, List.flatMap_cons]
      exact List.perm_middle
    refine ⟨hperm_step.trans (st.perm.cons x), ?_, ?_⟩
    · rw [hmap_fst]; exact st.keysNodup
    · intro g hg
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
      by_cases he : q.1 = key x
      · simp only [he, ite_true]
        refine ⟨by simp, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact ((st.bucketMatch q hq).2 y hy').trans he
      · simp only [he, ite_false]
        exact st.bucketMatch q hq

theorem groupByKey_spec {α β : Type} [DecidableEq α] (key : β → α) (xs : List β) :
    KeyGroups key xs (groupByKey key xs) := by
  induction xs with
  | nil => exact ⟨.refl _, by simp [groupByKey], by simp [groupByKey]⟩
  | cons x rest ih =>
    exact group_insert_spec ih

/-- Every group key appears in a nodup list, so if a bound holds on nodup lists
of keys, the number of buckets is bounded by `maxColors`. -/
theorem KeyGroups.length_le {α β : Type} {key : β → α} {xs : List β}
    {gs : List (α × List β)} {maxColors : Nat}
    (kg : KeyGroups key xs gs)
    (hbound : ∀ (l : List α), l.Nodup → l.length ≤ maxColors) :
    gs.length ≤ maxColors := by
  have := hbound (gs.map Prod.fst) kg.keysNodup
  simpa using this

#print axioms pairWindow_spec
#print axioms pairAll_spec
#print axioms pairAll_ceil
#print axioms splitPow2_exists
#print axioms Pow2Split.chunks_le
#print axioms Pow2Split.merge_cost
#print axioms groupByKey_spec

end Shift.Exact
