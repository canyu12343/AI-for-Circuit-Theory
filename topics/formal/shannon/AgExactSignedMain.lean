import AgExactSignedUpper
import AgExactAsymp

/-!
# A01 Signed NAF Exact Minimum Depth — Complete Upper & Lower Theorem

Combines:
- `AgExactPairs`: window pairing & power-of-two chunking
- `AgExactUnsigned`: `build_uniform_pow2_groups` (pure positive odd `GroupWire` trees)
- `AgExactSigned`: `toNAF`, `nafWt`, `nafWt_min_weight`, `signed_circuit_depth_lower`
- `AgExactSignedUpper`: edge-signed `SignedPlan` / `SignedTimed` / `SignedAtMost`,
  `embed_timed`, `finish_sbits`, `naf_colors_le`, `extractSBlocks_spec`
- `AgExactAsymp`: `exact_transpose_cost_bound`

Key theorems:
1. `exact_signed_odd`: for every odd `0 < x < 2^w`, any `b > 0, D > 0`, with
   `W = w + 1` and `N = ceilQuot W b`:
   there exists an edge-signed odd-magnitude physical circuit
   `SignedAtMost (2 ^ W) (rank (nafWt x)) x a` (NO `+1` slack!) with gate count
   `a.length ≤ D + p + u + 4 * 2^b * b * (N.log2 + 1)`,
   where `2 * p + u ≤ N` and `u ≤ 2 * 2^b * ceilQuot N D`.
2. `exact_signed_tight`: pairs `exact_signed_odd` with the general rational-shift
   lower bound `∀ S d, Shift.Depth.Circuit S d (x : Int) → rank (nafWt x) ≤ d`.
3. `exact_signed_asymp`: instantiates `b = L - 4*h, D = W / L^2` (`L = W.log2 ≥ 256`,
   `h = rank L`, `W = w + 1`) to get
   `2 * L^2 * a.length ≤ L * W + 34 * W * h` at exact depth `rank (nafWt x)`.

No `Mathlib` import is used. Everything runs on Lean 4.36.0 `Std` only.
-/
namespace Shift.Exact

open Shift.Positive

/-! ## 1. Helper lemmas for signed block transpose -/

private theorem perm_sum_int {l r : List Int} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

private theorem perm_flatMap' {α β : Type} (f : α → List β) {l r : List α} (p : l.Perm r) :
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

private theorem mul_add_div_eq' {b x u : Nat} (hb : 0 < b) (hu : u < b) :
    (b * x + u) / b = x := by
  rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hu, Nat.add_zero]

private theorem log2_le_of_le' {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases hm : m = 0
  · subst hm; simp
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hm) h)

private theorem nodup_map_inj' {α β : Type} {f : α → β} {l : List α}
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

/-- In `groupSum b ts = 2^(b*m) * u` with `u` odd, `b > 0`, `ts.Nodup`,
`m` is necessarily a lower bound for every element of `ts`. -/
private theorem min_of_groupSum_eq {b m u : Nat} {ts : List Nat}
    (hb : 0 < b) (hnd : ts.Nodup) (hodd : u % 2 = 1)
    (heq : groupSum b ts = 2 ^ (b * m) * u) :
    ∀ t ∈ ts, m ≤ t := by
  by_cases hempty : ts = []
  · subst hempty; simp
  have hex_min : ∃ mn ∈ ts, ∀ t ∈ ts, mn ≤ t := by
    clear heq hnd
    induction ts with
    | nil => contradiction
    | cons a rr ihr =>
      cases rr with
      | nil => exact ⟨a, List.mem_cons_self .., by simp⟩
      | cons _ _ =>
        obtain ⟨k, hk, hle⟩ := ihr (by simp)
        by_cases hak : a ≤ k
        · refine ⟨a, List.mem_cons_self .., fun t ht => ?_⟩
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact Nat.le_refl _
          · exact Nat.le_trans hak (hle t ht')
        · refine ⟨k, List.mem_cons_of_mem _ hk, fun t ht => ?_⟩
          rcases List.mem_cons.mp ht with rfl | ht'
          · omega
          · exact hle t ht'
  obtain ⟨mn, hmn_mem, hmn_min⟩ := hex_min
  suffices hle : m ≤ mn from fun t ht => Nat.le_trans hle (hmn_min t ht)
  obtain ⟨s1, s2, hts⟩ := List.mem_iff_append.mp hmn_mem
  let rest := s1 ++ s2
  have hperm : ts.Perm (mn :: rest) := by rw [hts]; exact List.perm_middle
  have hnd_p := hperm.nodup hnd
  rw [List.nodup_cons] at hnd_p
  have hgt : ∀ r ∈ rest, b * mn + 1 ≤ b * r := by
    intro r hr
    have hr_mem : r ∈ ts := hperm.mem_iff.mpr (List.mem_cons_of_mem _ hr)
    have hne : r ≠ mn := fun e => hnd_p.1 (e ▸ hr)
    have hmin_r := hmn_min r hr_mem
    have hlt : mn < r := by omega
    have := Nat.mul_lt_mul_of_pos_left hlt hb
    omega
  have hdvd_rest : 2 ^ (b * mn + 1) ∣ groupSum b rest := by
    have haux : ∀ ls : List Nat, (∀ r ∈ ls, b * mn + 1 ≤ b * r) →
        2 ^ (b * mn + 1) ∣ groupSum b ls := by
      intro ls
      induction ls with
      | nil => intro _; simp [groupSum]
      | cons r rr ihr =>
        intro hgt'
        rw [groupSum_cons]
        exact Nat.dvd_add (Nat.pow_dvd_pow 2 (hgt' r (List.mem_cons_self ..)))
          (ihr (fun x hx => hgt' x (List.mem_cons_of_mem _ hx)))
    exact haux rest hgt
  obtain ⟨q, hq⟩ := hdvd_rest
  have hgs : groupSum b ts = 2 ^ (b * mn) * (1 + 2 * q) := by
    rw [groupSum_perm b hperm, groupSum_cons, hq, Nat.pow_succ,
      Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  apply Classical.byContradiction
  intro hlt_m
  have hlt_exp : b * mn + 1 ≤ b * m := by
    have := Nat.mul_lt_mul_of_pos_left (show mn < m by omega) hb
    omega
  have h1 : 2 ^ (b * mn) * (1 + 2 * q) = 2 ^ (b * mn) * (2 ^ (b * m - b * mn) * u) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega), ← hgs, heq]
  have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h1
  have hpos_d : 0 < b * m - b * mn := by omega
  have _ := hodd
  cases hd : b * m - b * mn with
  | zero => omega
  | succ k =>
    rw [hd, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc] at hcancel
    omega

/-- Distinct natural numbers `ts` with `b * t < W` satisfy `groupSum b ts < 2^W`. -/
private theorem groupSum_lt_pow {b W : Nat} (hb : 0 < b) (ts : List Nat)
    (hnd : ts.Nodup) (hlt : ∀ t ∈ ts, b * t < W) :
    groupSum b ts < 2 ^ W := by
  suffices aux : ∀ (M : Nat) (ls : List Nat), ls.Nodup → (∀ t ∈ ls, b * t < M) →
      groupSum b ls < 2 ^ M from aux W ts hnd hlt
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro ls hnd' hlt'
    by_cases hempty : ls = []
    · subst hempty; simp [groupSum]; exact Nat.pow_pos (by decide)
    have hex_max : ∃ mx ∈ ls, ∀ u ∈ ls, u ≤ mx := by
      clear ih hnd' hlt'
      induction ls with
      | nil => contradiction
      | cons a rr ihr =>
        cases rr with
        | nil => exact ⟨a, List.mem_cons_self .., by simp⟩
        | cons _ _ =>
          obtain ⟨m, hm, hle⟩ := ihr (by simp)
          by_cases hab : m ≤ a
          · refine ⟨a, List.mem_cons_self .., fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Nat.le_refl _
            · exact Nat.le_trans (hle u hu') hab
          · refine ⟨m, List.mem_cons_of_mem _ hm, fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · omega
            · exact hle u hu'
    obtain ⟨mx, hmx_mem, hmx_max⟩ := hex_max
    obtain ⟨s1, s2, hls⟩ := List.mem_iff_append.mp hmx_mem
    let rest := s1 ++ s2
    have hperm : ls.Perm (mx :: rest) := by rw [hls]; exact List.perm_middle
    have hnd_p := hperm.nodup hnd'
    rw [List.nodup_cons] at hnd_p
    have hrest_lt : ∀ u ∈ rest, b * u < b * mx := by
      intro u hu
      have hu_mem : u ∈ ls := hperm.mem_iff.mpr (List.mem_cons_of_mem _ hu)
      have hne : u ≠ mx := fun heq => hnd_p.1 (heq ▸ hu)
      have hle := hmx_max u hu_mem
      exact Nat.mul_lt_mul_of_pos_left (by omega) hb
    have hmx_lt : b * mx < M := hlt' mx hmx_mem
    have hrec := ih (b * mx) hmx_lt rest hnd_p.2 hrest_lt
    have hsum_eq : groupSum b ls = 2 ^ (b * mx) + groupSum b rest := by
      rw [groupSum_perm b hperm, groupSum_cons]
    have hpow_le : 2 ^ (b * mx + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at hpow_le
    omega

/-- Deduplicate a list preserving membership. -/
private def sdedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let ys := sdedup xs
    if x ∈ ys then ys else x :: ys

private theorem sdedup_spec {α : Type} [DecidableEq α] (xs : List α) :
    (sdedup xs).Nodup ∧ ∀ x, x ∈ sdedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨by simp [sdedup], by simp [sdedup]⟩
  | cons x xs ih =>
    dsimp only [sdedup]
    by_cases hm : x ∈ sdedup xs
    · simp only [hm, ite_true]
      refine ⟨ih.1, fun y => ?_⟩
      rw [ih.2]
      exact ⟨List.mem_cons_of_mem _, fun h => (List.mem_cons.mp h).elim (fun e => e ▸ (ih.2 x).mp hm) id⟩
    · simp only [hm, ite_false]
      exact ⟨List.nodup_cons.mpr ⟨hm, ih.1⟩, fun y => by simp only [List.mem_cons, ih.2]⟩

private theorem sdist_list_le {D : Nat} {ds : List Nat}
    (hnd : ds.Nodup) (hb : ∀ d ∈ ds, 0 < d ∧ d < D) :
    ds.length ≤ D - 1 := by
  have hsub : ds ⊆ (List.range (D - 1)).map (· + 1) := by
    intro d hd
    have h := hb d hd
    exact List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
  simpa using hnd.length_le_of_subset hsub

private theorem build_sdist_table {b cap : Nat} (ds : List Nat)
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
      simpa using odd_join 1 1 (b * d) rfl hd
    refine ⟨(g, 1) :: a, .step ok (Ready.unit a 0) (Ready.unit a 0) hd hbd, by simp [len], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · rw [← hg_val]; exact Ready.head hodd
    · exact (tab y hmem).mono (fun _ h => List.mem_cons_of_mem _ h)

/-- Helper: evaluate a flat list of single-digit terms from one color digit `(r, neg)`
replicated over a group of block positions `ts`. -/
private def repDigitSupp (b : Nat) (ts : List Nat) (d : SDigit) : List SDigit :=
  ts.map (fun t => (b * t + d.1, d.2))

private theorem evalNAF_repDigit (b : Nat) (ts : List Nat) (d : SDigit) :
    evalNAF (repDigitSupp b ts d) =
      Shift.Depth.signed d.2 ((2 : Int) ^ d.1 * (groupSum b ts : Int)) := by
  induction ts with
  | nil => simp [repDigitSupp, evalNAF, groupSum, Shift.Depth.signed]
  | cons t rr ih =>
    simp only [repDigitSupp, List.map_cons, evalNAF_cons, groupSum_cons]
    change sdigitVal (b * t + d.1, d.2) + evalNAF (repDigitSupp b rr d) =
      Shift.Depth.signed d.2 ((2 : Int) ^ d.1 * ((2 ^ (b * t) + groupSum b rr : Nat) : Int))
    rw [ih]
    have hterm : sdigitVal (b * t + d.1, d.2) =
        Shift.Depth.signed d.2 ((2 : Int) ^ d.1 * ((2 ^ (b * t) : Nat) : Int)) := by
      unfold sdigitVal
      rw [Int.pow_add]
      cases d.2 <;> simp [Shift.Depth.signed, Int.mul_comm]
    rw [hterm]
    push_cast
    cases d.2 <;> simp [Shift.Depth.signed, Int.mul_add] <;> omega

/-- Transpose a list of positive odd `GroupWire`s (already embedded in `SignedPlan`)
across all signed digits of one color `c`. -/
private theorem transpose_signed_groups {b W : Nat} (hb : 0 < b)
    (a : SignedPlan) (c : List SDigit) (outs : List GroupWire)
    (hc_na : NonAdj c) (hc_lt : ∀ d ∈ c, d.1 < b)
    (hvalid : ∀ o ∈ outs, o.minPos ∈ o.ts ∧ o.ts.Nodup ∧
      groupSum b o.ts = 2 ^ (b * o.minPos) * o.val ∧
      o.ts.length = 2 ^ o.level ∧ SignedReady a o.val o.level ∧ o.val < 2 ^ W)
    (hdis : (outs.flatMap GroupWire.ts).Nodup) :
    ∃ pkts : List SBitPacket,
      SBitBin W a pkts ∧
      pkts.length = outs.length * c.length ∧
      (pkts.map SBitPacket.bit).Nodup ∧
      (∀ e ∈ pkts.map SBitPacket.bit,
        ∃ t ∈ outs.flatMap GroupWire.ts, ∃ r < b, e = b * t + r) ∧
      (pkts.flatMap SBitPacket.supp).Perm
        ((outs.flatMap GroupWire.ts).flatMap (fun t => shiftNAF (b * t) c)) ∧
      sbitCash SBitPacket.room pkts = c.length * (outs.flatMap GroupWire.ts).length := by
  have hc_pos_nd : (c.map Prod.fst).Nodup := by
    have hmono : ∀ {u : SDigit} {ls' : List SDigit}, NonAdj (u :: ls') →
        ∀ v ∈ ls', u.1 < v.1 := by
      intro u ls' hna'
      induction ls' generalizing u with
      | nil => simp
      | cons w wr ihw =>
        cases hna' with
        | cons g tl' =>
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · omega
          · have := ihw tl' v hv'; omega
    have haux_nd : ∀ ls : List SDigit, NonAdj ls → (ls.map Prod.fst).Nodup := by
      intro ls hna
      induction hna with
      | nil => simp
      | single _ => simp
      | @cons x y rr gap tl ih =>
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih⟩
        intro hm
        obtain ⟨z, hz, heq⟩ := List.mem_map.mp hm
        have hge := hmono (.cons gap tl) z hz
        omega
    exact haux_nd c hc_na
  have hc_nd : c.Nodup := by
    have haux : ∀ ls : List SDigit, (ls.map Prod.fst).Nodup → ls.Nodup := by
      intro ls hnd'
      induction ls with
      | nil => simp
      | cons u rr ihr =>
        rw [List.map_cons, List.nodup_cons] at hnd'
        exact List.nodup_cons.mpr ⟨fun hm => hnd'.1 (List.mem_map_of_mem hm), ihr hnd'.2⟩
    exact haux c hc_pos_nd
  induction outs with
  | nil =>
    exact ⟨[], by simp [SBitBin], by simp, by simp, by simp, .refl _, by simp⟩
  | cons o rest iho =>
    rw [List.flatMap_cons, List.nodup_append] at hdis
    obtain ⟨hmin_mem, hts_nd, hgs, hlen_pow, hsr, hval_lt⟩ := hvalid o (List.mem_cons_self ..)
    obtain ⟨rpkts, hrbin, hrlen, hrnd, hrbit, hrsupp, hrroom⟩ :=
      iho (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) hdis.2.1
    let opkts : List SBitPacket := c.map (fun d =>
      ⟨b * o.minPos + d.1,
       Shift.Depth.signed d.2 ((2 : Int) ^ d.1 * (groupSum b o.ts : Int)),
       o.level,
       repDigitSupp b o.ts d⟩)
    have hge_min_all : ∀ t ∈ o.ts, o.minPos ≤ t :=
      min_of_groupSum_eq hb hts_nd hsr.1 hgs
    have hop_bin : SBitBin W a opkts := by
      intro p hp
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
      refine ⟨?_, evalNAF_repDigit b o.ts d, ?_, o.val, d.2, hsr.1, hval_lt, hsr, ?_⟩
      · obtain ⟨s1, s2, hts⟩ := List.mem_iff_append.mp hmin_mem
        change (o.ts.map (fun t => (b * t + d.1, d.2))) ≠ []
        rw [hts]; simp
      · intro u hu
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        exact Nat.add_le_add_right (Nat.mul_le_mul_left b (hge_min_all t ht)) d.1
      · dsimp only
        rw [hgs]
        push_cast
        rw [Int.pow_add]
        cases d.2 <;> simp [Shift.Depth.signed] <;> ac_rfl
    have hop_len : opkts.length = c.length := by simp [opkts]
    have hop_nd : (opkts.map SBitPacket.bit).Nodup := by
      rw [List.map_map]
      have hinj : ∀ d1 ∈ c, ∀ d2 ∈ c, b * o.minPos + d1.1 = b * o.minPos + d2.1 → d1 = d2 := by
        intro d1 h1 d2 h2 heq
        have hf : d1.1 = d2.1 := by omega
        have haux_nd : ∀ {ls' : List SDigit}, (ls'.map Prod.fst).Nodup →
            ∀ x ∈ ls', ∀ y ∈ ls', x.1 = y.1 → x = y := by
          intro ls' hnd'
          induction ls' with
          | nil => simp
          | cons u rr ihr =>
            rw [List.map_cons, List.nodup_cons] at hnd'
            intro x hx y hy hxy
            rcases List.mem_cons.mp hx with rfl | hx' <;>
              rcases List.mem_cons.mp hy with rfl | hy'
            · rfl
            · exact absurd (hxy ▸ List.mem_map_of_mem hy') hnd'.1
            · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx') hnd'.1
            · exact ihr hnd'.2 x hx' y hy' hxy
        exact haux_nd hc_pos_nd d1 h1 d2 h2 hf
      exact nodup_map_inj' hinj hc_nd
    have hop_bit : ∀ e ∈ opkts.map SBitPacket.bit,
        ∃ t ∈ o.ts, ∃ r < b, e = b * t + r := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hp
      exact ⟨o.minPos, hmin_mem, d.1, hc_lt d hd', rfl⟩
    have hdis_op_rp : ∀ e1 ∈ opkts.map SBitPacket.bit, ∀ e2 ∈ rpkts.map SBitPacket.bit, e1 ≠ e2 := by
      intro e1 h1 e2 h2 heq
      obtain ⟨t1, ht1, r1, hr1, rfl⟩ := hop_bit e1 h1
      obtain ⟨t2, ht2, r2, hr2, rfl⟩ := hrbit e2 h2
      have hteq : t1 = t2 := by
        have hd1 := mul_add_div_eq' hb hr1 (x := t1)
        have hd2 := mul_add_div_eq' hb hr2 (x := t2)
        rw [← hd1, ← hd2, heq]
      exact hdis.2.2 t1 ht1 t2 ht2 hteq
    have hop_supp : (opkts.flatMap SBitPacket.supp).Perm
        (o.ts.flatMap (fun t => shiftNAF (b * t) c)) := by
      have hswap : ∀ (cs' : List SDigit) (ts' : List Nat),
          (cs'.flatMap (fun d => ts'.map (fun t => (b * t + d.1, d.2)))).Perm
          (ts'.flatMap (fun t => cs'.map (fun d => (d.1 + b * t, d.2)))) := by
        intro cs' ts'
        induction cs' with
        | nil =>
          simp only [List.flatMap_nil, List.map_nil]
          have : ts'.flatMap (fun _ => ([] : List SDigit)) = [] := by
            induction ts' with
            | nil => rfl
            | cons _ _ ih => exact ih
          rw [this]
        | cons d dr ihc =>
          simp only [List.flatMap_cons]
          have hstep : (ts'.map (fun t => (b * t + d.1, d.2)) ++
              dr.flatMap (fun e => ts'.map (fun t => (b * t + e.1, e.2)))).Perm
            (ts'.map (fun t => (d.1 + b * t, d.2)) ++
              ts'.flatMap (fun t => dr.map (fun e => (e.1 + b * t, e.2)))) := by
            have hcomm : ts'.map (fun t => (b * t + d.1, d.2)) =
                ts'.map (fun t => (d.1 + b * t, d.2)) :=
              List.map_congr_left (fun t _ => by congr 1; omega)
            rw [hcomm]
            exact ihc.append_left _
          have hmerge : (ts'.map (fun t => (d.1 + b * t, d.2)) ++
              ts'.flatMap (fun t => dr.map (fun e => (e.1 + b * t, e.2)))).Perm
            (ts'.flatMap (fun t => (d.1 + b * t, d.2) :: dr.map (fun e => (e.1 + b * t, e.2)))) := by
            clear ihc hstep
            induction ts' with
            | nil => exact .refl _
            | cons t tr iht =>
              simp only [List.map_cons, List.flatMap_cons, List.cons_append]
              apply List.Perm.cons
              have hm : (tr.map (fun u => (d.1 + b * u, d.2)) ++
                  (dr.map (fun e => (e.1 + b * t, e.2)) ++
                    tr.flatMap (fun u => dr.map (fun e => (e.1 + b * u, e.2))))).Perm
                (dr.map (fun e => (e.1 + b * t, e.2)) ++
                  (tr.map (fun u => (d.1 + b * u, d.2)) ++
                    tr.flatMap (fun u => dr.map (fun e => (e.1 + b * u, e.2))))) := by
                have h1 := (List.perm_append_comm
                  (l₁ := tr.map (fun u => (d.1 + b * u, d.2)))
                  (l₂ := dr.map (fun e => (e.1 + b * t, e.2)))).append_right
                  (tr.flatMap (fun u => dr.map (fun e => (e.1 + b * u, e.2))))
                simpa only [List.append_assoc] using h1
              exact hm.trans (iht.append_left _)
          simpa only [List.map_cons] using hstep.trans hmerge
      have h1 : opkts.flatMap SBitPacket.supp =
          c.flatMap (fun d => o.ts.map (fun t => (b * t + d.1, d.2))) := by
        have haux : ∀ cs' : List SDigit,
            (cs'.map (fun d =>
              (⟨b * o.minPos + d.1,
                Shift.Depth.signed d.2 ((2 : Int) ^ d.1 * (groupSum b o.ts : Int)),
                o.level,
                repDigitSupp b o.ts d⟩ : SBitPacket))).flatMap SBitPacket.supp =
            cs'.flatMap (fun d => o.ts.map (fun t => (b * t + d.1, d.2))) := by
          intro cs'
          induction cs' with
          | nil => rfl
          | cons d dr ihr =>
            simp only [List.map_cons, List.flatMap_cons]
            rw [ihr]; rfl
        exact haux c
      rw [h1]
      exact hswap c o.ts
    have hop_room : sbitCash SBitPacket.room opkts = c.length * o.ts.length := by
      have hsum_room : ∀ ls' : List SDigit,
          sbitCash SBitPacket.room
            (ls'.map (fun d =>
              (⟨b * o.minPos + d.1,
                Shift.Depth.signed d.2 ((2 : Int) ^ d.1 * (groupSum b o.ts : Int)),
                o.level,
                repDigitSupp b o.ts d⟩ : SBitPacket))) =
          ls'.length * 2 ^ o.level := by
        intro ls'
        induction ls' with
        | nil => simp
        | cons _ rr ihr =>
          simp only [List.map_cons, sbitCash_cons, SBitPacket.room, List.length_cons, ihr,
            Nat.succ_mul]
          omega
      rw [show opkts = _ from rfl, hsum_room, ← hlen_pow]
    refine ⟨opkts ++ rpkts, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact (List.mem_append.mp hp).elim (hop_bin p) (hrbin p)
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
    · rw [List.flatMap_append, List.flatMap_cons, List.flatMap_append]
      exact hop_supp.append hrsupp
    · rw [sbitCash_append, hop_room, hrroom, List.flatMap_cons, List.length_append, Nat.mul_add]

/-! ## 2. Build positive group wires for all colors, then embed and transpose -/

/-- For one signed color `c`, build its pair and singleton `GroupWire` lists in the
shared positive `Plan` (`cap = 2^W - 1`). -/
private theorem build_scolor_groups {b W N : Nat} (hb : 0 < b)
    {a : Plan} (c : List SDigit)
    (ps : List (Pair (List SDigit))) (us : List (Block (List SDigit)))
    (ok : Timed (2 ^ W - 1) a)
    (hdist_tab : ∀ p ∈ ps, Ready a (1 + 2 ^ (b * p.dist)) 1 ∧ 0 < p.dist)
    (hnd : ((pairsToBlocks ps ++ us).map Block.pos).Nodup)
    (hplen : ps.length ≤ N) (hulen : us.length ≤ N)
    (hlt_W : ∀ t ∈ (pairsToBlocks ps ++ us).map Block.pos, b * t < W) :
    ∃ (a' : Plan) (outs : List GroupWire),
      Timed (2 ^ W - 1) a' ∧ a ⊆ a' ∧
      a'.length ≤ a.length + ps.length + us.length ∧
      outs.length ≤ 2 * (N.log2 + 1) ∧
      (∀ o ∈ outs, GroupValid b a' o ∧ o.ts.length = 2 ^ o.level) ∧
      (outs.flatMap GroupWire.ts).Perm ((pairsToBlocks ps ++ us).map Block.pos) := by
  have _ := c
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
  have hpw_valid : ∀ g ∈ pairWires, GroupValid b a g ∧ g.level = 1 ∧ g.ts.length = 2 ^ 1 := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hready, hdpos⟩ := hdist_tab p hp
    have hnd_pair : ([p.lo, p.lo + p.dist] : List Nat).Nodup := by simp; omega
    have hsum_pair : groupSum b [p.lo, p.lo + p.dist] =
        2 ^ (b * p.lo) * (1 + 2 ^ (b * p.dist)) := by
      simp only [groupSum_cons, groupSum_nil, Nat.add_zero, Nat.mul_add, Nat.mul_one]
      rw [Nat.pow_add]
    exact ⟨⟨List.mem_cons_self .., hnd_pair, hready, hsum_pair⟩, rfl, rfl⟩
  have hpw_dis : (pairWires.flatMap GroupWire.ts).Nodup := by rw [hpw_flat]; exact hnd.1
  have hpw_lim : (pairWires.map (fun g => groupSum b g.ts)).sum ≤ 2 ^ W - 1 := by
    rw [hpw_sum]
    have := groupSum_lt_pow hb ((pairsToBlocks ps).map Block.pos) hnd.1
      (fun t ht => hlt_W t (by rw [List.map_append]; exact List.mem_append_left _ ht))
    omega
  obtain ⟨a1, pouts, ok1, sub1, plen1, pcnt1, pval1, pperm1⟩ :=
    build_uniform_pow2_groups hb 1 pairWires ok hpw_valid hpw_dis hpw_lim
  let mkSing : Block (List SDigit) → GroupWire :=
    fun u => GroupWire.mk [u.pos] u.pos 1 0
  let singWires : List GroupWire := us.map mkSing
  have hsw_flat : singWires.flatMap GroupWire.ts = us.map Block.pos := by
    have haux : ∀ ls : List (Block (List SDigit)),
        (ls.map mkSing).flatMap GroupWire.ts = ls.map Block.pos := by
      intro ls
      induction ls with
      | nil => simp
      | cons u rest ihu =>
        simp only [List.map_cons, List.flatMap_cons, mkSing, List.cons_append, List.nil_append, ihu]
    exact haux us
  have hsw_sum : (singWires.map (fun g => groupSum b g.ts)).sum =
      groupSum b (us.map Block.pos) := by
    rw [← hsw_flat]
    clear hsw_flat hpw_flat hpw_sum hpw_valid hpw_dis hpw_lim hdist_tab hnd hplen hulen hlt_W
    induction singWires with
    | nil => simp
    | cons g rest ihr => simp [ihr]
  have hsw_valid : ∀ g ∈ singWires, GroupValid b a1 g ∧ g.level = 0 ∧ g.ts.length = 2 ^ 0 := by
    intro g hg
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨⟨List.mem_cons_self .., List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
      Ready.unit a1 0, by simp [groupSum, mkSing]⟩, rfl, rfl⟩
  have hsw_dis : (singWires.flatMap GroupWire.ts).Nodup := by rw [hsw_flat]; exact hnd.2.1
  have hsw_lim : (singWires.map (fun g => groupSum b g.ts)).sum ≤ 2 ^ W - 1 := by
    rw [hsw_sum]
    have := groupSum_lt_pow hb (us.map Block.pos) hnd.2.1
      (fun t ht => hlt_W t (by rw [List.map_append]; exact List.mem_append_right _ ht))
    omega
  obtain ⟨a2, souts, ok2, sub2, slen2, scnt2, sval2, sperm2⟩ :=
    build_uniform_pow2_groups hb 0 singWires ok1 hsw_valid hsw_dis hsw_lim
  have hp_log : pairWires.length.log2 ≤ N.log2 := by
    have : pairWires.length = ps.length := by simp [pairWires]
    rw [this]; exact log2_le_of_le' hplen
  have hs_log : singWires.length.log2 ≤ N.log2 := by
    have : singWires.length = us.length := by simp [singWires]
    rw [this]; exact log2_le_of_le' hulen
  refine ⟨a2, pouts ++ souts, ok2, fun _ h => sub2 (sub1 h), ?_, ?_, ?_, ?_⟩
  · have hl1 : pairWires.length = ps.length := by simp [pairWires]
    have hl2 : singWires.length = us.length := by simp [singWires]
    omega
  · rw [List.length_append]; omega
  · intro o ho
    rcases List.mem_append.mp ho with h | h
    · exact ⟨(pval1 o h).1.mono sub2, (pval1 o h).2⟩
    · exact sval2 o h
  · rw [List.flatMap_append, List.map_append]
    exact (hpw_flat ▸ pperm1).append (hsw_flat ▸ sperm2)

/-- Compile all signed color buckets into one shared `Plan` (`cap = 2^W - 1`)
and return per-color `(color, outs)` pairs ready for embedding & transposition. -/
private theorem compile_all_scolors {b W N : Nat} (hb : 0 < b)
    (a : Plan) (ok : Timed (2 ^ W - 1) a)
    (cs : List (List SDigit)) (hcs_nd : cs.Nodup)
    (hcs_ok : ∀ c ∈ cs, c ≠ [] ∧ NonAdj c ∧ ∀ d ∈ c, d.1 < b)
    (ps : List (Pair (List SDigit))) (us : List (Block (List SDigit)))
    (hdist_tab : ∀ p ∈ ps, Ready a (1 + 2 ^ (b * p.dist)) 1 ∧ 0 < p.dist)
    (hp_in : ∀ p ∈ ps, p.color ∈ cs)
    (hu_in : ∀ u ∈ us, u.color ∈ cs)
    (hnd : ((pairsToBlocks ps ++ us).map Block.pos).Nodup)
    (hplen : ps.length ≤ N) (hulen : us.length ≤ N)
    (hlt_W : ∀ t ∈ (pairsToBlocks ps ++ us).map Block.pos, b * t < W) :
    ∃ (a' : Plan) (groups : List (List SDigit × List GroupWire)),
      Timed (2 ^ W - 1) a' ∧ a ⊆ a' ∧
      a'.length ≤ a.length + ps.length + us.length ∧
      groups.length = cs.length ∧
      (∀ g ∈ groups, g.1 ∈ cs ∧ g.2.length ≤ 2 * (N.log2 + 1) ∧
        g.2.flatMap GroupWire.ts ⊆ (pairsToBlocks ps ++ us).map Block.pos ∧
        ∀ o ∈ g.2, GroupValid b a' o ∧ o.ts.length = 2 ^ o.level) ∧
      (groups.flatMap (fun g => g.2.flatMap GroupWire.ts)).Nodup ∧
      (groups.flatMap (fun g => (g.2.flatMap GroupWire.ts).flatMap (fun t => shiftNAF (b * t) g.1))).Perm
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
    exact ⟨a, [], ok, fun _ h => h, by simp, rfl, by simp, by simp, by simp [sblocksToDigits]⟩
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
        exact perm_flatMap' Pair.toBlocks hp_perm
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
    have hp_len_split : p_c.length + p_r.length = ps.length := by
      have := hp_perm.length_eq; rwa [List.length_append] at this
    have hu_len_split : u_c.length + u_r.length = us.length := by
      have := hu_perm.length_eq; rwa [List.length_append] at this
    have hlt_c : ∀ t ∈ (pairsToBlocks p_c ++ u_c).map Block.pos, b * t < W := by
      intro t ht
      have ht' : t ∈ ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).map Block.pos := by
        rw [List.map_append]; exact List.mem_append_left _ ht
      exact hlt_W t ((hblk_perm.map Block.pos).mem_iff.mp ht')
    have hlt_r : ∀ t ∈ (pairsToBlocks p_r ++ u_r).map Block.pos, b * t < W := by
      intro t ht
      have ht' : t ∈ ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).map Block.pos := by
        rw [List.map_append]; exact List.mem_append_right _ ht
      exact hlt_W t ((hblk_perm.map Block.pos).mem_iff.mp ht')
    obtain ⟨a1, outs_c, ok1, sub1, cost1, olen_c, ov_c, operm_c⟩ :=
      build_scolor_groups (W := W) (N := N) hb c p_c u_c ok
        (fun p hp => hdist_tab p (List.mem_filter.mp hp).1)
        hnd_split.1 (by omega) (by omega) hlt_c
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
    obtain ⟨a2, grps_r, ok2, sub2, cost2, glen_r, gv_r, gnd_r, gsupp_r⟩ :=
      ih a1 ok1 hnd_c.2 (fun x hx => hcs_ok x (List.mem_cons_of_mem _ hx))
        p_r u_r
        (fun p hp => let h := hdist_tab p (List.mem_filter.mp hp).1; ⟨h.1.mono sub1, h.2⟩)
        hp_r_in hu_r_in hnd_split.2.1 (by omega) (by omega) hlt_r
    -- Match `sblocksToDigits` of color `c` blocks with `(pos_list).flatMap (shiftNAF (b * t) c)`
    have hblk_col_c : ∀ bl ∈ pairsToBlocks p_c ++ u_c, bl.color = c := by
      intro bl hbl
      rcases List.mem_append.mp hbl with h | h
      · obtain ⟨p, hp, hbp⟩ := List.mem_flatMap.mp h
        have hpc : p.color = c := of_decide_eq_true (List.mem_filter.mp hp).2
        unfold Pair.toBlocks at hbp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbp
        rcases hbp with rfl | rfl <;> exact hpc
      · exact of_decide_eq_true (List.mem_filter.mp h).2
    have hsupp_c : ((outs_c.flatMap GroupWire.ts).flatMap (fun t => shiftNAF (b * t) c)).Perm
        (sblocksToDigits b (pairsToBlocks p_c ++ u_c)) := by
      have hp1 := perm_flatMap' (fun t => shiftNAF (b * t) c) operm_c
      have heq2 : ((pairsToBlocks p_c ++ u_c).map Block.pos).flatMap (fun t => shiftNAF (b * t) c) =
          sblocksToDigits b (pairsToBlocks p_c ++ u_c) := by
        unfold sblocksToDigits
        have haux : ∀ bls : List (Block (List SDigit)), (∀ bl ∈ bls, bl.color = c) →
            (bls.map Block.pos).flatMap (fun t => shiftNAF (b * t) c) =
            bls.flatMap (fun bl => shiftNAF (b * bl.pos) bl.color) := by
          intro bls hcol
          induction bls with
          | nil => rfl
          | cons bl rr ihr =>
            simp only [List.map_cons, List.flatMap_cons, hcol bl (List.mem_cons_self ..),
              ihr (fun x hx => hcol x (List.mem_cons_of_mem _ hx))]
        exact haux _ hblk_col_c
      exact heq2 ▸ hp1
    have hr_sub_pos : ∀ t ∈ grps_r.flatMap (fun g => g.2.flatMap GroupWire.ts),
        t ∈ (pairsToBlocks p_r ++ u_r).map Block.pos := by
      intro t ht
      obtain ⟨g, hg, hgt⟩ := List.mem_flatMap.mp ht
      exact (gv_r g hg).2.2.1 hgt
    refine ⟨a2, (c, outs_c) :: grps_r, ok2, fun _ h => sub2 (sub1 h), by omega,
      by simp [glen_r], ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hm
      · refine ⟨List.mem_cons_self .., olen_c, ?_,
          fun o ho => ⟨(ov_c o ho).1.mono sub2, (ov_c o ho).2⟩⟩
        intro t ht
        have ht' : t ∈ ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).map Block.pos := by
          rw [List.map_append]; exact List.mem_append_left _ (operm_c.mem_iff.mp ht)
        exact (hblk_perm.map Block.pos).mem_iff.mp ht'
      · have h := gv_r g hm
        refine ⟨List.mem_cons_of_mem _ h.1, h.2.1, ?_, h.2.2.2⟩
        intro t ht
        have ht' : t ∈ ((pairsToBlocks p_c ++ u_c) ++ (pairsToBlocks p_r ++ u_r)).map Block.pos := by
          rw [List.map_append]; exact List.mem_append_right _ (h.2.2.1 ht)
        exact (hblk_perm.map Block.pos).mem_iff.mp ht'
    · simp only [List.flatMap_cons, List.nodup_append]
      exact ⟨operm_c.symm.nodup hnd_split.1, gnd_r,
        fun x hx y hy => hnd_split.2.2 x (operm_c.mem_iff.mp hx) y (hr_sub_pos y hy)⟩
    · simp only [List.flatMap_cons]
      have hperm_sd : (sblocksToDigits b (pairsToBlocks p_c ++ u_c) ++
          sblocksToDigits b (pairsToBlocks p_r ++ u_r)).Perm
          (sblocksToDigits b (pairsToBlocks ps ++ us)) := by
        unfold sblocksToDigits
        rw [← List.flatMap_append]
        exact perm_flatMap' _ hblk_perm
      exact (hsupp_c.append gsupp_r).trans hperm_sd

/-- Main A01 signed NAF theorem (arbitrary `b > 0`, window length `D > 0`):
for every odd `0 < x < 2^w`, with `W = w + 1` and `N = ceilQuot W b`,
there exists an edge-signed odd-magnitude physical circuit attaining the
**exact** minimum depth `rank (nafWt x)` (no `+1` slack!). -/
theorem exact_signed_odd {x w b D : Nat} (odd : x % 2 = 1) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let W := w + 1
    let N := ceilQuot W b
    ∃ (a : SignedPlan) (p u : Nat),
      SignedAtMost (2 ^ W) (rank (nafWt x)) x a ∧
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
    have h2 : W ≤ b * N := by
      rw [Nat.mul_comm]
      exact cover_ceil hb W
    omega
  have hnaf_W : ∀ t ∈ toNAF x, t.1 < W := by
    intro t ht
    have h1 := toNAF_pos_bound (Nat.le_of_lt hw) t ht
    omega
  have hbs_spec := extractSBlocks_spec (b := b) (N := N) hb hnaf_na hnaf_pos
  let blocks := extractSBlocks b N (toNAF x)
  obtain ⟨hbrng, hbnd, hblen, hbsd_perm⟩ := hbs_spec
  have hblock_pos_W : ∀ bl ∈ blocks, b * bl.pos < W := by
    intro bl hbl
    have hne := (hbrng bl hbl).2.1
    cases hc : bl.color with
    | nil => contradiction
    | cons d _ =>
      have hmem : (d.1 + b * bl.pos, d.2) ∈ sblocksToDigits b blocks := by
        unfold sblocksToDigits
        exact List.mem_flatMap.mpr ⟨bl, hbl, by rw [hc]; simp [shiftNAF]⟩
      have hlt := hnaf_W _ (hbsd_perm.mem_iff.mp hmem)
      omega
  have hcolors_bound : ∀ (l : List (Block (List SDigit))),
      (l.map Block.color).Nodup → l ⊆ blocks → l.length ≤ 2 ^ (b + 1) - 1 := by
    intro l hlnd hlsub
    have hlen := naf_colors_le (b := b) (l.map Block.color) hlnd
      (fun p hp => by obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp hp; exact (hbrng bl (hlsub hbl)).2.1)
      (fun p hp => by obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp hp; exact (hbrng bl (hlsub hbl)).2.2.1)
      (fun p hp => by obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp hp; exact (hbrng bl (hlsub hbl)).2.2.2)
    simpa using hlen
  let res := pairAll D (ceilQuot N D) blocks
  let ps := res.1
  let us := res.2
  have hpair : GlobalPairing D (2 ^ (b + 1) - 1) blocks ps us (ceilQuot N D) :=
    pairAll_ceil blocks hD (fun bl hbl => (hbrng bl hbl).1) hbnd hcolors_bound
  let cs := sdedup (blocks.map Block.color)
  have hcs_spec := sdedup_spec (blocks.map Block.color)
  have hcs_ok : ∀ c ∈ cs, c ≠ [] ∧ NonAdj c ∧ ∀ d ∈ c, d.1 < b := by
    intro c hc
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp ((hcs_spec.2 c).mp hc)
    exact (hbrng bl hbl).2
  have hcs_len : cs.length ≤ 2 ^ (b + 1) - 1 :=
    naf_colors_le cs hcs_spec.1 (fun c hc => (hcs_ok c hc).1)
      (fun c hc => (hcs_ok c hc).2.1) (fun c hc => (hcs_ok c hc).2.2)
  -- Distance table at depth 1 (every distance satisfies `b * d < W` and `W ≥ 2`)
  let ds := sdedup (ps.map Pair.dist)
  have hds_spec := sdedup_spec (ps.map Pair.dist)
  have hds_rng : ∀ d ∈ ds, 0 < d ∧ d < D := by
    intro d hd
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ((hds_spec.2 d).mp hd)
    exact hpair.distBound pr hpr
  have hds_len : ds.length ≤ D - 1 := sdist_list_le hds_spec.1 hds_rng
  have hW_ge_2 : 2 ≤ W := by
    have : 1 ≤ w := by
      cases w with
      | zero => rw [Nat.pow_zero] at hw; omega
      | succ _ => omega
    omega
  have hds_lim : ∀ d ∈ ds, 1 + 2 ^ (b * d) ≤ 2 ^ W - 1 := by
    intro d hd
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ((hds_spec.2 d).mp hd)
    have hhi_mem : (⟨pr.lo + pr.dist, pr.color⟩ : Block (List SDigit)) ∈ blocks :=
      hpair.perm.mem_iff.mp (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
    have hlt_W : b * (pr.lo + pr.dist) < W := hblock_pos_W _ hhi_mem
    have hbd_lt : b * pr.dist < W := by
      have : b * pr.dist ≤ b * (pr.lo + pr.dist) := Nat.mul_le_mul_left b (Nat.le_add_left _ _)
      omega
    have hpow_le : 2 ^ (b * pr.dist) ≤ 2 ^ (W - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_W : 2 ^ W = 2 * 2 ^ (W - 1) := by
      calc 2 ^ W = 2 ^ ((W - 1) + 1) := by congr 1
        _ = 2 * 2 ^ (W - 1) := by rw [Nat.pow_succ]; omega
    have hpos_W1 : 2 ≤ 2 ^ (W - 1) := by
      have : 1 ≤ W - 1 := by omega
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by decide) this
    omega
  obtain ⟨a0, ok0, len0, tab0⟩ := build_sdist_table ds
    (fun d hd => (hds_rng d hd).1) hds_lim hb
  have hdist_tab : ∀ pr ∈ ps, Ready a0 (1 + 2 ^ (b * pr.dist)) 1 ∧ 0 < pr.dist := by
    intro pr hpr
    have hm : pr.dist ∈ ds := (hds_spec.2 pr.dist).mpr (List.mem_map_of_mem hpr)
    exact ⟨tab0 pr.dist hm, (hds_rng pr.dist hm).1⟩
  have hp_in : ∀ pr ∈ ps, pr.color ∈ cs := by
    intro pr hpr
    have hmem : (⟨pr.lo, pr.color⟩ : Block (List SDigit)) ∈ blocks :=
      hpair.perm.mem_iff.mp (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_self ..⟩))
    exact (hcs_spec.2 pr.color).mpr (List.mem_map_of_mem hmem)
  have hu_in : ∀ bl ∈ us, bl.color ∈ cs := by
    intro bl hbl
    have hmem : bl ∈ blocks := hpair.perm.mem_iff.mp (List.mem_append_right _ hbl)
    exact (hcs_spec.2 bl.color).mpr (List.mem_map_of_mem hmem)
  have hlt_W_all : ∀ t ∈ (pairsToBlocks ps ++ us).map Block.pos, b * t < W := by
    intro t ht
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp ht
    exact hblock_pos_W bl (hpair.perm.mem_iff.mp hbl)
  have hcnt : 2 * ps.length + us.length ≤ N := by
    rw [hpair.countEq]; exact hblen
  obtain ⟨a1, groups, ok1, _, cost1, glen, gvalid, gnd, gsupp⟩ :=
    compile_all_scolors (W := W) (N := N) hb a0 ok0 cs hcs_spec.1 hcs_ok ps us
      hdist_tab hp_in hu_in hpair.posNodup (by omega) (by omega) hlt_W_all
  -- Embed the positive odd Plan into SignedTimed (2^W) with zero new gates!
  let sa1 : SignedPlan := a1.map (fun r => (⟨r.1.low, r.1.high, r.1.shift, false⟩, r.2))
  have hcap_lt : 2 ^ W - 1 < 2 ^ W := by
    have : 0 < 2 ^ W := Nat.pow_pos (by decide)
    omega
  have hsok1 : SignedTimed (2 ^ W) sa1 := embed_timed ok1 hcap_lt
  have hsalen1 : sa1.length = a1.length := by simp [sa1]
  -- Transpose every color group into SBitPackets
  have htrans_all : ∀ (gs : List (List SDigit × List GroupWire)),
      (∀ g ∈ gs, g.1 ∈ cs ∧ g.2.length ≤ 2 * (N.log2 + 1) ∧
        g.2.flatMap GroupWire.ts ⊆ (pairsToBlocks ps ++ us).map Block.pos ∧
        ∀ o ∈ g.2, GroupValid b a1 o ∧ o.ts.length = 2 ^ o.level) →
      (gs.flatMap (fun g => g.2.flatMap GroupWire.ts)).Nodup →
      ∃ pkts : List SBitPacket,
        SBitBin W sa1 pkts ∧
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
      exact ⟨[], by simp [SBitBin], by simp, by simp, by simp, .refl _, by simp⟩
    | cons g rest ihg =>
      intro hgv hgd
      simp only [List.flatMap_cons, List.nodup_append] at hgd
      have hg := hgv g (List.mem_cons_self ..)
      have hc_ok := hcs_ok g.1 hg.1
      have hvalid_o : ∀ o ∈ g.2, o.minPos ∈ o.ts ∧ o.ts.Nodup ∧
          groupSum b o.ts = 2 ^ (b * o.minPos) * o.val ∧
          o.ts.length = 2 ^ o.level ∧ SignedReady sa1 o.val o.level ∧ o.val < 2 ^ W := by
        intro o ho
        obtain ⟨hv, hlen_o⟩ := hg.2.2.2 o ho
        have hsr := embed_ready hv.2.2.1
        have hsum_lt : o.val < 2 ^ W := by
          -- Every `t ∈ o.ts` appears in `g.2.flatMap GroupWire.ts` → `b * t < W`
          -- For any `o`, `o.val ≤ groupSum b o.ts < 2^W`
          have hgs_eq : groupSum b o.ts = 2 ^ (b * o.minPos) * o.val := hv.2.2.2
          have hle_gs : o.val ≤ groupSum b o.ts := by
            rw [hgs_eq]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
          -- Wait: `o.val` came from a `Timed (2^W - 1)` gate!
          have hv_bd : o.val ≤ 2 ^ W - 1 := by
            rcases hv.2.2.1 with ⟨_, eq1 | ⟨row, hmem, hev, _⟩⟩
            · rw [eq1]
              have h4 : 4 ≤ 2 ^ W := by
                calc 4 = 2 ^ 2 := by decide
                  _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW_ge_2
              omega
            · have := ok1.legal.gates row.1 (List.mem_map_of_mem hmem)
              rw [← hev]; exact this.2.2.1
          omega
        exact ⟨hv.1, hv.2.1, hv.2.2.2, hlen_o, hsr, hsum_lt⟩
      obtain ⟨pkts_g, pbin_g, plen_g, pnd_g, pbit_g, psupp_g, proom_g⟩ :=
        transpose_signed_groups hb sa1 g.1 g.2 hc_ok.2.1 hc_ok.2.2 hvalid_o hgd.1
      obtain ⟨pkts_r, pbin_r, plen_r, pnd_r, pbit_r, psupp_r, proom_r⟩ :=
        ihg (fun x hx => hgv x (List.mem_cons_of_mem _ hx)) hgd.2.1
      have hdis_gr : ∀ e1 ∈ pkts_g.map SBitPacket.bit, ∀ e2 ∈ pkts_r.map SBitPacket.bit, e1 ≠ e2 := by
        intro e1 h1 e2 h2 heq
        obtain ⟨t1, ht1, r1, hr1, rfl⟩ := pbit_g e1 h1
        obtain ⟨t2, ht2, r2, hr2, rfl⟩ := pbit_r e2 h2
        have hteq : t1 = t2 := by
          have hd1 := mul_add_div_eq' hb hr1 (x := t1)
          have hd2 := mul_add_div_eq' hb hr2 (x := t2)
          rw [← hd1, ← hd2, heq]
        exact hgd.2.2 t1 ht1 t2 ht2 hteq
      have hclen_le_b : g.1.length ≤ b := by
        have hmono : ∀ {u : SDigit} {ls' : List SDigit}, NonAdj (u :: ls') →
            ∀ v ∈ ls', u.1 < v.1 := by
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
        have haux_len : ∀ (m : Nat) (ls : List SDigit), NonAdj ls → (∀ d ∈ ls, d.1 < m) → ls.length ≤ m := by
          intro m ls hna hlt
          have hnd_pos : (ls.map Prod.fst).Nodup := by
            induction hna with
            | nil => simp
            | single _ => simp
            | @cons x y rr gap tl iht =>
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, iht (fun d hd => hlt d (List.mem_cons_of_mem _ hd))⟩
              intro hm
              obtain ⟨z, hz, heq⟩ := List.mem_map.mp hm
              have := hmono (.cons gap tl) z hz; omega
          have hsub : ls.map Prod.fst ⊆ List.range m := by
            intro p hp
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
            exact List.mem_range.mpr (hlt d hd)
          simpa using hnd_pos.length_le_of_subset hsub
        exact haux_len b g.1 hc_ok.2.1 hc_ok.2.2
      have hplen_g' : pkts_g.length ≤ 2 * (N.log2 + 1) * b := by
        rw [plen_g]
        exact Nat.mul_le_mul hg.2.1 hclen_le_b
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
          rw [List.map_append, List.mem_append] at he
          rw [List.flatMap_cons]
          rcases he with h | h
          · obtain ⟨t, ht, r, hr, rfl⟩ := pbit_g e h
            exact ⟨t, List.mem_append_left _ ht, r, hr, rfl⟩
          · obtain ⟨t, ht, r, hr, rfl⟩ := pbit_r e h
            exact ⟨t, List.mem_append_right _ ht, r, hr, rfl⟩,
        by rw [List.flatMap_append, List.flatMap_cons]; exact psupp_g.append psupp_r,
        by rw [sbitCash_append, proom_g, proom_r, List.flatMap_cons, List.length_append,
            Nat.mul_comm g.1.length _, hsupp_len_g]⟩
  obtain ⟨pkts, pbin, plen, pnd, _, psupp, proom⟩ := htrans_all groups gvalid gnd
  have hsd_perm : (sblocksToDigits b (pairsToBlocks ps ++ us)).Perm (sblocksToDigits b blocks) :=
    perm_flatMap' _ hpair.perm
  have hfull_perm : (pkts.flatMap SBitPacket.supp).Perm (toNAF x) :=
    psupp.trans (gsupp.trans (hsd_perm.trans hbsd_perm))
  have hsub_naf : SubNAF W (pkts.flatMap SBitPacket.supp) := by
    have hnaf_sub : SubNAF W (toNAF x) := by
      have hna_pos : ∀ ls : List SDigit, NonAdj ls →
          (∀ t ∈ ls, t.1 < W) → SubNAF W ls := by
        have hmono : ∀ {u : SDigit} {ls' : List SDigit}, NonAdj (u :: ls') →
            ∀ v ∈ ls', u.1 < v.1 := by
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
        intro ls hna hlt
        refine ⟨hlt, ?_, ?_⟩
        · induction hna with
          | nil => simp
          | single _ => simp
          | @cons a c rr gap tl iht =>
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, iht (fun d hd => hlt d (List.mem_cons_of_mem _ hd))⟩
            intro hm
            obtain ⟨z, hz, heq⟩ := List.mem_map.mp hm
            have := hmono (.cons gap tl) z hz; omega
        · intro a ha c hc hne
          have hpair_gap : ∀ ls : List SDigit, NonAdj ls →
              ∀ u ∈ ls, ∀ v ∈ ls, u ≠ v → u.1 + 2 ≤ v.1 ∨ v.1 + 2 ≤ u.1 := by
            intro ls hna'
            induction hna' with
            | nil => simp
            | single _ => intro u hu v hv h; simp at hu hv; exact absurd (hu.trans hv.symm) h
            | @cons p q rr gap tl iht =>
              have hrest_ge : ∀ z ∈ q :: rr, p.1 + 2 ≤ z.1 := by
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact gap
                · have := hmono tl z hz'; omega
              intro u hu v hv hne'
              rcases List.mem_cons.mp hu with rfl | hu' <;>
                rcases List.mem_cons.mp hv with rfl | hv'
              · exact absurd rfl hne'
              · exact Or.inl (hrest_ge v hv')
              · exact Or.inr (hrest_ge u hu')
              · exact iht u hu' v hv' hne'
          exact hpair_gap ls hna a ha c hc hne
      exact hna_pos (toNAF x) hnaf_na hnaf_W
    exact hnaf_sub.perm hfull_perm.symm
  have hsum_eq : sbitSum pkts = (x : Int) := by
    have haux_sum : ∀ ps' : List SBitPacket, (∀ p ∈ ps', evalNAF p.supp = p.raw) →
        sbitSum ps' = evalNAF (ps'.flatMap SBitPacket.supp) := by
      intro ps' hps'
      induction ps' with
      | nil => simp [sbitSum, evalNAF]
      | cons p rr ihr =>
        rw [sbitSum_cons, List.flatMap_cons, evalNAF_append,
          hps' p (List.mem_cons_self ..),
          ihr (fun q hq => hps' q (List.mem_cons_of_mem _ hq))]
    have h1 := haux_sum pkts (fun p hp => (pbin p hp).2.1)
    rw [h1, show evalNAF (pkts.flatMap SBitPacket.supp) = evalNAF (toNAF x) from
      perm_sum_int (hfull_perm.map sdigitVal), hnaf_ev]
  have hroom_eq : sbitCash SBitPacket.room pkts = nafWt x := by
    rw [proom]
    exact (psupp.symm.trans hfull_perm).length_eq
  obtain ⟨sa2, hsok2, hready2, hcost2⟩ :=
    finish_sbits hsok1 pbin pnd hsub_naf
      (by rw [hsum_eq]; omega)
      (by rw [hsum_eq]; simpa using odd)
      (by rw [hroom_eq]; exact rank_spec (nafWt x))
  rw [hsum_eq] at hready2
  simp only [Int.natAbs_natCast] at hready2
  obtain ⟨phys, htrim_le⟩ := signed_trim hsok2 hready2
  have hcs_2b : cs.length ≤ 2 * 2 ^ b := by
    have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
    omega
  have hpkts_bd : pkts.length ≤ 4 * 2 ^ b * b * (N.log2 + 1) := by
    rw [glen] at plen
    have h1 : cs.length * (2 * (N.log2 + 1) * b) ≤ (2 * 2 ^ b) * (2 * (N.log2 + 1) * b) :=
      Nat.mul_le_mul_right _ hcs_2b
    have h2 : (2 * 2 ^ b) * (2 * (N.log2 + 1) * b) = 4 * 2 ^ b * b * (N.log2 + 1) := by
      have h4 : 2 * 2 = 4 := rfl
      calc (2 * 2 ^ b) * (2 * (N.log2 + 1) * b)
          = (2 * 2) * 2 ^ b * b * (N.log2 + 1) := by ac_rfl
        _ = 4 * 2 ^ b * b * (N.log2 + 1) := by rw [h4]
    omega
  refine ⟨signedClip (rank (nafWt x)) sa2, ps.length, us.length, phys, hcnt, ?_, ?_⟩
  · have : 2 ^ (b + 1) - 1 ≤ 2 * 2 ^ b := by
      have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
      omega
    exact Nat.le_trans hpair.singletonsBound (Nat.mul_le_mul_right _ this)
  · change (signedClip (rank (nafWt x)) sa2).length ≤
      D + ps.length + us.length + 4 * 2 ^ b * b * (N.log2 + 1)
    omega

/-- Combined signed NAF exact minimum depth statement (upper bound + general
rational-shift lower bound): for every odd `0 < x < 2^w`, minimum depth is
**exactly** `rank (nafWt x)` with NO `+1` slack. -/
theorem exact_signed_tight {x w b D : Nat} (odd : x % 2 = 1) (hw : x < 2 ^ w)
    (hb : 0 < b) (hD : 0 < D) :
    let W := w + 1
    let N := ceilQuot W b
    (∃ (a : SignedPlan) (p u : Nat),
      SignedAtMost (2 ^ W) (rank (nafWt x)) x a ∧
      2 * p + u ≤ N ∧
      u ≤ 2 * 2 ^ b * ceilQuot N D ∧
      a.length ≤ D + p + u + 4 * 2 ^ b * b * (N.log2 + 1)) ∧
    (∀ S d, Shift.Depth.Circuit S d (x : Int) → rank (nafWt x) ≤ d) :=
  ⟨exact_signed_odd odd hw hb hD, fun _ _ c => by simpa using signed_circuit_depth_lower c⟩

/-- Signed A01 exact-depth asymptotic law (cleared denominators, zero slack):
for every odd `x < 2^w` with `W = w + 1` and `256 ≤ W.log2`, there exists an
edge-signed odd-magnitude physical circuit (magnitudes `< 2^W`, strictly
positive left shifts) of **exact** minimum depth `rank (nafWt x)` and size
`2 * L^2 * a.length ≤ L * W + 34 * W * rank L`. -/
theorem exact_signed_asymp {x w : Nat} (odd : x % 2 = 1) (hw : x < 2 ^ w)
    (hL_big : 256 ≤ (w + 1).log2) :
    let W := w + 1
    let L := W.log2
    let h := rank L
    ∃ a : SignedPlan, SignedAtMost (2 ^ W) (rank (nafWt x)) x a ∧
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
  obtain ⟨a, p, u, phys, hpu, hu, hlen⟩ := exact_signed_odd odd hw hb_pos hD_pos
  have hu' : u ≤ 4 * 2 ^ b * ceilQuot (ceilQuot W b) D := by
    have : 2 * 2 ^ b ≤ 4 * 2 ^ b := Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_trans hu (Nat.mul_le_mul_right _ this)
  have hbound := exact_transpose_cost_bound (W := W) (K := 4) (p := p) (u := u)
    hL_big (by decide) hpu hu'
  have hmul_len : 2 * (L * L) * a.length ≤
      2 * (L * L) * (D + p + u + 4 * 2 ^ b * b * ((ceilQuot W b).log2 + 1)) :=
    Nat.mul_le_mul_left _ hlen
  exact ⟨a, phys, Nat.le_trans hmul_len hbound⟩

#print axioms exact_signed_odd
#print axioms exact_signed_tight
#print axioms exact_signed_asymp

end Shift.Exact
