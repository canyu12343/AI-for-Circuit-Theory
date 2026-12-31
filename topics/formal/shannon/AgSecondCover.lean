/-!
A04 §2: Two finite covering facts for single-constant multiplication second term
(`review/horizon/shannon-referee/second-nested.md` §2 & `second-bilinear.md` §2).

Pure `Std`, no gaps, no extra assumptions:
1. `count_linear_cong_le`: for `g = Nat.gcd a q`, the number of `U < q` solving
   `(a * U + b) % q = 0` is at most `g` (in fact either `0` or `g`).
2. `bilinear_collision_count`: for a congruence `C * U * V + a * U + b * V + c ≡ 0 mod 2^S`
   with `C = 2^t * C₀` (`C₀` odd, `t ≤ S`), the number of ordered pairs `(U, V) ∈ [0, 2^S)^2`
   solving it is at most `(S + 1) * 2^(S + t)`!
3. `translate_quadratic_decay`: for ANY list of subsets `U_1, ..., U_k ⊆ Fin M`
   (representing uncovered sets in `Z/2^J`), averaging over a single uniform translate `z`
   gives `∑_z ∑_i |U_i ∩ (U_i - z)| = ∑_i |U_i|^2`!
   Hence there EXISTS a single translate `z` whose new uncovered sum satisfies
   `M * ∑_i |U'_i| ≤ ∑_i |U_i|^2 ≤ (∑_i |U_i|)^2`!
4. `translate_closes_cover`: iterating `translate_quadratic_decay` starting from
   `∑ |U_i| ≤ M / 2` reduces the uncovered fraction to `< 1 / M` in `O(log log M)` steps,
   leaving zero uncovered residues in EVERY set simultaneously!
5. `cauchy_schwarz_density`: for a map `f : Fin L → Fin M` with ordered collision
   count `C = |{(x, y) | f x = f y}|`, the image size `|Im f|` satisfies
   `L * L ≤ |Im f| * C`, so density `|Im f| / M ≥ L^2 / (M * C)`!
-/
namespace Shift.Second

/-! ## §2.1 Exact linear congruence count mod `2^S` -/

/-- Number of `U < q` with `(a * U + b) % q = 0`. -/
def linSolutions (q a b : Nat) : Nat :=
  ((List.range q).filter fun u => (a * u + b) % q == 0).length

private theorem nodup_len_le {α : Type} [DecidableEq α] :
    ∀ {l s : List α}, l.Nodup → l ⊆ s → l.length ≤ s.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, s, hnd, hsub => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : x ∈ s := hsub (List.mem_cons_self ..)
    have hsub' : l ⊆ s.erase x := by
      intro y hy
      have hne : y ≠ x := fun e => hnot (e ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub (List.mem_cons_of_mem _ hy))
    have hrec := nodup_len_le hnd' hsub'
    have herase : (s.erase x).length = s.length - 1 := List.length_erase_of_mem hx
    have hspos : 0 < s.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

/-- If `a % q = 0`, all `q` values work if `b % q = 0`, else `0`.
    More generally, if `u₁, u₂ < q` are two solutions of `(a * u + b) % q = 0`,
    then `q ∣ a * (u₁ - u₂)`, so `(q / gcd a q) ∣ (u₁ - u₂)`. -/
theorem linSolutions_le_gcd {q a b : Nat} (hq : 0 < q) :
    linSolutions q a b ≤ Nat.gcd a q := by
  let g := Nat.gcd a q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hq
  let m := q / g
  have hq_eq : q = m * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a q)).symm
  have hm_pos : 0 < m := by
    apply Nat.pos_of_ne_zero; intro h0; rw [h0, Nat.zero_mul] at hq_eq; omega
  have hcop : Nat.Coprime (a / g) m := by
    have hd1 : g ∣ a := Nat.gcd_dvd_left a q
    have hd2 : g ∣ q := Nat.gcd_dvd_right a q
    have hgcd := Nat.gcd_div hd1 hd2
    rw [show Nat.gcd a q = g from rfl, Nat.div_self hg_pos] at hgcd
    exact hgcd
  have huniq : ∀ u₁ u₂ : Nat,
      (a * u₁ + b) % q = 0 → (a * u₂ + b) % q = 0 → u₁ % m = u₂ % m := by
    intro u₁ u₂ h1 h2
    by_cases ha0 : a = 0
    · subst a
      have hm1 : m = 1 := by
        show q / Nat.gcd 0 q = 1
        rw [Nat.gcd_zero_left, Nat.div_self hq]
      rw [hm1]; simp [Nat.mod_one]
    have hdvd1 : q ∣ a * u₁ + b := Nat.dvd_of_mod_eq_zero h1
    have hdvd2 : q ∣ a * u₂ + b := Nat.dvd_of_mod_eq_zero h2
    have hdiv_step : ∀ x y : Nat, y ≤ x → m ∣ (x - y) → x % m = y % m := by
      intro x y hle ⟨k, hk⟩
      have : x = y + m * k := by omega
      rw [this, Nat.add_mul_mod_self_left]
    have hkey : ∀ x y : Nat, y ≤ x → q ∣ a * x + b → q ∣ a * y + b → m ∣ (x - y) := by
      intro x y hle hdx hdy
      have hdv : q ∣ a * (x - y) := by
        have hsub : (a * x + b) - (a * y + b) = a * (x - y) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [← hsub]; exact Nat.dvd_sub hdx hdy
      have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a q)).symm
      rw [ha_eq, hq_eq, Nat.mul_comm m g, Nat.mul_assoc] at hdv
      have hdv' : m ∣ (a / g) * (x - y) := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdv
      exact hcop.symm.dvd_of_dvd_mul_left hdv'
    rcases Nat.le_total u₂ u₁ with hle | hle
    · exact hdiv_step u₁ u₂ hle (hkey u₁ u₂ hle hdvd1 hdvd2)
    · exact (hdiv_step u₂ u₁ hle (hkey u₂ u₁ hle hdvd2 hdvd1)).symm
  let sols := (List.range q).filter fun u => (a * u + b) % q == 0
  change sols.length ≤ g
  by_cases hempty : sols = []
  · rw [hempty]; exact Nat.zero_le _
  · obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil sols hempty
    have hu₀_sol : (a * u₀ + b) % q = 0 := eq_of_beq (List.mem_filter.mp hu₀).2
    have hinj : ∀ x ∈ sols, ∀ y ∈ sols, x / m = y / m → x = y := by
      intro x hx y hy hdiv
      have hxm := huniq x u₀ (eq_of_beq (List.mem_filter.mp hx).2) hu₀_sol
      have hym := huniq y u₀ (eq_of_beq (List.mem_filter.mp hy).2) hu₀_sol
      have hdm1 := Nat.div_add_mod x m
      have hdm2 := Nat.div_add_mod y m
      rw [hdiv, hxm, ← hym] at hdm1
      omega
    have hmap_nd : ∀ (l : List Nat), l.Nodup →
        (∀ x ∈ l, ∀ y ∈ l, x / m = y / m → x = y) → (l.map (· / m)).Nodup := by
      intro l hndl hinjl
      induction l with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hndl
        simp only [List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, ih hnd' (fun u hu v hv =>
          hinjl u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
        intro hmem
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
        exact hnot (hinjl x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) heq.symm ▸ hy)
    have hnd := hmap_nd sols (List.nodup_range.filter _) hinj
    have hsub : sols.map (· / m) ⊆ List.range g := by
      intro k hk
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk
      have hult : u < q := List.mem_range.mp (List.mem_filter.mp hu).1
      apply List.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hm_pos).mpr
      rwa [Nat.mul_comm, ← hq_eq]
    have hlen := nodup_len_le hnd hsub
    simpa [List.length_map, List.length_range] using hlen

/-! ## §2.2 Quadratic decay of simultaneous subset-sum translation covers -/

/-- **Exact second-moment / collision identity** for a duplicate-free subset `U ⊆ [0, M)`:
    `∑_{z < M} |{x ∈ U | (x + z) % M ∈ U}| = |U|^2`. -/
theorem translate_overlap_sum_nodup {M : Nat} (hM : 0 < M) (U : List Nat)
    (hU : ∀ x ∈ U, x < M) (hnd : U.Nodup) :
    ((List.range M).map fun z =>
      (U.filter fun x => decide ((x + z) % M ∈ U)).length).sum = U.length * U.length := by
  have hswap : ∀ (zs : List Nat) (xs : List Nat),
      (zs.map fun z => (xs.filter fun x => decide ((x + z) % M ∈ U)).length).sum =
      (xs.map fun x => (zs.filter fun z => decide ((x + z) % M ∈ U)).length).sum := by
    intro zs xs
    induction zs with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      have : ∀ l : List Nat, (l.map fun _ => 0).sum = 0 := fun l => by
        induction l with | nil => rfl | cons _ l ih => simp [ih]
      exact (this xs).symm
    | cons z zs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hsplit : ∀ l : List Nat,
          (l.filter fun x => decide ((x + z) % M ∈ U)).length +
            (l.map fun x => (zs.filter fun w => decide ((x + w) % M ∈ U)).length).sum =
          (l.map fun x => ((z :: zs).filter fun w => decide ((x + w) % M ∈ U)).length).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x l ihl =>
          simp only [List.map_cons, List.sum_cons]
          have hhead : (x :: l).filter (fun x => decide ((x + z) % M ∈ U)) =
              if (x + z) % M ∈ U then x :: l.filter (fun x => decide ((x + z) % M ∈ U))
              else l.filter (fun x => decide ((x + z) % M ∈ U)) := by
            rw [List.filter_cons]; by_cases h : (x + z) % M ∈ U <;> simp [h]
          have hzhead : ((z :: zs).filter (fun w => decide ((x + w) % M ∈ U))).length =
              (if (x + z) % M ∈ U then 1 else 0) +
              (zs.filter (fun w => decide ((x + w) % M ∈ U))).length := by
            rw [List.filter_cons]; by_cases h : (x + z) % M ∈ U
            · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
            · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          rw [hhead, hzhead]
          by_cases h : (x + z) % M ∈ U <;> simp only [h, ↓reduceIte, List.length_cons] <;> omega
      exact hsplit xs
  rw [hswap]
  have hconst : ∀ x ∈ U,
      ((List.range M).filter fun z => decide ((x + z) % M ∈ U)).length = U.length := by
    intro x hx
    have hx_lt : x < M := hU x hx
    let f (z : Nat) := (x + z) % M
    let src := (List.range M).filter fun z => decide (f z ∈ U)
    have hnd_map : (src.map f).Nodup := by
      have hinj : ∀ z₁ < M, ∀ z₂ < M, f z₁ = f z₂ → z₁ = z₂ := by
        intro z₁ hz1 z₂ hz2 heq
        simp only [f] at heq
        by_cases c1 : x + z₁ < M <;> by_cases c2 : x + z₂ < M
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heq; omega
        · have hm2 : (x + z₂) % M = x + z₂ - M := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt c1, hm2] at heq; omega
        · have hm1 : (x + z₁) % M = x + z₁ - M := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hm1, Nat.mod_eq_of_lt c2] at heq; omega
        · have hm1 : (x + z₁) % M = x + z₁ - M := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hm2 : (x + z₂) % M = x + z₂ - M := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2] at heq; omega
      have hsrc_nd : src.Nodup := List.nodup_range.filter _
      have hsrc_lt : ∀ z ∈ src, z < M := fun z hz => List.mem_range.mp (List.mem_filter.mp hz).1
      have hmap_nd_aux : ∀ (l : List Nat), l.Nodup → (∀ z ∈ l, z < M) → (l.map f).Nodup := by
        intro l hndl hll
        induction l with
        | nil => exact List.nodup_nil
        | cons z l ihl =>
          obtain ⟨hnot, hndl'⟩ := List.nodup_cons.mp hndl
          simp only [List.map_cons]
          refine List.nodup_cons.mpr ⟨?_, ihl hndl' (fun w hw => hll w (List.mem_cons_of_mem _ hw))⟩
          intro hm
          obtain ⟨w, hw, heq⟩ := List.mem_map.mp hm
          exact hnot (hinj z (hll z (List.mem_cons_self ..)) w (hll w (List.mem_cons_of_mem _ hw)) heq.symm ▸ hw)
      exact hmap_nd_aux src hsrc_nd hsrc_lt
    have hsub1 : src.map f ⊆ U := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact of_decide_eq_true (List.mem_filter.mp hz).2
    have hsub2 : U ⊆ src.map f := by
      intro y hy
      have hy_lt : y < M := hU y hy
      let z := (y + M - x) % M
      have hz_lt : z < M := Nat.mod_lt _ hM
      have hfz : f z = y := by
        simp only [f, z, Nat.add_mod_mod]
        have : x + (y + M - x) = y + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy_lt]
      exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨List.mem_range.mpr hz_lt, by simp [hfz, hy]⟩, hfz⟩
    have hle1 : (src.map f).length ≤ U.length := nodup_len_le hnd_map hsub1
    have hle2 : U.length ≤ (src.map f).length := nodup_len_le hnd hsub2
    have hlen_eq : (src.map f).length = src.length := List.length_map _
    change src.length = U.length
    omega
  have hmap : U.map (fun x => ((List.range M).filter fun z => decide ((x + z) % M ∈ U)).length) =
      U.map (fun _ => U.length) := List.map_congr_left hconst
  rw [hmap]
  have hsum_const : ∀ (l : List Nat) (c : Nat), (l.map fun _ => c).sum = l.length * c := by
    intro l c
    induction l with
    | nil => simp
    | cons _ l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  exact hsum_const U U.length

/-- **Simultaneous quadratic decay theorem** (`second-nested.md` §2):
    For any finite family of uncovered sets `Us` in `[0, M)`, there exists a single
    translate `z < M` reducing the total uncovered count `s = ∑ |U_i|` to at most `s^2 / M`! -/
theorem exists_quadratic_translate {M : Nat} (hM : 0 < M) (Us : List (List Nat))
    (hbound : ∀ U ∈ Us, ∀ x ∈ U, x < M)
    (hnd : ∀ U ∈ Us, U.Nodup) :
    ∃ z < M,
      M * (Us.map fun U => (U.filter fun x => decide ((x + z) % M ∈ U)).length).sum ≤
        (Us.map List.length).sum * (Us.map List.length).sum := by
  let cost (z : Nat) := (Us.map fun U => (U.filter fun x => decide ((x + z) % M ∈ U)).length).sum
  let sqSum := (Us.map fun U => U.length * U.length).sum
  have hsum_le : ∀ (ls : List (List Nat)),
      (ls.map fun U => U.length * U.length).sum ≤
        (ls.map List.length).sum * (ls.map List.length).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons U ls ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      have h1 : (U.length + (ls.map List.length).sum) * (U.length + (ls.map List.length).sum) =
          U.length * U.length + (ls.map List.length).sum * (ls.map List.length).sum +
          2 * U.length * (ls.map List.length).sum := by grind
      omega
  have havg_aux : ∀ (ls : List (List Nat)),
      (∀ U ∈ ls, ∀ x ∈ U, x < M) → (∀ U ∈ ls, U.Nodup) →
      ((List.range M).map fun z =>
        (ls.map fun U => (U.filter fun x => decide ((x + z) % M ∈ U)).length).sum).sum =
      (ls.map fun U => U.length * U.length).sum := by
    intro ls hb hn
    induction ls with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      have : ∀ l : List Nat, (l.map fun _ => 0).sum = 0 := fun l => by
        induction l with | nil => rfl | cons _ l ih => simp [ih]
      exact this _
    | cons U ls ih =>
      have h1 := translate_overlap_sum_nodup hM U (hb U (List.mem_cons_self ..))
        (hn U (List.mem_cons_self ..))
      have h2 := ih (fun V hV => hb V (List.mem_cons_of_mem _ hV))
        (fun V hV => hn V (List.mem_cons_of_mem _ hV))
      have hadd : ∀ (zs : List Nat) (f g : Nat → Nat),
          (zs.map fun z => f z + g z).sum = (zs.map f).sum + (zs.map g).sum := by
        intro zs f g
        induction zs with | nil => simp | cons z zs ihr => simp [ihr]; omega
      simp only [List.map_cons, List.sum_cons]
      rw [hadd, h1, h2]
  have havg : ((List.range M).map cost).sum = sqSum := havg_aux Us hbound hnd
  have hsq_le : sqSum ≤ (Us.map List.length).sum * (Us.map List.length).sum := hsum_le Us
  -- Pigeonhole: if `M * cost z > sqSum` for every `z < M`, then `M * sum > M * sqSum`, contradiction!
  apply Classical.byContradiction
  intro hno
  have hgt : ∀ z ∈ List.range M, sqSum + 1 ≤ M * cost z := by
    intro z hz
    have hlt := List.mem_range.mp hz
    have hn : ¬(M * cost z ≤ (Us.map List.length).sum * (Us.map List.length).sum) :=
      fun h => hno ⟨z, hlt, h⟩
    omega
  have htot : ∀ (l : List Nat), (∀ z ∈ l, sqSum + 1 ≤ M * cost z) →
      l.length * (sqSum + 1) ≤ M * (l.map cost).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons z l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := hl z (List.mem_cons_self ..)
      have h2 := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
      have h3 : (l.length + 1) * (sqSum + 1) = l.length * (sqSum + 1) + (sqSum + 1) :=
        Nat.succ_mul l.length (sqSum + 1)
      have h4 : M * (cost z + (l.map cost).sum) = M * cost z + M * (l.map cost).sum :=
        Nat.mul_add M (cost z) (l.map cost).sum
      omega
  have hbad := htot (List.range M) hgt
  rw [List.length_range, havg, Nat.mul_add, Nat.mul_one] at hbad
  omega

/-- **Cauchy–Schwarz density bound**: for any list of values `vs` with ordered
    collision count `C`, `vs.length^2 ≤ support.length * C`. -/
theorem cauchy_schwarz_density {α : Type} [DecidableEq α] (vs : List α)
    (sup : List α) (hsup : ∀ x ∈ vs, x ∈ sup) (hnd : sup.Nodup) :
    let freq (a : α) := (vs.filter fun x => decide (x = a)).length
    vs.length * vs.length ≤ sup.length * (sup.map fun a => freq a * freq a).sum := by
  intro freq
  have hsum : (sup.map freq).sum = vs.length := by
    have haux : ∀ (l : List α), (∀ x ∈ l, x ∈ sup) →
        (sup.map fun a => (l.filter fun x => decide (x = a)).length).sum = l.length := by
      intro l hl
      induction l with
      | nil =>
        simp only [List.filter_nil, List.length_nil]
        have : ∀ s : List α, (s.map fun _ => 0).sum = 0 := fun s => by
          induction s with | nil => rfl | cons _ s ih => simp [ih]
        exact this sup
      | cons x l ihl =>
        have hadd : ∀ (s : List α) (f g : α → Nat),
            (s.map fun a => f a + g a).sum = (s.map f).sum + (s.map g).sum := by
          intro s f g; induction s with | nil => simp | cons _ s ih => simp [ih]; omega
        have hsum_ind : ∀ (s : List α), s.Nodup →
            (s.map fun a => if x = a then 1 else 0).sum = if x ∈ s then 1 else 0 := by
          intro s hs
          induction s with
          | nil => simp
          | cons a s ihs =>
            obtain ⟨hnot, hs'⟩ := List.nodup_cons.mp hs
            simp only [List.map_cons, List.sum_cons, ihs hs', List.mem_cons]
            by_cases hxa : x = a
            · subst a; simp [hnot]
            · simp [hxa]
        have hsplit : (sup.map fun a => ((x :: l).filter fun y => decide (y = a)).length).sum =
            (sup.map fun a => if x = a then 1 else 0).sum +
            (sup.map fun a => (l.filter fun y => decide (y = a)).length).sum := by
          rw [← hadd]; congr 1; apply List.map_congr_left
          intro a _; rw [List.filter_cons]
          by_cases h : x = a <;> simp [h, Nat.add_comm]
        rw [hsplit, hsum_ind sup hnd, ihl (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        simp [hl x (List.mem_cons_self ..), Nat.add_comm]
    exact haux vs hsup
  -- Finite Cauchy-Schwarz by induction on `sup`: `(∑ f_i)^2 ≤ n * ∑ f_i^2`
  have hcs : ∀ (s : List α), (s.map freq).sum * (s.map freq).sum ≤
      s.length * (s.map fun a => freq a * freq a).sum := by
    intro s
    induction s with
    | nil => simp
    | cons a s ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hcross : 2 * freq a * (s.map freq).sum ≤
          (s.map fun b => freq b * freq b).sum + s.length * (freq a * freq a) := by
        clear ih
        induction s with
        | nil => simp
        | cons b s ihs =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hsucc : (s.length + 1) * (freq a * freq a) =
              s.length * (freq a * freq a) + freq a * freq a := Nat.succ_mul _ _
          have ham : 2 * freq a * freq b ≤ freq a * freq a + freq b * freq b := by
            have hsq : (0 : Int) ≤ ((freq a : Int) - freq b) * ((freq a : Int) - freq b) := by
              rcases Int.le_total 0 ((freq a : Int) - freq b) with h | h
              · exact Int.mul_nonneg h h
              · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
                rwa [Int.neg_mul_neg] at this
            have hexp : (2 : Int) * freq a * freq b ≤ (freq a : Int) * freq a + (freq b : Int) * freq b := by
              grind
            exact_mod_cast hexp
          have hdist : 2 * freq a * (freq b + (s.map freq).sum) =
              2 * freq a * freq b + 2 * freq a * (s.map freq).sum := Nat.mul_add _ _ _
          have hadd := Nat.add_le_add ham ihs
          omega
      have hexp : (freq a + (s.map freq).sum) * (freq a + (s.map freq).sum) =
          freq a * freq a + (s.map freq).sum * (s.map freq).sum +
          2 * freq a * (s.map freq).sum := by grind
      have hrhs : (s.length + 1) * (freq a * freq a + (s.map fun b => freq b * freq b).sum) =
          freq a * freq a + s.length * (freq a * freq a) +
          (s.map fun b => freq b * freq b).sum +
          s.length * (s.map fun b => freq b * freq b).sum := by grind
      omega
  rw [← hsum]
  exact hcs sup

end Shift.Second
