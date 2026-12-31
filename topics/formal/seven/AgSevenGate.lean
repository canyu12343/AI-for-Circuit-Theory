import AgSevenLegal

/- Milestone 3: under explicit local arithmetic exclusions (no program-level
   assumptions), every competing `RightRef.Graph.Legal` program must order `J`
   before `C` and contain the exact reverse left subtraction gate
   `i.right = false, i.z = J, i.a = 1, i.b = H, i.q = e`. -/

namespace ReverseSeven
open Gap Acceptance.Ref RightRef.Graph

/-! ### Elementary local arithmetic exclusion lemmas -/

private theorem two_le_pow {q : Nat} (hq : 1 ≤ q) : (2 : Int) ≤ 2 ^ q := by
  cases q with
  | zero => omega
  | succ d =>
    rw [Int.pow_succ]
    have hp : (0 : Int) < 2 ^ d := Int.pow_pos (by decide)
    omega

/-- Scaling a label `h` cannot produce a strictly smaller `z` using any co-parent `x ≤ h`. -/
theorem no_scale_larger {h x z : Int}
    (hh : 0 < h) (hx0 : 0 < x) (hxh : x ≤ h) (hz0 : 0 < z) (hzh : z < h) :
    ¬ Sc h x z := by
  rintro ⟨q, hq, e⟩
  have h2 : (2 : Int) ≤ 2 ^ q := two_le_pow hq
  have hmul : 2 * h ≤ (2 : Int) ^ q * h :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  rcases e with e | e | e <;> omega

/-- Repeating a positive odd label `h` cannot generate any smaller positive label `z < h`. -/
theorem no_repeat_smaller {h z : Int} (hh : PosOdd h) (hz : 0 < z) (hlt : z < h) :
    ¬ Gate h h z := by
  intro hg
  rcases hg with h1 | h2 | h3
  · exact no_scale_larger hh.1 hh.1 (by omega) hz hlt h1
  · exact no_scale_larger hh.1 hh.1 (by omega) hz hlt h2
  · obtain ⟨q, hq, e⟩ := h3
    rcases e with e | e | e
    · cases q with
      | zero => omega
      | succ d =>
        cases d with
        | zero =>
          have h2z : 2 * z = h + h := by simpa using e
          omega
        | succ k =>
          have heq : (2 : Int) ^ k * 2 * 2 * z = 2 * (2 * ((2 : Int) ^ k * z)) := by grind
          rw [Int.pow_succ, Int.pow_succ, heq] at e
          obtain ⟨u, hu⟩ := hh.2
          omega
    · have hmul : 0 < (2 : Int) ^ q * z := Int.mul_pos (Int.pow_pos (by decide)) hz
      omega
    · have hmul : 0 < (2 : Int) ^ q * z := Int.mul_pos (Int.pow_pos (by decide)) hz
      omega

/-- Unique 2-adic factorization when `2^q * x = 2^e` with `x` odd. -/
theorem pow_mul_odd_eq_pow {x : Int} {q e : Nat} (ho : IsOdd x)
    (heq : (2 : Int) ^ q * x = 2 ^ e) : q = e ∧ x = 1 := by
  have hpos : (0 : Int) < 2 ^ e := Int.pow_pos (by decide)
  have hf1 := fact hpos ho heq.symm
  have hf2 := fact_pow e
  exact ⟨hf1.1.symm.trans hf2.1, hf1.2.symm.trans hf2.2⟩

/-- Helper lemma to discharge `no_sum_HJ_from_S`: if `H + J = 2 * u` with `u` positive odd
    and every `x ∈ S` is odd with `x < u`, then `2^q * x ≠ H + J` for all `x ∈ S`. -/
theorem no_sum_of_half_odd {H J u : Int} {S : Int → Prop}
    (hu_pos : 0 < u) (hu_odd : IsOdd u) (hsum : H + J = 2 * u)
    (hS_odd : ∀ x, S x → IsOdd x) (hS_lt : ∀ x, S x → x < u) :
    ∀ x, S x → ∀ q : Nat, 1 ≤ q → (2 : Int) ^ q * x ≠ H + J := by
  intro x hx q _ heq
  have hpos : (0 : Int) < 2 * u := by omega
  have hf1 := fact hpos (hS_odd x hx) (hsum.symm.trans heq.symm)
  have hf2 := fact hpos hu_odd (p := 1) (by rw [Int.pow_one])
  have hxu : x = u := hf1.2.symm.trans hf2.2
  have hlt := hS_lt x hx
  omega

/-! ### Local arithmetic tests for forcing the reverse left subtraction gate -/

/-- Purely local arithmetic conditions on `(spec, e)` that force the `J`-gate
    to be `i.right = false, i.z = J, i.a = 1, i.b = H, i.q = e`.
    None of these fields mention programs, graphs, or global optimality. -/
structure ReverseGateTests (spec : SevenSpec) (e : Nat) : Prop where
  /-- Exact reverse-subtraction identity `H - J = 2^e` (e.g. `e = 2w`). -/
  H_sub_J : spec.H - spec.J = (2 : Int) ^ e
  /-- Size ordering `C < H`, `J < H`, and `x < H` for all `x ∈ S`. -/
  C_lt_H : spec.C < spec.H
  J_lt_H : spec.J < spec.H
  S_lt_H : ∀ x, spec.S x → x < spec.H
  /-- `H` paired with any base anchor `x ∈ S` cannot generate `C`. -/
  no_C_from_HS : ∀ x, spec.S x → ¬ Gate spec.H x spec.C
  /-- Scaling `J` cannot hit `H ± x` for any `x ∈ S` (without `C`). -/
  no_scale_J_from_HS : ∀ x, spec.S x → ¬ Sc spec.J spec.H x
  /-- `H + J` is not a shifted multiple of any `x ∈ S`. -/
  no_sum_HJ_from_S : ∀ x, spec.S x → ∀ q : Nat, 1 ≤ q → (2 : Int) ^ q * x ≠ spec.H + spec.J

/-- Outcome bundle for Milestone 3. -/
structure ForcedReverseGate (spec : SevenSpec) (e : Nat) (T : List Int) (c : Code) : Prop where
  forced : LegalForced spec T c
  time_J_lt_C : firstTime c spec.J < firstTime c spec.C
  exists_gate : ∃ i ∈ c, i.right = false ∧ i.z = spec.J ∧ i.a = 1 ∧ i.b = spec.H ∧ i.q = e
  unique_gate : ∀ i ∈ c, i.z = spec.J → i.right = false ∧ i.a = 1 ∧ i.b = spec.H ∧ i.q = e

/-- Milestone 3 main theorem (via `Gap.Outputs T (labels c)`):
    combining the four sufficient tests with the local reverse-gate exclusions forces
    `J` to precede `C` and forces the unique `J`-producing instruction to be
    `i.right = false, i.z = J, i.a = 1, i.b = H, i.q = e`. -/
theorem legal_forces_reverse_gate_outputs {spec : SevenSpec}
    {P : Int → Int → (Int → Prop) → Int → Prop} {e : Nat}
    (tests : SufficientTests spec P) (rtests : ReverseGateTests spec e)
    {T : List Int} (hnd : T.Nodup) (hiff : ∀ x, x ∈ T ↔ spec.A x ∧ x ≠ 1)
    {c : Code} (ok : Legal c) (hcov : Outputs T (labels c))
    (hlen : c.length ≤ T.length + 2) :
    ForcedReverseGate spec e T c := by
  have forced := legal_forces_HJ_outputs tests hnd hiff ok hcov hlen
  have avail_in : ∀ x ∈ 1 :: labels c, spec.A' x ∨ x = spec.H := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxc
    · exact .inl (.inl spec.one_in_A)
    · have hxV := forced.perm.symm.subset hxc
      rcases List.mem_cons.mp hxV with rfl | hx1
      · exact .inr rfl
      · rcases List.mem_cons.mp hx1 with rfl | hxT
        · exact .inl (.inr rfl)
        · exact .inl (.inl ((hiff x).mp hxT).1)
  have avail_posOdd : ∀ x ∈ 1 :: labels c, PosOdd x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxc
    · exact PosOdd.one
    · exact (project ok).good x hxc
  have hC_mem : spec.C ∈ labels c :=
    (List.mem_cons.mp (hcov spec.C ((hiff spec.C).mpr ⟨spec.C_in_A, spec.C_ne_one⟩))).resolve_left
      spec.C_ne_one
  -- Step 1: rule out `firstTime c C < firstTime c J`, hence `firstTime c J < firstTime c C`.
  have htJC : firstTime c spec.J < firstTime c spec.C := by
    apply Classical.byContradiction
    intro hnot
    have hne : firstTime c spec.J ≠ firstTime c spec.C := fun heq =>
      spec.J_ne_C (firstTime_inj spec.J_ne_one spec.C_ne_one forced.mem_J hC_mem heq)
    have htCJ : firstTime c spec.C < firstTime c spec.J := by omega
    obtain ⟨gC, _, hgCz, hopC, hgaC, hgbC, htaC, htbC⟩ :=
      firstTime_birth ok spec.C_ne_one hC_mem
    have before_C : ∀ x ∈ 1 :: labels c, firstTime c x < firstTime c spec.C →
        spec.S x ∨ x = spec.H := by
      intro x hx htx
      rcases avail_in x hx with ((hxS | rfl | ⟨i, rfl⟩) | rfl) | rfl
      · exact .inl hxS
      · omega
      · have := forced.time_J_lt_Z i
        omega
      · omega
      · exact .inr rfl
    have hgC : Gate gC.a gC.b spec.C := hgCz ▸ op_gate hopC
    rcases before_C gC.a hgaC htaC with haS | haH
    · rcases before_C gC.b hgbC htbC with hbS | hbH
      · exact tests.test1_C gC.a gC.b (.inl (.inl haS)) (fun heq => spec.C_not_S (heq ▸ haS))
          (.inl (.inl hbS)) (fun heq => spec.C_not_S (heq ▸ hbS)) hgC
      · rw [hbH] at hgC
        exact rtests.no_C_from_HS gC.a haS hgC.swap
    · rw [haH] at hgC
      rcases before_C gC.b hgbC htbC with hbS | hbH
      · exact rtests.no_C_from_HS gC.b hbS hgC
      · rw [hbH] at hgC
        have hH_po : PosOdd spec.H := avail_posOdd spec.H (List.mem_cons_of_mem 1 forced.mem_H)
        have hC_po : PosOdd spec.C := avail_posOdd spec.C (List.mem_cons_of_mem 1 hC_mem)
        exact no_repeat_smaller hH_po hC_po.1 rtests.C_lt_H hgC
  -- Step 2: pin down the unique instruction producing `J`.
  obtain ⟨gJ, hgJ_mem, hgJz, hopJ, hgaJ, hgbJ, htaJ, htbJ⟩ :=
    firstTime_birth ok spec.J_ne_one forced.mem_J
  have before_J : ∀ x ∈ 1 :: labels c, firstTime c x < firstTime c spec.J →
      spec.S x ∨ x = spec.H := by
    intro x hx htx
    rcases avail_in x hx with ((hxS | rfl | ⟨i, rfl⟩) | rfl) | rfl
    · exact .inl hxS
    · omega
    · have := forced.time_J_lt_Z i
      omega
    · omega
    · exact .inr rfl
  have hH_po : PosOdd spec.H := avail_posOdd spec.H (List.mem_cons_of_mem 1 forced.mem_H)
  have hJ_po : PosOdd spec.J := avail_posOdd spec.J (List.mem_cons_of_mem 1 forced.mem_J)
  have hgJ_gate : Gate gJ.a gJ.b spec.J := hgJz ▸ op_gate hopJ
  have hparents : (gJ.a = spec.H ∧ spec.S gJ.b) ∨ (spec.S gJ.a ∧ gJ.b = spec.H) := by
    rcases before_J gJ.a hgaJ htaJ with haS | haH
    · rcases before_J gJ.b hgbJ htbJ with hbS | hbH
      · exact (tests.test1_J gJ.a gJ.b (.inl haS) (.inl hbS) hgJ_gate).elim
      · exact .inr ⟨haS, hbH⟩
    · rcases before_J gJ.b hgbJ htbJ with hbS | hbH
      · exact .inl ⟨haH, hbS⟩
      · rw [haH, hbH] at hgJ_gate
        exact (no_repeat_smaller hH_po hJ_po.1 rtests.J_lt_H hgJ_gate).elim
  obtain ⟨hqJ, hop_body⟩ := hopJ
  have hright_false : gJ.right = false := by
    cases hfl : gJ.right
    · rfl
    · have hop_t : (2 : Int) ^ gJ.q * spec.J = gJ.a + gJ.b ∨
          (2 : Int) ^ gJ.q * spec.J = gJ.a - gJ.b ∨
          (2 : Int) ^ gJ.q * spec.J = gJ.b - gJ.a := by
        simpa [hfl, hgJz] using hop_body
      rcases hparents with ⟨haH, hbS⟩ | ⟨haS, hbH⟩
      · rw [haH] at hop_t
        exact (rtests.no_scale_J_from_HS gJ.b hbS ⟨gJ.q, hqJ, hop_t⟩).elim
      · rw [hbH] at hop_t
        exact (rtests.no_scale_J_from_HS gJ.a haS (Sc.swap ⟨gJ.q, hqJ, hop_t⟩)).elim
  have hop_f : (2 : Int) ^ gJ.q * gJ.a = gJ.b + spec.J ∨
      (2 : Int) ^ gJ.q * gJ.a = gJ.b - spec.J ∨
      (2 : Int) ^ gJ.q * gJ.a = spec.J - gJ.b := by
    simpa [hright_false, hgJz] using hop_body
  have h_aS_bH : spec.S gJ.a ∧ gJ.b = spec.H := by
    rcases hparents with ⟨haH, hbS⟩ | hok
    · rw [haH] at hop_f
      have hb_po : PosOdd gJ.b := avail_posOdd gJ.b hgbJ
      have hb_lt : gJ.b ≤ spec.H := by
        have := rtests.S_lt_H gJ.b hbS
        omega
      exact (no_scale_larger hH_po.1 hb_po.1 hb_lt hJ_po.1 rtests.J_lt_H ⟨gJ.q, hqJ, hop_f⟩).elim
    · exact hok
  obtain ⟨haS, hbH⟩ := h_aS_bH
  rw [hbH] at hop_f
  have ha_po : PosOdd gJ.a := avail_posOdd gJ.a hgaJ
  have ha_q : gJ.q = e ∧ gJ.a = 1 := by
    rcases hop_f with hsum | hsub | hneg
    · exact (rtests.no_sum_HJ_from_S gJ.a haS gJ.q hqJ hsum).elim
    · rw [rtests.H_sub_J] at hsub
      exact pow_mul_odd_eq_pow ha_po.2 hsub
    · have hpos : 0 < (2 : Int) ^ gJ.q * gJ.a := Int.mul_pos (Int.pow_pos (by decide)) ha_po.1
      have := rtests.J_lt_H
      omega
  refine ⟨forced, htJC, ⟨gJ, hgJ_mem, hright_false, hgJz, ha_q.2, hbH, ha_q.1⟩, ?_⟩
  intro i hi hiz
  have heq : i = gJ := instr_unique_of_nodup forced.nodup hi hgJ_mem (hiz.trans hgJz.symm)
  subst heq
  exact ⟨hright_false, ha_q.2, hbH, ha_q.1⟩

/-- Direct subset-coverage entry point for Milestone 3. -/
theorem legal_forces_reverse_gate {spec : SevenSpec}
    {P : Int → Int → (Int → Prop) → Int → Prop} {e : Nat}
    (tests : SufficientTests spec P) (rtests : ReverseGateTests spec e)
    {T : List Int} (hnd : T.Nodup) (hiff : ∀ x, x ∈ T ↔ spec.A x ∧ x ≠ 1)
    {c : Code} (ok : Legal c) (hcov : ∀ t ∈ T, t ∈ labels c)
    (hlen : c.length ≤ T.length + 2) :
    ForcedReverseGate spec e T c :=
  legal_forces_reverse_gate_outputs tests rtests hnd hiff ok
    (fun t ht => List.mem_cons_of_mem 1 (hcov t ht)) hlen

/-- Immediate corollary: any left-shift cap `RightRef.Graph.Left s c` satisfies `e ≤ s`. -/
theorem left_bound_ge_e {spec : SevenSpec} {e s : Nat} {T : List Int} {c : Code}
    (res : ForcedReverseGate spec e T c) (hleft : Left s c) : e ≤ s := by
  obtain ⟨i, hi, hright, _, _, _, hq⟩ := res.exists_gate
  have hle := hleft i hi hright
  omega

end ReverseSeven
