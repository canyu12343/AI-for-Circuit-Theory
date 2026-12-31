import AgSevenAbstract
import RxGraph

/- Milestone 2: adaptation of the abstract forcing theorem directly to
   `RightRef.Graph.Legal` and `RightRef.Graph.labels`.
   No cleanliness, no output distinctness, and no extra-slot pre-selection
   are assumed on the competing program `c : Code`. -/

namespace ReverseSeven
open Gap Acceptance.Ref RightRef.Graph

/-- First-birth timestamp for non-root values in reverse-topological `Code`.
    Because `Code` lists the latest instruction at the head, the first birth of `v`
    is the deepest instruction in the tail whose output is `v`. -/
def birthTime : Code → Int → Nat
  | [], _ => 0
  | i :: rest, v =>
    if v ∈ labels rest then birthTime rest v
    else if i.z = v then rest.length + 1
    else 0

/-- Canonical first-birth timestamp assigning `0` to the free root `1`
    even if an unclean program recomputes `1`. -/
def firstTime (c : Code) (v : Int) : Nat :=
  if v = 1 then 0 else birthTime c v

theorem firstTime_one (c : Code) : firstTime c 1 = 0 := by
  simp [firstTime]

theorem birthTime_le_length : ∀ (c : Code) (v : Int), birthTime c v ≤ c.length
  | [], _ => Nat.le_refl 0
  | i :: rest, v => by
    show (if v ∈ labels rest then birthTime rest v
          else if i.z = v then rest.length + 1 else 0) ≤ (i :: rest).length
    by_cases hm : v ∈ labels rest
    · rw [ite_eq_left hm]
      have ih := birthTime_le_length rest v
      simp only [List.length_cons]
      omega
    · rw [ite_eq_right hm]
      by_cases hz : i.z = v
      · rw [ite_eq_left hz]
        simp only [List.length_cons]
        omega
      · rw [ite_eq_right hz]
        exact Nat.zero_le _

theorem firstTime_le_length (c : Code) (v : Int) : firstTime c v ≤ c.length := by
  unfold firstTime
  by_cases h1 : v = 1
  · rw [ite_eq_left h1]
    exact Nat.zero_le _
  · rw [ite_eq_right h1]
    exact birthTime_le_length c v

theorem firstTime_cons_of_mem {i : Instr} {rest : Code} {v : Int}
    (hv : v ∈ 1 :: labels rest) : firstTime (i :: rest) v = firstTime rest v := by
  unfold firstTime
  by_cases h1 : v = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    have hm : v ∈ labels rest := (List.mem_cons.mp hv).resolve_left h1
    show (if v ∈ labels rest then birthTime rest v
          else if i.z = v then rest.length + 1 else 0) = birthTime rest v
    rw [ite_eq_left hm]

theorem firstTime_cons_new {i : Instr} {rest : Code} {v : Int}
    (h1 : v ≠ 1) (hn : v ∉ labels rest) (hz : i.z = v) :
    firstTime (i :: rest) v = rest.length + 1 := by
  unfold firstTime
  rw [ite_eq_right h1]
  show (if v ∈ labels rest then birthTime rest v
        else if i.z = v then rest.length + 1 else 0) = rest.length + 1
  rw [ite_eq_right hn, ite_eq_left hz]

/-- Every non-root label produced by a legal program has a first-birth instruction
    whose parents are available and have strictly smaller `firstTime`. -/
theorem firstTime_birth {c : Code} (ok : Legal c) {v : Int} (h1 : v ≠ 1) (hv : v ∈ labels c) :
    ∃ g ∈ c, g.z = v ∧ operation g ∧
      g.a ∈ 1 :: labels c ∧ g.b ∈ 1 :: labels c ∧
      firstTime c g.a < firstTime c v ∧ firstTime c g.b < firstTime c v := by
  induction ok with
  | nil => exact (List.not_mem_nil hv).elim
  | @cons i rest _ ha hb _ _ op ih =>
    have ext : ∀ x ∈ 1 :: labels rest, x ∈ 1 :: labels (i :: rest) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem i.z hx')
    by_cases old : v ∈ labels rest
    · obtain ⟨g, hg, hgz, hop, hga, hgb, hta, htb⟩ := ih old
      refine ⟨g, List.mem_cons_of_mem i hg, hgz, hop, ext _ hga, ext _ hgb, ?_, ?_⟩
      · rw [firstTime_cons_of_mem hga, firstTime_cons_of_mem (List.mem_cons_of_mem 1 old)]
        exact hta
      · rw [firstTime_cons_of_mem hgb, firstTime_cons_of_mem (List.mem_cons_of_mem 1 old)]
        exact htb
    · have hiz : i.z = v := ((List.mem_cons.mp hv).resolve_right old).symm
      refine ⟨i, List.mem_cons_self, hiz, op, ext _ ha, ext _ hb, ?_, ?_⟩
      · rw [firstTime_cons_of_mem ha, firstTime_cons_new h1 old hiz]
        have := firstTime_le_length rest i.a
        omega
      · rw [firstTime_cons_of_mem hb, firstTime_cons_new h1 old hiz]
        have := firstTime_le_length rest i.b
        omega

/-- Distinct non-root outputs receive distinct `firstTime` timestamps. -/
theorem firstTime_inj : ∀ {c : Code} {u v : Int},
    u ≠ 1 → v ≠ 1 → u ∈ labels c → v ∈ labels c →
    firstTime c u = firstTime c v → u = v
  | [], _, _, _, _, hu, _, _ => (List.not_mem_nil hu).elim
  | i :: rest, u, v, hu1, hv1, hu, hv, heq => by
    by_cases hou : u ∈ labels rest
    · by_cases hov : v ∈ labels rest
      · rw [firstTime_cons_of_mem (List.mem_cons_of_mem 1 hou),
            firstTime_cons_of_mem (List.mem_cons_of_mem 1 hov)] at heq
        exact firstTime_inj hu1 hv1 hou hov heq
      · have hiv : i.z = v := ((List.mem_cons.mp hv).resolve_right hov).symm
        rw [firstTime_cons_of_mem (List.mem_cons_of_mem 1 hou),
            firstTime_cons_new hv1 hov hiv] at heq
        have := firstTime_le_length rest u
        omega
    · have hiu : i.z = u := ((List.mem_cons.mp hu).resolve_right hou).symm
      by_cases hov : v ∈ labels rest
      · rw [firstTime_cons_new hu1 hou hiu,
            firstTime_cons_of_mem (List.mem_cons_of_mem 1 hov)] at heq
        have := firstTime_le_length rest v
        omega
      · have hiv : i.z = v := ((List.mem_cons.mp hv).resolve_right hov).symm
        exact hiu.symm.trans hiv

/-- When `labels c` has no duplicates, each output value corresponds to a unique instruction. -/
theorem instr_unique_of_nodup : ∀ {c : Code}, (labels c).Nodup →
    ∀ {g₁ g₂ : Instr}, g₁ ∈ c → g₂ ∈ c → g₁.z = g₂.z → g₁ = g₂
  | [], _, _, _, h1, _, _ => (List.not_mem_nil h1).elim
  | _ :: _, nd, g₁, g₂, h1, h2, hz => by
    obtain ⟨ni, nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact False.elim (ni (List.mem_map.mpr ⟨g₂, h2', hz.symm⟩))
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact False.elim (ni (List.mem_map.mpr ⟨g₁, h1', hz⟩))
      · exact instr_unique_of_nodup nd' h1' h2' hz

/-- When `labels c` has no duplicates, every non-root instruction in `c` satisfies
    `operation` and strict `firstTime` ordering on both parents. -/
theorem instr_birth_of_nodup {c : Code} (ok : Legal c) (nd : (labels c).Nodup)
    {g : Instr} (hg : g ∈ c) (h1 : g.z ≠ 1) :
    operation g ∧ g.a ∈ 1 :: labels c ∧ g.b ∈ 1 :: labels c ∧
      firstTime c g.a < firstTime c g.z ∧ firstTime c g.b < firstTime c g.z := by
  have hz : g.z ∈ labels c := List.mem_map.mpr ⟨g, hg, rfl⟩
  obtain ⟨g', hg', hgz, hop, hga, hgb, hta, htb⟩ := firstTime_birth ok h1 hz
  have heq : g = g' := instr_unique_of_nodup nd hg hg' hgz.symm
  subst heq
  exact ⟨hop, hga, hgb, hta, htb⟩

private theorem perm_nodup {α : Type} {l₁ l₂ : List α} (p : l₁.Perm l₂) (nd : l₁.Nodup) :
    l₂.Nodup := by
  induction p with
  | nil => exact nd
  | cons _ h ih =>
    obtain ⟨nx, nd'⟩ := List.nodup_cons.mp nd
    exact List.nodup_cons.mpr ⟨fun hm => nx (h.symm.subset hm), ih nd'⟩
  | swap x _ _ =>
    obtain ⟨ny, nd1⟩ := List.nodup_cons.mp nd
    obtain ⟨nx, ndl⟩ := List.nodup_cons.mp nd1
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ndl⟩⟩
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ny List.mem_cons_self
      · exact nx hx'
    · intro hy
      exact ny (List.mem_cons_of_mem x hy)
  | trans _ _ ih1 ih2 => exact ih2 (ih1 nd)

/-- Deduce the two extra slots directly from the length bound `c.length ≤ T.length + 2`. -/
theorem extra_two_slots {spec : SevenSpec} {T : List Int}
    (hnd : T.Nodup) (hiff : ∀ x, x ∈ T ↔ spec.A x ∧ x ≠ 1)
    {c : Code} (hcov : Outputs T (labels c)) (hlen : c.length ≤ T.length + 2) :
    ∃ e1 e2 : Int, ∀ x ∈ labels c, spec.A x ∨ x = e1 ∨ x = e2 := by
  have hno1 : 1 ∉ T := fun h => ((hiff 1).mp h).2 rfl
  have hcnt := count_extra hnd hno1 hcov
  have hlm : (labels c).length = c.length := by simp [labels]
  have hex : (Extra T (labels c)).length ≤ 2 := by omega
  cases he : Extra T (labels c) with
  | nil =>
    refine ⟨1, 1, fun x hx => ?_⟩
    by_cases hxT : x ∈ T
    · exact .inl ((hiff x).mp hxT).1
    · have hm : x ∈ Extra T (labels c) := List.mem_filter.mpr ⟨hx, by simp [hxT]⟩
      rw [he] at hm
      exact (List.not_mem_nil hm).elim
  | cons u rest =>
    cases rest with
    | nil =>
      refine ⟨u, u, fun x hx => ?_⟩
      by_cases hxT : x ∈ T
      · exact .inl ((hiff x).mp hxT).1
      · have hm : x ∈ Extra T (labels c) := List.mem_filter.mpr ⟨hx, by simp [hxT]⟩
        rw [he] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact .inr (.inl hm)
    | cons v tail =>
      cases tail with
      | nil =>
        refine ⟨u, v, fun x hx => ?_⟩
        by_cases hxT : x ∈ T
        · exact .inl ((hiff x).mp hxT).1
        · have hm : x ∈ Extra T (labels c) := List.mem_filter.mpr ⟨hx, by simp [hxT]⟩
          rw [he] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
      | cons _ _ =>
        rw [he] at hex
        simp only [List.length_cons] at hex
        omega

/-- Construct the abstract `BirthTable` from any legal `Code` with two extra slots. -/
def legalBirthTable {spec : SevenSpec} {T : List Int}
    (hiff : ∀ x, x ∈ T ↔ spec.A x ∧ x ≠ 1)
    {c : Code} (ok : Legal c) (hcov : Outputs T (labels c))
    {e1 e2 : Int} (hslots : ∀ x ∈ labels c, spec.A x ∨ x = e1 ∨ x = e2) :
    BirthTable spec where
  Present x := x ∈ labels c ∧ x ≠ 1
  time := firstTime c
  e1 := e1
  e2 := e2
  cover := by
    intro x hxA hx1
    have hxT : x ∈ T := (hiff x).mpr ⟨hxA, hx1⟩
    exact ⟨(List.mem_cons.mp (hcov x hxT)).resolve_left hx1, hx1⟩
  posOdd := by
    intro x hx
    exact (project ok).good x hx.1
  in_slots := by
    intro x hx
    exact hslots x hx.1
  birth := by
    intro x hx
    obtain ⟨g, _, hgz, hop, hga, hgb, hta, htb⟩ := firstTime_birth ok hx.2 hx.1
    have toAvail : ∀ y ∈ 1 :: labels c, y = 1 ∨ (y ∈ labels c ∧ y ≠ 1) := by
      intro y hy
      by_cases hy1 : y = 1
      · exact .inl hy1
      · exact .inr ⟨(List.mem_cons.mp hy).resolve_left hy1, hy1⟩
    exact ⟨g.a, g.b, toAvail g.a hga, toAvail g.b hgb, hta, htb, hgz ▸ op_gate hop⟩

/-- Outcome bundle for Milestone 2 on a real `RightRef.Graph.Legal` program. -/
structure LegalForced (spec : SevenSpec) (T : List Int) (c : Code) : Prop where
  mem_J : spec.J ∈ labels c
  mem_H : spec.H ∈ labels c
  len_eq : c.length = T.length + 2
  nodup : (labels c).Nodup
  no_one : 1 ∉ labels c
  perm : (spec.H :: spec.J :: T).Perm (labels c)
  time_H_lt_C : firstTime c spec.H < firstTime c spec.C
  time_H_lt_J : firstTime c spec.H < firstTime c spec.J
  time_J_lt_Z : ∀ i : Fin 6, firstTime c spec.J < firstTime c (spec.Z i)

/-- Milestone 2 main theorem (via `Gap.Outputs T (labels c)`):
    every legal program covering `T = A \ {1}` with `c.length ≤ T.length + 2`
    must compute both `J` and `H`, achieves exact length `T.length + 2`,
    has no repeated outputs, never recomputes `1`, and obeys the forced birth order. -/
theorem legal_forces_HJ_outputs {spec : SevenSpec}
    {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P)
    {T : List Int} (hnd : T.Nodup) (hiff : ∀ x, x ∈ T ↔ spec.A x ∧ x ≠ 1)
    {c : Code} (ok : Legal c) (hcov : Outputs T (labels c))
    (hlen : c.length ≤ T.length + 2) :
    LegalForced spec T c := by
  obtain ⟨e1, e2, hslots⟩ := extra_two_slots hnd hiff hcov hlen
  let tbl := legalBirthTable hiff ok hcov hslots
  have forced := tbl.forces_HJ tests
  have hJ : spec.J ∈ labels c := forced.present_J.1
  have hH : spec.H ∈ labels c := forced.present_H.1
  have hno1 : 1 ∉ T := fun h => ((hiff 1).mp h).2 rfl
  have hH_not_T : spec.H ∉ T := fun h => spec.H_not_A ((hiff spec.H).mp h).1
  have hJ_not_T : spec.J ∉ T := fun h => spec.J_not_A ((hiff spec.J).mp h).1
  have hge := two_more hnd hno1 hcov spec.H_ne_J hH_not_T hJ_not_T hH hJ
  have hlm : (labels c).length = c.length := by simp [labels]
  have hlen_eq : c.length = T.length + 2 := by omega
  let V : List Int := spec.H :: spec.J :: T
  have hV_nd : V.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hJ_not_T, hnd⟩⟩
    intro hm
    rcases List.mem_cons.mp hm with hHJ | hHT
    · exact spec.H_ne_J hHJ
    · exact hH_not_T hHT
  have hV_sub : V ⊆ labels c := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact hH
    · rcases List.mem_cons.mp hx1 with rfl | hxT
      · exact hJ
      · have hxne1 : x ≠ 1 := ((hiff x).mp hxT).2
        exact (List.mem_cons.mp (hcov x hxT)).resolve_left hxne1
  have hV_le : (labels c).length ≤ V.length := by
    simp only [V, List.length_cons]
    omega
  have hperm : V.Perm (labels c) := perm_of_cover hV_nd hV_sub hV_le
  have hnd_c : (labels c).Nodup := perm_nodup hperm hV_nd
  have hno1_c : 1 ∉ labels c := by
    intro h1
    have h1V := hperm.symm.subset h1
    rcases List.mem_cons.mp h1V with h1H | h1'
    · exact spec.H_ne_one h1H.symm
    · rcases List.mem_cons.mp h1' with h1J | h1T
      · exact spec.J_ne_one h1J.symm
      · exact hno1 h1T
  have htJZ : ∀ i : Fin 6, firstTime c spec.J < firstTime c (spec.Z i) := by
    intro i
    have hle : firstTime c spec.J ≤ firstTime c (spec.Z i) := forced.time_J_le_Z i
    have hZi : spec.Z i ∈ labels c :=
      (List.mem_cons.mp (hcov (spec.Z i) ((hiff (spec.Z i)).mpr ⟨spec.Z_in_A i, spec.Z_ne_one i⟩))).resolve_left
        (spec.Z_ne_one i)
    have hne : firstTime c spec.J ≠ firstTime c (spec.Z i) := fun heq =>
      spec.J_ne_Z i (firstTime_inj spec.J_ne_one (spec.Z_ne_one i) hJ hZi heq)
    omega
  exact ⟨hJ, hH, hlen_eq, hnd_c, hno1_c, hperm, forced.time_H_lt_C, forced.time_H_lt_J, htJZ⟩

/-- Direct subset-coverage entry point (`∀ t ∈ T, t ∈ labels c`). -/
theorem legal_forces_HJ {spec : SevenSpec}
    {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P)
    {T : List Int} (hnd : T.Nodup) (hiff : ∀ x, x ∈ T ↔ spec.A x ∧ x ≠ 1)
    {c : Code} (ok : Legal c) (hcov : ∀ t ∈ T, t ∈ labels c)
    (hlen : c.length ≤ T.length + 2) :
    LegalForced spec T c :=
  legal_forces_HJ_outputs tests hnd hiff ok (fun t ht => List.mem_cons_of_mem 1 (hcov t ht)) hlen

end ReverseSeven
