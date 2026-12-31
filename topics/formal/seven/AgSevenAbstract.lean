import Circuit

/- Milestone 1: abstract combinatorial forcing of the two extra labels `H, J`
   from the four local sufficient tests in `factored.md`.
   No finite shift cap, no bounded helper domain, and no program-level optimality
   are assumed. -/

namespace ReverseSeven
open Gap

/-- Positive odd integers, matching the circuit value domain. -/
def PosOdd (x : Int) : Prop := 0 < x ∧ IsOdd x

theorem PosOdd.one : PosOdd 1 := ⟨by decide, one_odd⟩

/-- Fixed instance data: base pool `S` containing `1`, seven distinct targets
    `C` and `Z 0, ..., Z 5` outside `S`, and two distinct designated labels
    `H, J` outside `A = S ∪ {C, Z 0, ..., Z 5}`. -/
structure SevenSpec where
  S : Int → Prop
  C : Int
  Z : Fin 6 → Int
  H : Int
  J : Int
  one_in_S : S 1
  C_not_S : ¬ S C
  Z_not_S : ∀ i, ¬ S (Z i)
  Z_ne_C : ∀ i, Z i ≠ C
  Z_inj : ∀ i j, Z i = Z j → i = j
  H_ne_J : H ≠ J
  H_not_S : ¬ S H
  H_ne_C : H ≠ C
  H_ne_Z : ∀ i, H ≠ Z i
  J_not_S : ¬ S J
  J_ne_C : J ≠ C
  J_ne_Z : ∀ i, J ≠ Z i

namespace SevenSpec

variable (spec : SevenSpec)

/-- The seven forced-entry targets `D = {C, Z_1, ..., Z_6}`. -/
def D (x : Int) : Prop := x = spec.C ∨ ∃ i : Fin 6, x = spec.Z i

/-- The base plus seven targets `A = S ∪ D`. -/
def A (x : Int) : Prop := spec.S x ∨ spec.D x

/-- The enlarged anchor pool `A' = A ∪ {J}`. -/
def A' (x : Int) : Prop := spec.A x ∨ x = spec.J

theorem C_in_D : spec.D spec.C := .inl rfl
theorem Z_in_D (i : Fin 6) : spec.D (spec.Z i) := .inr ⟨i, rfl⟩
theorem C_in_A : spec.A spec.C := .inr spec.C_in_D
theorem Z_in_A (i : Fin 6) : spec.A (spec.Z i) := .inr (spec.Z_in_D i)
theorem one_in_A : spec.A 1 := .inl spec.one_in_S

theorem C_ne_one : spec.C ≠ 1 := fun h => spec.C_not_S (h.symm ▸ spec.one_in_S)
theorem Z_ne_one (i : Fin 6) : spec.Z i ≠ 1 := fun h => spec.Z_not_S i (h.symm ▸ spec.one_in_S)
theorem H_ne_one : spec.H ≠ 1 := fun h => spec.H_not_S (h.symm ▸ spec.one_in_S)
theorem J_ne_one : spec.J ≠ 1 := fun h => spec.J_not_S (h.symm ▸ spec.one_in_S)

theorem H_not_A : ¬ spec.A spec.H := by
  rintro (h | h | ⟨i, h⟩)
  · exact spec.H_not_S h
  · exact spec.H_ne_C h
  · exact spec.H_ne_Z i h

theorem J_not_A : ¬ spec.A spec.J := by
  rintro (h | h | ⟨i, h⟩)
  · exact spec.J_not_S h
  · exact spec.J_ne_C h
  · exact spec.J_ne_Z i h

theorem H_not_A' : ¬ spec.A' spec.H := by
  rintro (h | h)
  · exact spec.H_not_A h
  · exact spec.H_ne_J h

theorem A_sub_A' {x : Int} (hx : spec.A x) : spec.A' x := .inl hx

theorem not_A'_of_not_A_ne_J {x : Int} (hn : ¬ spec.A x) (hj : x ≠ spec.J) : ¬ spec.A' x := by
  rintro (h | h)
  · exact hn h
  · exact hj h

theorem D_not_S {x : Int} (hd : spec.D x) : ¬ spec.S x := by
  rcases hd with rfl | ⟨i, rfl⟩
  · exact spec.C_not_S
  · exact spec.Z_not_S i

end SevenSpec

/-- A solo entry into `t` using helper `h` over anchor pool `V`:
    either `h` is repeated `(h, h)`, or `h` is paired with an anchor `x ∈ V` distinct from `t`. -/
def SoloGate (V : Int → Prop) (h t a b : Int) : Prop :=
  Gate a b t ∧
  ((a = h ∧ b = h) ∨
   (a = h ∧ V b ∧ b ≠ t) ∨
   (b = h ∧ V a ∧ a ≠ t))

/-- Whether `x` occurs as one of the two parent labels `(a, b)`. -/
def Uses (x a b : Int) : Prop := a = x ∨ b = x

theorem SoloGate.uses_helper {V : Int → Prop} {h t a b : Int}
    (hs : SoloGate V h t a b) : Uses h a b := by
  rcases hs.2 with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

theorem SoloGate.mono {V V' : Int → Prop} {h t a b : Int}
    (hsub : ∀ x, V x → V' x) (hs : SoloGate V h t a b) : SoloGate V' h t a b := by
  refine ⟨hs.1, ?_⟩
  rcases hs.2 with h1 | ⟨rfl, hb, hbt⟩ | ⟨rfl, ha, hat⟩
  · exact .inl h1
  · exact .inr (.inl ⟨rfl, hsub _ hb, hbt⟩)
  · exact .inr (.inr ⟨rfl, hsub _ ha, hat⟩)

/-- Local compatible-contact predicate: a positive odd helper `h ∉ V` can enter
    two distinct targets `t, u` via solo gates over `V` that do not use each other
    as parent labels. This is purely a local `Gate` proposition. -/
def CompatPair (V : Int → Prop) (t u h : Int) : Prop :=
  PosOdd h ∧ t ≠ u ∧ ¬ V h ∧
  ∃ a1 b1 a2 b2,
    SoloGate V h t a1 b1 ∧
    SoloGate V h u a2 b2 ∧
    ¬ (Uses u a1 b1 ∧ Uses t a2 b2)

theorem CompatPair.mono {V V' : Int → Prop} {t u h : Int}
    (hsub : ∀ x, V x → V' x) (hn : ¬ V' h) (hc : CompatPair V t u h) :
    CompatPair V' t u h := by
  rcases hc with ⟨hp, hne, _, a1, b1, a2, b2, hs1, hs2, hnc⟩
  exact ⟨hp, hne, hn, a1, b1, a2, b2, hs1.mono hsub, hs2.mono hsub, hnc⟩

/-- Timestamp monotonicity rules out mutual parent cycles, yielding `CompatPair`. -/
theorem CompatPair.of_time {V : Int → Prop} {t u h a1 b1 a2 b2 : Int} {time : Int → Nat}
    (hp : PosOdd h) (hne : t ≠ u) (hn : ¬ V h)
    (hs1 : SoloGate V h t a1 b1) (hs2 : SoloGate V h u a2 b2)
    (ha1 : time a1 < time t) (hb1 : time b1 < time t)
    (ha2 : time a2 < time u) (hb2 : time b2 < time u) :
    CompatPair V t u h := by
  refine ⟨hp, hne, hn, a1, b1, a2, b2, hs1, hs2, ?_⟩
  rintro ⟨hu1, ht2⟩
  have htu : time u < time t := by
    rcases hu1 with rfl | rfl
    · exact ha1
    · exact hb1
  have hut : time t < time u := by
    rcases ht2 with rfl | rfl
    · exact ha2
    · exact hb2
  omega

/-- The four local sufficient tests of `factored.md`, with `P` as a verified safe
    superset of `CompatPair`. -/
structure SufficientTests (spec : SevenSpec)
    (P : Int → Int → (Int → Prop) → Int → Prop) : Prop where
  /-- Safe superset property: any compatible solo contact pair belongs to `P`. -/
  P_superset : ∀ t u V h, CompatPair V t u h → P t u V h
  /-- Test 1a: no `t ∈ D` is generated by two labels in `A \ {t}` (repetition allowed). -/
  test1_D : ∀ t, spec.D t → ∀ a b, spec.A a → a ≠ t → spec.A b → b ≠ t → ¬ Gate a b t
  /-- Test 1b: `C` is unavailable from `A' \ {C}` (repetition allowed). -/
  test1_C : ∀ a b, spec.A' a → a ≠ spec.C → spec.A' b → b ≠ spec.C → ¬ Gate a b spec.C
  /-- Test 1c: `J` is unavailable from `S ∪ {C}` (repetition allowed). -/
  test1_J : ∀ a b, (spec.S a ∨ a = spec.C) → (spec.S b ∨ b = spec.C) → ¬ Gate a b spec.J
  /-- Test 2: no three distinct members of `D` share the same two distinct helpers as parents. -/
  test2 : ∀ x y, PosOdd x → PosOdd y → ¬ spec.A x → ¬ spec.A y → x ≠ y →
    ∀ t1 t2 t3, spec.D t1 → spec.D t2 → spec.D t3 →
      t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
      Gate x y t1 → Gate x y t2 → Gate x y t3 → False
  /-- Test 3a: `P(C, Z_i, A')` is empty for every `i`. -/
  test3_CZ : ∀ (i : Fin 6) h, ¬ P spec.C (spec.Z i) spec.A' h
  /-- Test 3b: triple intersection of `P(Z_i, Z_j, A)` over ordered triples is contained in `{J}`. -/
  test3_ZZZ : ∀ (i j k : Fin 6) h,
    i < j → j < k →
    P (spec.Z i) (spec.Z j) spec.A h →
    P (spec.Z i) (spec.Z k) spec.A h →
    P (spec.Z j) (spec.Z k) spec.A h →
    h = spec.J
  /-- Test 4: among members of `P(C, J, A')`, only `H` can be born from two labels of `S`. -/
  test4 : ∀ h, P spec.C spec.J spec.A' h →
    (∃ a b, spec.S a ∧ spec.S b ∧ Gate a b h) → h = spec.H

/-- Abstract timestamped birth table covering `A \ {1}` using at most two extra slots
    `e1, e2` (which are not assumed distinct or outside `A`). -/
structure BirthTable (spec : SevenSpec) where
  Present : Int → Prop
  time : Int → Nat
  e1 : Int
  e2 : Int
  cover : ∀ x, spec.A x → x ≠ 1 → Present x
  posOdd : ∀ x, Present x → PosOdd x
  in_slots : ∀ x, Present x → spec.A x ∨ x = e1 ∨ x = e2
  birth : ∀ x, Present x →
    ∃ a b, (a = 1 ∨ Present a) ∧ (b = 1 ∨ Present b) ∧
      time a < time x ∧ time b < time x ∧ Gate a b x

namespace BirthTable

variable {spec : SevenSpec} (tbl : BirthTable spec)

/-- Values available as gate inputs: the root `1` together with all born labels. -/
def Avail (x : Int) : Prop := x = 1 ∨ tbl.Present x

theorem avail_in_slots {x : Int} (hx : tbl.Avail x) :
    spec.A x ∨ x = tbl.e1 ∨ x = tbl.e2 := by
  rcases hx with rfl | hp
  · exact .inl spec.one_in_A
  · exact tbl.in_slots x hp

theorem present_of_avail_not_A {x : Int} (hx : tbl.Avail x) (hn : ¬ spec.A x) :
    tbl.Present x := by
  rcases hx with rfl | hp
  · exact (hn spec.one_in_A).elim
  · exact hp

theorem posOdd_of_avail_not_A {x : Int} (hx : tbl.Avail x) (hn : ¬ spec.A x) :
    PosOdd x :=
  tbl.posOdd x (tbl.present_of_avail_not_A hx hn)

theorem present_C : tbl.Present spec.C := tbl.cover spec.C spec.C_in_A spec.C_ne_one
theorem present_Z (i : Fin 6) : tbl.Present (spec.Z i) :=
  tbl.cover (spec.Z i) (spec.Z_in_A i) (spec.Z_ne_one i)

/-! ### Local combinatorial helpers for the 6-element pigeonhole argument -/

private inductive HasAtLeast {α : Type} (P : α → Prop) : Nat → List α → Prop
  | zero {l} : HasAtLeast P 0 l
  | skip {n x l} : HasAtLeast P n l → HasAtLeast P n (x :: l)
  | take {n x l} : P x → HasAtLeast P n l → HasAtLeast P (n + 1) (x :: l)

private theorem HasAtLeast.mono {α : Type} {P : α → Prop} {n : Nat} {l : List α}
    (h : HasAtLeast P n l) : ∀ {m : Nat}, m ≤ n → HasAtLeast P m l := by
  induction h with
  | zero =>
    intro m hm
    have rfl0 : m = 0 := by omega
    subst rfl0
    exact .zero
  | skip _ ih =>
    intro m hm
    exact .skip (ih hm)
  | take px _ ih =>
    intro m hm
    cases m with
    | zero => exact .zero
    | succ m' => exact .take px (ih (by omega))

private theorem HasAtLeast.extract1_aux {α : Type} {P : α → Prop} {n : Nat} {l : List α}
    (h : HasAtLeast P n l) : n = 1 → ∃ a ∈ l, P a := by
  induction h with
  | zero => intro hn; omega
  | skip _ ih =>
    intro hn
    obtain ⟨a, ha, pa⟩ := ih hn
    exact ⟨a, List.mem_cons_of_mem _ ha, pa⟩
  | take px _ _ =>
    intro _
    exact ⟨_, List.mem_cons_self, px⟩

private theorem HasAtLeast.extract2_aux {α : Type} {P : α → Prop} {n : Nat} {l : List α}
    (h : HasAtLeast P n l) : n = 2 → l.Nodup →
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ P a ∧ P b := by
  induction h with
  | zero => intro hn _; omega
  | skip _ ih =>
    intro hn nd
    obtain ⟨_, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨a, ha, b, hb, hne, pa, pb⟩ := ih hn nd'
    exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hne, pa, pb⟩
  | @take m x xs px hxs _ =>
    intro hn nd
    obtain ⟨nx, _⟩ := List.nodup_cons.mp nd
    obtain ⟨b, hb, pb⟩ := hxs.extract1_aux (by omega)
    exact ⟨x, List.mem_cons_self, b, List.mem_cons_of_mem _ hb,
      fun e => nx (e.symm ▸ hb), px, pb⟩

private theorem HasAtLeast.extract2 {α : Type} {P : α → Prop} {l : List α}
    (h : HasAtLeast P 2 l) (nd : l.Nodup) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ P a ∧ P b :=
  h.extract2_aux rfl nd

private theorem HasAtLeast.extract3_aux {α : Type} {P : α → Prop} {n : Nat} {l : List α}
    (h : HasAtLeast P n l) : n = 3 → l.Nodup →
    ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P a ∧ P b ∧ P c := by
  induction h with
  | zero => intro hn _; omega
  | skip _ ih =>
    intro hn nd
    obtain ⟨_, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, pa, pb, pc⟩ := ih hn nd'
    exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb,
      c, List.mem_cons_of_mem _ hc, hab, hac, hbc, pa, pb, pc⟩
  | @take m x xs px hxs _ =>
    intro hn nd
    obtain ⟨nx, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨b, hb, c, hc, hbc, pb, pc⟩ := hxs.extract2_aux (by omega) nd'
    exact ⟨x, List.mem_cons_self, b, List.mem_cons_of_mem _ hb,
      c, List.mem_cons_of_mem _ hc,
      fun e => nx (e.symm ▸ hb), fun e => nx (e.symm ▸ hc), hbc, px, pb, pc⟩

private theorem HasAtLeast.extract3 {α : Type} {P : α → Prop} {l : List α}
    (h : HasAtLeast P 3 l) (nd : l.Nodup) :
    ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P a ∧ P b ∧ P c :=
  h.extract3_aux rfl nd

private theorem partition2 {α : Type} {P Q : α → Prop} :
    ∀ (l : List α), (∀ x ∈ l, P x ∨ Q x) →
      ∃ m n, m + n = l.length ∧ HasAtLeast P m l ∧ HasAtLeast Q n l
  | [], _ => ⟨0, 0, rfl, .zero, .zero⟩
  | x :: xs, h => by
    obtain ⟨m, n, hlen, hp, hq⟩ := partition2 xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    rcases h x List.mem_cons_self with px | qx
    · exact ⟨m + 1, n, by simp only [List.length_cons]; omega, .take px hp, .skip hq⟩
    · exact ⟨m, n + 1, by simp only [List.length_cons]; omega, .skip hp, .take qx hq⟩

private theorem partition3 {α : Type} {P Q R : α → Prop} :
    ∀ (l : List α), (∀ x ∈ l, P x ∨ Q x ∨ R x) →
      ∃ k m n, k + m + n = l.length ∧
        HasAtLeast P k l ∧ HasAtLeast Q m l ∧ HasAtLeast R n l
  | [], _ => ⟨0, 0, 0, rfl, .zero, .zero, .zero⟩
  | x :: xs, h => by
    obtain ⟨k, m, n, hlen, hp, hq, hr⟩ :=
      partition3 xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    rcases h x List.mem_cons_self with px | qx | rx
    · exact ⟨k + 1, m, n, by simp only [List.length_cons]; omega,
        .take px hp, .skip hq, .skip hr⟩
    · exact ⟨k, m + 1, n, by simp only [List.length_cons]; omega,
        .skip hp, .take qx hq, .skip hr⟩
    · exact ⟨k, m, n + 1, by simp only [List.length_cons]; omega,
        .skip hp, .skip hq, .take rx hr⟩

private def allFin6 : List (Fin 6) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
   ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]

private theorem allFin6_length : allFin6.length = 6 := rfl

private theorem allFin6_nodup : allFin6.Nodup := by
  unfold allFin6
  refine List.nodup_cons.mpr ⟨by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.mk.injEq] at h; omega,
         List.nodup_cons.mpr ⟨by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.mk.injEq] at h; omega,
         List.nodup_cons.mpr ⟨by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.mk.injEq] at h; omega,
         List.nodup_cons.mpr ⟨by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.mk.injEq] at h; omega,
         List.nodup_cons.mpr ⟨by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.mk.injEq] at h; omega,
         List.nodup_cons.mpr ⟨by simp, by simp⟩⟩⟩⟩⟩⟩

private theorem fin6_lt_or_gt {i j : Fin 6} (hne : i ≠ j) : i < j ∨ j < i := by
  rcases i with ⟨a, _⟩
  rcases j with ⟨b, _⟩
  by_cases h : a < b
  · exact .inl h
  · right
    have hne' : a ≠ b := fun e => hne (by subst e; rfl)
    show b < a
    omega

private theorem fin6_ne_of_lt {i j : Fin 6} (h : i < j) : i ≠ j := by
  rcases i with ⟨a, _⟩
  rcases j with ⟨b, _⟩
  intro e
  have hv : a = b := congrArg Fin.val e
  have hlt : a < b := h
  omega

private theorem fin6_lt_trans {i j k : Fin 6} (h1 : i < j) (h2 : j < k) : i < k :=
  Nat.lt_trans h1 h2

private theorem sort3_fin6 {P : Fin 6 → Prop} {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (pi : P i) (pj : P j) (pk : P k) :
    ∃ a b c : Fin 6, a < b ∧ b < c ∧ P a ∧ P b ∧ P c := by
  have sort2 : ∃ u v : Fin 6, u < v ∧ u ≠ k ∧ v ≠ k ∧ P u ∧ P v := by
    rcases fin6_lt_or_gt hij with h | h
    · exact ⟨i, j, h, hik, hjk, pi, pj⟩
    · exact ⟨j, i, h, hjk, hik, pj, pi⟩
  obtain ⟨u, v, huv, huk, hvk, pu, pv⟩ := sort2
  rcases fin6_lt_or_gt huk with huw | hwu
  · rcases fin6_lt_or_gt hvk with hvw | hwv
    · exact ⟨u, v, k, huv, hvw, pu, pv, pk⟩
    · exact ⟨u, k, v, huw, hwv, pu, pk, pv⟩
  · exact ⟨k, u, v, hwu, huv, pk, pu, pv⟩

private theorem exists_min_by (f : Int → Nat) :
    ∀ (l : List Int), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, f m ≤ f x
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_cons_self, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hx]
      exact Nat.le_refl _⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_by f (b :: rest) (fun h => by cases h)
    by_cases h : f a ≤ f m
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · exact Nat.le_trans h (hmin x hx')
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hmin x hx'

/-! ### Classification of entries into `D = {C, Z_1, ..., Z_6}` -/

/-- A solo birth into target `t` using helper `h` over anchor pool `V`. -/
def SoloBirth (V : Int → Prop) (h t : Int) : Prop :=
  PosOdd h ∧ ¬ V h ∧ tbl.Present h ∧
  ∃ a b, SoloGate V h t a b ∧ tbl.time a < tbl.time t ∧ tbl.time b < tbl.time t

/-- A mixed birth into target `t` using both distinct helpers `e1, e2 ∉ A`. -/
def MixedBirth (t : Int) : Prop :=
  PosOdd tbl.e1 ∧ PosOdd tbl.e2 ∧
  ¬ spec.A tbl.e1 ∧ ¬ spec.A tbl.e2 ∧ tbl.e1 ≠ tbl.e2 ∧
  Gate tbl.e1 tbl.e2 t

private theorem classify_D {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P) {t : Int} (hd : spec.D t) :
    tbl.SoloBirth spec.A tbl.e1 t ∨ tbl.SoloBirth spec.A tbl.e2 t ∨ tbl.MixedBirth t := by
  have ht : tbl.Present t := tbl.cover t (.inr hd) (fun h => spec.D_not_S hd (h.symm ▸ spec.one_in_S))
  obtain ⟨a, b, ha, hb, hta, htb, hgate⟩ := tbl.birth t ht
  have hat : a ≠ t := fun e => by rw [e] at hta; omega
  have hbt : b ≠ t := fun e => by rw [e] at htb; omega
  have hnotAA : ¬ (spec.A a ∧ spec.A b) := fun ⟨haA, hbA⟩ =>
    tests.test1_D t hd a b haA hat hbA hbt hgate
  rcases tbl.avail_in_slots ha with haA | rfl | rfl
  · rcases tbl.avail_in_slots hb with hbA | rfl | rfl
    · exact (hnotAA ⟨haA, hbA⟩).elim
    · have hn1 : ¬ spec.A tbl.e1 := fun h => hnotAA ⟨haA, h⟩
      exact .inl ⟨tbl.posOdd_of_avail_not_A hb hn1, hn1, tbl.present_of_avail_not_A hb hn1,
        a, tbl.e1, ⟨hgate, .inr (.inr ⟨rfl, haA, hat⟩)⟩, hta, htb⟩
    · have hn2 : ¬ spec.A tbl.e2 := fun h => hnotAA ⟨haA, h⟩
      exact .inr (.inl ⟨tbl.posOdd_of_avail_not_A hb hn2, hn2, tbl.present_of_avail_not_A hb hn2,
        a, tbl.e2, ⟨hgate, .inr (.inr ⟨rfl, haA, hat⟩)⟩, hta, htb⟩)
  · rcases tbl.avail_in_slots hb with hbA | rfl | rfl
    · have hn1 : ¬ spec.A tbl.e1 := fun h => hnotAA ⟨h, hbA⟩
      exact .inl ⟨tbl.posOdd_of_avail_not_A ha hn1, hn1, tbl.present_of_avail_not_A ha hn1,
        tbl.e1, b, ⟨hgate, .inr (.inl ⟨rfl, hbA, hbt⟩)⟩, hta, htb⟩
    · have hn1 : ¬ spec.A tbl.e1 := fun h => hnotAA ⟨h, h⟩
      exact .inl ⟨tbl.posOdd_of_avail_not_A ha hn1, hn1, tbl.present_of_avail_not_A ha hn1,
        tbl.e1, tbl.e1, ⟨hgate, .inl ⟨rfl, rfl⟩⟩, hta, htb⟩
    · by_cases h1A : spec.A tbl.e1
      · have hn2 : ¬ spec.A tbl.e2 := fun h => hnotAA ⟨h1A, h⟩
        exact .inr (.inl ⟨tbl.posOdd_of_avail_not_A hb hn2, hn2, tbl.present_of_avail_not_A hb hn2,
          tbl.e1, tbl.e2, ⟨hgate, .inr (.inr ⟨rfl, h1A, hat⟩)⟩, hta, htb⟩)
      · by_cases h2A : spec.A tbl.e2
        · exact .inl ⟨tbl.posOdd_of_avail_not_A ha h1A, h1A, tbl.present_of_avail_not_A ha h1A,
            tbl.e1, tbl.e2, ⟨hgate, .inr (.inl ⟨rfl, h2A, hbt⟩)⟩, hta, htb⟩
        · by_cases h12 : tbl.e1 = tbl.e2
          · rw [← h12] at hgate htb
            exact .inl ⟨tbl.posOdd_of_avail_not_A ha h1A, h1A, tbl.present_of_avail_not_A ha h1A,
              tbl.e1, tbl.e1, ⟨hgate, .inl ⟨rfl, rfl⟩⟩, hta, htb⟩
          · exact .inr (.inr ⟨tbl.posOdd_of_avail_not_A ha h1A, tbl.posOdd_of_avail_not_A hb h2A,
              h1A, h2A, h12, hgate⟩)
  · rcases tbl.avail_in_slots hb with hbA | rfl | rfl
    · have hn2 : ¬ spec.A tbl.e2 := fun h => hnotAA ⟨h, hbA⟩
      exact .inr (.inl ⟨tbl.posOdd_of_avail_not_A ha hn2, hn2, tbl.present_of_avail_not_A ha hn2,
        tbl.e2, b, ⟨hgate, .inr (.inl ⟨rfl, hbA, hbt⟩)⟩, hta, htb⟩)
    · by_cases h2A : spec.A tbl.e2
      · have hn1 : ¬ spec.A tbl.e1 := fun h => hnotAA ⟨h2A, h⟩
        exact .inl ⟨tbl.posOdd_of_avail_not_A hb hn1, hn1, tbl.present_of_avail_not_A hb hn1,
          tbl.e2, tbl.e1, ⟨hgate, .inr (.inr ⟨rfl, h2A, hat⟩)⟩, hta, htb⟩
      · by_cases h1A : spec.A tbl.e1
        · exact .inr (.inl ⟨tbl.posOdd_of_avail_not_A ha h2A, h2A, tbl.present_of_avail_not_A ha h2A,
            tbl.e2, tbl.e1, ⟨hgate, .inr (.inl ⟨rfl, h1A, hbt⟩)⟩, hta, htb⟩)
        · by_cases h12 : tbl.e1 = tbl.e2
          · rw [h12] at hgate htb
            exact .inr (.inl ⟨tbl.posOdd_of_avail_not_A ha h2A, h2A, tbl.present_of_avail_not_A ha h2A,
              tbl.e2, tbl.e2, ⟨hgate, .inl ⟨rfl, rfl⟩⟩, hta, htb⟩)
          · exact .inr (.inr ⟨tbl.posOdd_of_avail_not_A hb h1A, tbl.posOdd_of_avail_not_A ha h2A,
              h1A, h2A, h12, hgate.swap⟩)
    · have hn2 : ¬ spec.A tbl.e2 := fun h => hnotAA ⟨h, h⟩
      exact .inr (.inl ⟨tbl.posOdd_of_avail_not_A ha hn2, hn2, tbl.present_of_avail_not_A ha hn2,
        tbl.e2, tbl.e2, ⟨hgate, .inl ⟨rfl, rfl⟩⟩, hta, htb⟩)

private theorem solo_pair_P {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P) {V : Int → Prop} {h t u : Int}
    (hne : t ≠ u) (ht : tbl.SoloBirth V h t) (hu : tbl.SoloBirth V h u) :
    P t u V h := by
  rcases ht with ⟨hp, hn, _, a1, b1, hs1, ha1, hb1⟩
  rcases hu with ⟨_, _, _, a2, b2, hs2, ha2, hb2⟩
  exact tests.P_superset t u V h (CompatPair.of_time hp hne hn hs1 hs2 ha1 hb1 ha2 hb2)

private theorem three_solo_forces_J {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P) {h : Int} {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : tbl.SoloBirth spec.A h (spec.Z i))
    (hj : tbl.SoloBirth spec.A h (spec.Z j))
    (hk : tbl.SoloBirth spec.A h (spec.Z k)) :
    tbl.Present spec.J := by
  obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ :=
    sort3_fin6 (P:=fun v=>tbl.SoloBirth spec.A h (spec.Z v)) hij hik hjk hi hj hk
  have hac : a < c := fin6_lt_trans hab hbc
  have hZab : spec.Z a ≠ spec.Z b := fun e => fin6_ne_of_lt hab (spec.Z_inj a b e)
  have hZac : spec.Z a ≠ spec.Z c := fun e => fin6_ne_of_lt hac (spec.Z_inj a c e)
  have hZbc : spec.Z b ≠ spec.Z c := fun e => fin6_ne_of_lt hbc (spec.Z_inj b c e)
  have p1 := tbl.solo_pair_P tests hZab ha hb
  have p2 := tbl.solo_pair_P tests hZac ha hc
  have p3 := tbl.solo_pair_P tests hZbc hb hc
  have hJ : h = spec.J := tests.test3_ZZZ a b c h hab hbc p1 p2 p3
  exact hJ ▸ ha.2.2.1

private theorem no_three_mixed_Z {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P) :
    ¬ HasAtLeast (fun i : Fin 6 => tbl.MixedBirth (spec.Z i)) 3 allFin6 := by
  intro h3
  obtain ⟨i, _, j, _, k, _, hij, hik, hjk, mi, mj, mk⟩ := h3.extract3 allFin6_nodup
  rcases mi with ⟨hp1, hp2, hn1, hn2, hne, gi⟩
  exact tests.test2 tbl.e1 tbl.e2 hp1 hp2 hn1 hn2 hne
    (spec.Z i) (spec.Z j) (spec.Z k)
    (spec.Z_in_D i) (spec.Z_in_D j) (spec.Z_in_D k)
    (fun e => hij (spec.Z_inj i j e))
    (fun e => hik (spec.Z_inj i k e))
    (fun e => hjk (spec.Z_inj j k e))
    gi mj.2.2.2.2.2 mk.2.2.2.2.2

private theorem no_two_mixed_Z_of_mixed_C {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P) (mC : tbl.MixedBirth spec.C) :
    ¬ HasAtLeast (fun i : Fin 6 => tbl.MixedBirth (spec.Z i)) 2 allFin6 := by
  intro h2
  obtain ⟨i, _, j, _, hij, mi, mj⟩ := h2.extract2 allFin6_nodup
  rcases mC with ⟨hp1, hp2, hn1, hn2, hne, gC⟩
  exact tests.test2 tbl.e1 tbl.e2 hp1 hp2 hn1 hn2 hne
    spec.C (spec.Z i) (spec.Z j)
    spec.C_in_D (spec.Z_in_D i) (spec.Z_in_D j)
    (spec.Z_ne_C i).symm
    (spec.Z_ne_C j).symm
    (fun e => hij (spec.Z_inj i j e))
    gC mi.2.2.2.2.2 mj.2.2.2.2.2

private theorem solo_C_no_same_Z {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P) {h : Int} (hnoJ : ¬ tbl.Present spec.J)
    (hC : tbl.SoloBirth spec.A h spec.C) (i : Fin 6)
    (hZ : tbl.SoloBirth spec.A h (spec.Z i)) : False := by
  have hneJ : h ≠ spec.J := fun e => hnoJ (e ▸ hC.2.2.1)
  have hnA' : ¬ spec.A' h := spec.not_A'_of_not_A_ne_J hC.2.1 hneJ
  rcases hC with ⟨hp, hn, _, a1, b1, hs1, ha1, hb1⟩
  rcases hZ with ⟨_, _, _, a2, b2, hs2, ha2, hb2⟩
  have hcA : CompatPair spec.A spec.C (spec.Z i) h :=
    CompatPair.of_time hp (spec.Z_ne_C i).symm hn hs1 hs2 ha1 hb1 ha2 hb2
  have hcA' : CompatPair spec.A' spec.C (spec.Z i) h :=
    hcA.mono (fun _ => spec.A_sub_A') hnA'
  exact tests.test3_CZ i h (tests.P_superset spec.C (spec.Z i) spec.A' h hcA')

/-- Step 1 of Milestone 1: `J` must be present in every birth table using at most two extra slots. -/
theorem present_J {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P) : tbl.Present spec.J := by
  apply Classical.byContradiction
  intro hnoJ
  rcases tbl.classify_D tests spec.C_in_D with hC1 | hC2 | hCm
  · have hcov : ∀ i ∈ allFin6,
        tbl.MixedBirth (spec.Z i) ∨ tbl.SoloBirth spec.A tbl.e2 (spec.Z i) := by
      intro i _
      rcases tbl.classify_D tests (spec.Z_in_D i) with h1 | h2 | hm
      · exact (tbl.solo_C_no_same_Z tests hnoJ hC1 i h1).elim
      · exact .inr h2
      · exact .inl hm
    obtain ⟨m, n, hmn, hm, hn⟩ := partition2 allFin6 hcov
    rw [allFin6_length] at hmn
    have hmle : m ≤ 2 := by
      by_cases h3 : 3 ≤ m
      · exact (tbl.no_three_mixed_Z tests (hm.mono h3)).elim
      · omega
    have hn3 : 3 ≤ n := by omega
    obtain ⟨i, _, j, _, k, _, hij, hik, hjk, si, sj, sk⟩ := (hn.mono hn3).extract3 allFin6_nodup
    exact hnoJ (tbl.three_solo_forces_J tests hij hik hjk si sj sk)
  · have hcov : ∀ i ∈ allFin6,
        tbl.MixedBirth (spec.Z i) ∨ tbl.SoloBirth spec.A tbl.e1 (spec.Z i) := by
      intro i _
      rcases tbl.classify_D tests (spec.Z_in_D i) with h1 | h2 | hm
      · exact .inr h1
      · exact (tbl.solo_C_no_same_Z tests hnoJ hC2 i h2).elim
      · exact .inl hm
    obtain ⟨m, n, hmn, hm, hn⟩ := partition2 allFin6 hcov
    rw [allFin6_length] at hmn
    have hmle : m ≤ 2 := by
      by_cases h3 : 3 ≤ m
      · exact (tbl.no_three_mixed_Z tests (hm.mono h3)).elim
      · omega
    have hn3 : 3 ≤ n := by omega
    obtain ⟨i, _, j, _, k, _, hij, hik, hjk, si, sj, sk⟩ := (hn.mono hn3).extract3 allFin6_nodup
    exact hnoJ (tbl.three_solo_forces_J tests hij hik hjk si sj sk)
  · have hcov : ∀ i ∈ allFin6,
        tbl.MixedBirth (spec.Z i) ∨
        tbl.SoloBirth spec.A tbl.e1 (spec.Z i) ∨
        tbl.SoloBirth spec.A tbl.e2 (spec.Z i) := by
      intro i _
      rcases tbl.classify_D tests (spec.Z_in_D i) with h1 | h2 | hm
      · exact .inr (.inl h1)
      · exact .inr (.inr h2)
      · exact .inl hm
    obtain ⟨k, m, n, hkmn, hk, hm, hn⟩ := partition3 allFin6 hcov
    rw [allFin6_length] at hkmn
    have hkle : k ≤ 1 := by
      by_cases h2 : 2 ≤ k
      · exact (tbl.no_two_mixed_Z_of_mixed_C tests hCm (hk.mono h2)).elim
      · omega
    by_cases hm3 : 3 ≤ m
    · obtain ⟨i, _, j, _, l, _, hij, hil, hjl, si, sj, sl⟩ :=
        (hm.mono hm3).extract3 allFin6_nodup
      exact hnoJ (tbl.three_solo_forces_J tests hij hil hjl si sj sl)
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨i, _, j, _, l, _, hij, hil, hjl, si, sj, sl⟩ :=
        (hn.mono hn3).extract3 allFin6_nodup
      exact hnoJ (tbl.three_solo_forces_J tests hij hil hjl si sj sl)

/-! ### Step 2: once `J` occupies one slot, the remaining slot is forced to be `H` -/

/-- Outcome bundle for Milestone 1: both `J` and `H` are present, occupy the two
    extra slots, and satisfy the induced birth-order and solo-entry properties. -/
structure ForcedOrder (spec : SevenSpec) (tbl : BirthTable spec) : Prop where
  present_J : tbl.Present spec.J
  present_H : tbl.Present spec.H
  slots_eq : (tbl.e1 = spec.J ∧ tbl.e2 = spec.H) ∨ (tbl.e1 = spec.H ∧ tbl.e2 = spec.J)
  time_H_lt_C : tbl.time spec.H < tbl.time spec.C
  time_H_lt_J : tbl.time spec.H < tbl.time spec.J
  time_J_le_Z : ∀ i : Fin 6, tbl.time spec.J ≤ tbl.time (spec.Z i)
  solo_C : tbl.SoloBirth spec.A' spec.H spec.C
  solo_J : tbl.SoloBirth spec.A' spec.H spec.J
  H_from_S : ∃ a b, spec.S a ∧ spec.S b ∧ Gate a b spec.H

private theorem force_other_slot {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P) (hJ : tbl.Present spec.J)
    {h : Int} (hcover : ∀ x, tbl.Avail x → spec.A' x ∨ x = h) :
    h = spec.H ∧
    tbl.Present spec.H ∧
    tbl.time spec.H < tbl.time spec.C ∧
    tbl.time spec.H < tbl.time spec.J ∧
    (∀ i : Fin 6, tbl.time spec.J ≤ tbl.time (spec.Z i)) ∧
    tbl.SoloBirth spec.A' spec.H spec.C ∧
    tbl.SoloBirth spec.A' spec.H spec.J ∧
    (∃ a b, spec.S a ∧ spec.S b ∧ Gate a b spec.H) := by
  -- First, `C` cannot be formed from `A' \ {C}`, so `C` must use `h` and `h ∉ A'`.
  obtain ⟨aC, bC, haC, hbC, htaC, htbC, hgC⟩ := tbl.birth spec.C tbl.present_C
  have haC_ne : aC ≠ spec.C := fun e => by rw [e] at htaC; omega
  have hbC_ne : bC ≠ spec.C := fun e => by rw [e] at htbC; omega
  have hnotA'C : ¬ (spec.A' aC ∧ spec.A' bC) := fun ⟨h1, h2⟩ =>
    tests.test1_C aC bC h1 haC_ne h2 hbC_ne hgC
  have hsoloC : tbl.SoloBirth spec.A' h spec.C := by
    rcases hcover aC haC with ha' | ea
    · rcases hcover bC hbC with hb' | eb
      · exact (hnotA'C ⟨ha', hb'⟩).elim
      · subst bC
        have hnA' : ¬ spec.A' h := fun hh => hnotA'C ⟨ha', hh⟩
        have hnA : ¬ spec.A h := fun hh => hnA' (.inl hh)
        exact ⟨tbl.posOdd_of_avail_not_A hbC hnA, hnA', tbl.present_of_avail_not_A hbC hnA,
          aC, h, ⟨hgC, .inr (.inr ⟨rfl, ha', haC_ne⟩)⟩, htaC, htbC⟩
    · subst aC
      rcases hcover bC hbC with hb' | eb
      · have hnA' : ¬ spec.A' h := fun hh => hnotA'C ⟨hh, hb'⟩
        have hnA : ¬ spec.A h := fun hh => hnA' (.inl hh)
        exact ⟨tbl.posOdd_of_avail_not_A haC hnA, hnA', tbl.present_of_avail_not_A haC hnA,
          h, bC, ⟨hgC, .inr (.inl ⟨rfl, hb', hbC_ne⟩)⟩, htaC, htbC⟩
      · subst bC
        have hnA' : ¬ spec.A' h := fun hh => hnotA'C ⟨hh, hh⟩
        have hnA : ¬ spec.A h := fun hh => hnA' (.inl hh)
        exact ⟨tbl.posOdd_of_avail_not_A haC hnA, hnA', tbl.present_of_avail_not_A haC hnA,
          h, h, ⟨hgC, .inl ⟨rfl, rfl⟩⟩, htaC, htbC⟩
  have hhp : PosOdd h := hsoloC.1
  have hnA' : ¬ spec.A' h := hsoloC.2.1
  have hph : tbl.Present h := hsoloC.2.2.1
  have ht_h_C : tbl.time h < tbl.time spec.C := by
    rcases hsoloC.2.2.2 with ⟨a1, b1, hs1, ha1, hb1⟩
    rcases hs1.uses_helper with rfl | rfl
    · exact ha1
    · exact hb1
  -- Consider the earliest element `m` among `E = [J, Z 0, ..., Z 5]`.
  let E : List Int := spec.J :: allFin6.map spec.Z
  have hE_ne : E ≠ [] := by simp [E]
  obtain ⟨m, hmE, hmin⟩ := exists_min_by tbl.time E hE_ne
  have hZ_in_E : ∀ i : Fin 6, spec.Z i ∈ E := by
    intro i
    apply List.mem_cons_of_mem
    have hi : i ∈ allFin6 := by
      rcases i with ⟨n, hn⟩
      match n, hn with
      | 0, _ => simp [allFin6]
      | 1, _ => simp [allFin6]
      | 2, _ => simp [allFin6]
      | 3, _ => simp [allFin6]
      | 4, _ => simp [allFin6]
      | 5, _ => simp [allFin6]
      | _ + 6, hn => omega
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  have hm_cases : m = spec.J ∨ ∃ i : Fin 6, m = spec.Z i := by
    rcases List.mem_cons.mp hmE with rfl | hmZ
    · exact .inl rfl
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp hmZ
      exact .inr ⟨i, hi.symm⟩
  have hm_pres : tbl.Present m := by
    rcases hm_cases with rfl | ⟨i, rfl⟩
    · exact hJ
    · exact tbl.present_Z i
  obtain ⟨am, bm, ham, hbm, htam, htbm, hgm⟩ := tbl.birth m hm_pres
  -- Neither parent of `m` can lie in `E` because `m` minimizes `time` on `E`.
  have in_SC_of_lt : ∀ x, tbl.Avail x → tbl.time x < tbl.time m →
      (spec.S x ∨ x = spec.C) ∨ x = h := by
    intro x hx htx
    rcases hcover x hx with hxA' | rfl
    · left
      rcases hxA' with (hxS | hxC | ⟨i, rfl⟩) | rfl
      · exact .inl hxS
      · exact .inr hxC
      · have hle := hmin (spec.Z i) (hZ_in_E i)
        omega
      · have hle := hmin spec.J List.mem_cons_self
        omega
    · exact .inr rfl
  -- Both parents of `m` cannot lie in `S ∪ {C}` (by `test1_J` or `test1_D`).
  have hnotSC : ¬ ((spec.S am ∨ am = spec.C) ∧ (spec.S bm ∨ bm = spec.C)) := by
    rintro ⟨haSC, hbSC⟩
    rcases hm_cases with rfl | ⟨i, rfl⟩
    · exact tests.test1_J am bm haSC hbSC hgm
    · have haA : spec.A am := by
        rcases haSC with hS | rfl
        · exact .inl hS
        · exact spec.C_in_A
      have hbA : spec.A bm := by
        rcases hbSC with hS | rfl
        · exact .inl hS
        · exact spec.C_in_A
      have ha_ne : am ≠ spec.Z i := fun e => by rw [e] at htam; omega
      have hb_ne : bm ≠ spec.Z i := fun e => by rw [e] at htbm; omega
      exact tests.test1_D (spec.Z i) (spec.Z_in_D i) am bm haA ha_ne hbA hb_ne hgm
  have SC_sub_A' : ∀ x, (spec.S x ∨ x = spec.C) → spec.A' x := by
    intro x hx
    rcases hx with hS | rfl
    · exact .inl (.inl hS)
    · exact .inl spec.C_in_A
  have ham_ne : am ≠ m := fun e => by rw [e] at htam; omega
  have hbm_ne : bm ≠ m := fun e => by rw [e] at htbm; omega
  have hsolo_m : tbl.SoloBirth spec.A' h m := by
    rcases in_SC_of_lt am ham htam with haSC | ea
    · rcases in_SC_of_lt bm hbm htbm with hbSC | eb
      · exact (hnotSC ⟨haSC, hbSC⟩).elim
      · subst bm
        exact ⟨hhp, hnA', hph, am, h,
          ⟨hgm, .inr (.inr ⟨rfl, SC_sub_A' am haSC, ham_ne⟩)⟩, htam, htbm⟩
    · subst am
      rcases in_SC_of_lt bm hbm htbm with hbSC | eb
      · exact ⟨hhp, hnA', hph, h, bm,
          ⟨hgm, .inr (.inl ⟨rfl, SC_sub_A' bm hbSC, hbm_ne⟩)⟩, htam, htbm⟩
      · subst bm
        exact ⟨hhp, hnA', hph, h, h, ⟨hgm, .inl ⟨rfl, rfl⟩⟩, htam, htbm⟩
  -- `m` cannot be any `Z i`, since `C` and `Z i` would give `P C (Z i) A' h`.
  have hm_eq_J : m = spec.J := by
    rcases hm_cases with rfl | ⟨i, rfl⟩
    · rfl
    · have hpCZ := tbl.solo_pair_P tests (spec.Z_ne_C i).symm hsoloC hsolo_m
      exact (tests.test3_CZ i h hpCZ).elim
  subst hm_eq_J
  have ht_h_J : tbl.time h < tbl.time spec.J := by
    rcases hsolo_m.2.2.2 with ⟨a1, b1, hs1, ha1, hb1⟩
    rcases hs1.uses_helper with rfl | rfl
    · exact ha1
    · exact hb1
  have ht_J_Z : ∀ i : Fin 6, tbl.time spec.J ≤ tbl.time (spec.Z i) := fun i =>
    hmin (spec.Z i) (hZ_in_E i)
  -- Since `time h` is strictly less than `time C`, `time J`, and every `time (Z i)`,
  -- both parents of `h` must lie in `S`.
  obtain ⟨ah, bh, hah, hbh, htah, htbh, hgh⟩ := tbl.birth h hph
  have parent_in_S : ∀ x, tbl.Avail x → tbl.time x < tbl.time h → spec.S x := by
    intro x hx htx
    rcases hcover x hx with ((hxS | rfl | ⟨i, rfl⟩) | rfl) | rfl
    · exact hxS
    · omega
    · have := ht_J_Z i
      omega
    · omega
    · omega
  have hS_parents : ∃ a b, spec.S a ∧ spec.S b ∧ Gate a b h :=
    ⟨ah, bh, parent_in_S ah hah htah, parent_in_S bh hbh htbh, hgh⟩
  have hpCJ : P spec.C spec.J spec.A' h :=
    tbl.solo_pair_P tests spec.J_ne_C.symm hsoloC hsolo_m
  have hh_eq_H : h = spec.H := tests.test4 h hpCJ hS_parents
  subst hh_eq_H
  exact ⟨rfl, hph, ht_h_C, ht_h_J, ht_J_Z, hsoloC, hsolo_m, hS_parents⟩

/-- Milestone 1 main theorem: in any abstract timestamped birth table covering
    `A \ {1}` with at most two extra slots, the four local tests force both `J`
    and `H` to appear as the two extra slots, together with the induced birth order. -/
theorem forces_HJ {P : Int → Int → (Int → Prop) → Int → Prop}
    (tests : SufficientTests spec P) : ForcedOrder spec tbl := by
  have hJ : tbl.Present spec.J := tbl.present_J tests
  have hJ_slot : spec.J = tbl.e1 ∨ spec.J = tbl.e2 := by
    rcases tbl.in_slots spec.J hJ with hA | h1 | h2
    · exact (spec.J_not_A hA).elim
    · exact .inl h1
    · exact .inr h2
  rcases hJ_slot with hJ1 | hJ2
  · have hcov : ∀ x, tbl.Avail x → spec.A' x ∨ x = tbl.e2 := by
      intro x hx
      rcases tbl.avail_in_slots hx with hA | rfl | rfl
      · exact .inl (.inl hA)
      · exact .inl (.inr hJ1.symm)
      · exact .inr rfl
    obtain ⟨he2, hH, htHC, htHJ, htJZ, hsC, hsJ, hHS⟩ :=
      tbl.force_other_slot tests hJ hcov
    exact ⟨hJ, hH, .inl ⟨hJ1.symm, he2⟩, htHC, htHJ, htJZ, hsC, hsJ, hHS⟩
  · have hcov : ∀ x, tbl.Avail x → spec.A' x ∨ x = tbl.e1 := by
      intro x hx
      rcases tbl.avail_in_slots hx with hA | rfl | rfl
      · exact .inl (.inl hA)
      · exact .inr rfl
      · exact .inl (.inr hJ2.symm)
    obtain ⟨he1, hH, htHC, htHJ, htJZ, hsC, hsJ, hHS⟩ :=
      tbl.force_other_slot tests hJ hcov
    exact ⟨hJ, hH, .inr ⟨he1, hJ2.symm⟩, htHC, htHJ, htJZ, hsC, hsJ, hHS⟩

end BirthTable

end ReverseSeven
