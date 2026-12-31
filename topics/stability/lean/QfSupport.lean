import Std

/-!
第 4 节的有限支撑引理。父支撑已经按乘子平移，列表顺序没有意义。
收费列表只含由两个父分量共同贡献的非零新分量。支撑相等用逐点双向成员关系表示。
这里只证明局部命题，时序、分量分解、数值实现和末支的 Laurent 代数需另证。
-/

namespace QfSupport

universe u v
variable {G : Type u} {K : Type v}

def Same (A B : List G) : Prop := ∀ x, x ∈ A ↔ x ∈ B

theorem sameSizeReverse {A B : List G} (ha : A.Nodup) (ab : A ⊆ B)
    (hb : B.length ≤ A.length) : B ⊆ A := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have hc := List.nodup_cons.mpr (And.intro hn ha)
  have hs : (x :: A) ⊆ B := by
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · exact h.symm ▸ hx
    · exact ab h
  have h := hc.length_le_of_subset hs
  simp only [List.length_cons] at h
  omega

private theorem shorten {A : List G} (hn : ¬ A.Nodup) :
    ∃ B, B.length < A.length ∧ A ⊆ B := by
  induction A with
  | nil => simp at hn
  | cons x xs ih =>
    by_cases hh : x ∈ xs
    · refine ⟨xs, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact h.symm ▸ hh
      · exact h
    · obtain ⟨ys, hl, hs⟩ := ih (fun h => hn (List.nodup_cons.mpr ⟨hh, h⟩))
      refine ⟨x :: ys, by simpa using hl, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons.mpr (.inr (hs h))

theorem sameSizeNodup {A B : List G} (ha : A.Nodup) (ab : A ⊆ B)
    (hb : B.length ≤ A.length) : B.Nodup := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨C, hc, bc⟩ := shorten hn
  have h := ha.length_le_of_subset (List.Subset.trans ab bc)
  omega

/-- 若输出和收费各自没有重复，两个父支撑提供的槽数限制总开支。 -/
structure Merge (L R out paid : List G) : Prop where
  outND : out.Nodup
  paidND : paid.Nodup
  source : out ⊆ L ++ R
  fromBoth : ∀ {x}, x ∈ paid → x ∈ out ∧ x ∈ L ∧ x ∈ R

namespace Merge

variable {L R out paid : List G}

theorem costLeft (m : Merge L R out paid) : paid.length ≤ L.length :=
  m.paidND.length_le_of_subset (fun _ h => (m.fromBoth h).2.1)

theorem costRight (m : Merge L R out paid) : paid.length ≤ R.length :=
  m.paidND.length_le_of_subset (fun _ h => (m.fromBoth h).2.2)

private def tag (f : G → Bool) (A : List G) : List (G × Bool) :=
  A.map (fun a => (a, f a))

private theorem tagMem {f : G → Bool} {A : List G} {x : G} {b : Bool} :
    (x, b) ∈ tag f A ↔ x ∈ A ∧ f x = b := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    have hax : a = x := congrArg Prod.fst he
    subst a
    exact ⟨ha, congrArg Prod.snd he⟩
  · rintro ⟨ha, rfl⟩
    exact List.mem_map.mpr ⟨x, ha, rfl⟩

private theorem tagND {A : List G} (f : G → Bool) (ha : A.Nodup) :
    (tag f A).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun h heq => h (congrArg Prod.fst heq)) ha

variable [DecidableEq G]

private def chosen (L : List G) (x : G) := decide (x ∈ L)

private def used (L out paid : List G) :=
  tag (chosen L) out ++ tag (fun _ => false) paid

private def slots (L R : List G) :=
  tag (fun _ => true) L ++ tag (fun _ => false) R

private theorem usedND (m : Merge L R out paid) : (used L out paid).Nodup := by
  refine List.nodup_append.mpr ⟨tagND _ m.outND, tagND _ m.paidND, ?_⟩
  rintro ⟨x, b⟩ hx _ hy rfl
  have h1 := (tagMem.mp hx).2
  have h2 := tagMem.mp hy
  have hl := (m.fromBoth h2.1).2.1
  simp [chosen, hl] at h1
  exact Bool.false_ne_true (h2.2.trans h1)

private theorem usedSub (m : Merge L R out paid) : used L out paid ⊆ slots L R := by
  rintro ⟨x, b⟩ hx
  apply List.mem_append.mpr
  rcases List.mem_append.mp hx with ho | hp
  · obtain ⟨h, rfl⟩ := tagMem.mp ho
    by_cases hl : x ∈ L
    · exact .inl (tagMem.mpr ⟨hl, by simp [chosen, hl]⟩)
    · have hr := (List.mem_append.mp (m.source h)).resolve_left hl
      exact .inr (tagMem.mpr ⟨hr, by simp [chosen, hl]⟩)
  · obtain ⟨h, rfl⟩ := tagMem.mp hp
    exact .inr (tagMem.mpr ⟨(m.fromBoth h).2.2, rfl⟩)

theorem cost (m : Merge L R out paid) :
    out.length + paid.length ≤ L.length + R.length := by
  simpa [used, slots, tag] using (usedND m).length_le_of_subset (usedSub m)

theorem saturated (m : Merge L R out paid)
    (h : L.length + R.length ≤ out.length + paid.length) :
    Same out (L ++ R) ∧ (∀ x, x ∈ paid ↔ x ∈ L ∧ x ∈ R) := by
  have back : slots L R ⊆ used L out paid :=
    sameSizeReverse (usedND m) (usedSub m) (by simpa [used, slots, tag] using h)
  have left {x : G} (hx : x ∈ L) : (x, true) ∈ used L out paid :=
    back (List.mem_append.mpr (.inl (tagMem.mpr ⟨hx, rfl⟩)))
  have right {x : G} (hx : x ∈ R) : (x, false) ∈ used L out paid :=
    back (List.mem_append.mpr (.inr (tagMem.mpr ⟨hx, rfl⟩)))
  have covered {x : G} {b : Bool} (hx : (x, b) ∈ used L out paid) : x ∈ out := by
    rcases List.mem_append.mp hx with ha | hb
    · exact (tagMem.mp ha).1
    · exact (m.fromBoth (tagMem.mp hb).1).1
  refine ⟨fun x => ⟨fun hx => m.source hx, ?_⟩, fun x => ⟨fun hx => (m.fromBoth hx).2, ?_⟩⟩
  · intro hx
    exact (List.mem_append.mp hx).elim (fun h1 => covered (left h1)) (fun h2 => covered (right h2))
  · rintro ⟨hl, hr⟩
    rcases List.mem_append.mp (right hr) with ho | hp
    · have bad := (tagMem.mp ho).2
      simp [chosen, hl] at bad
    · exact (tagMem.mp hp).1

end Merge

#print axioms Merge.cost
#print axioms Merge.saturated


/-- 最大开支迫使第三点的两输入、输出和收费支撑逐点相同。 -/
theorem thirdFull {L R out paid : List G} {s : Nat}
    (m : Merge L R out paid) (hl : L.length ≤ s) (hr : R.length ≤ s)
    (q : s ≤ paid.length) :
    L.length = s ∧ R.length = s ∧ out.length = s ∧ paid.length = s ∧
    Same paid L ∧ Same paid R ∧ Same paid out := by
  have pL : paid ⊆ L := fun _ hx => (m.fromBoth hx).2.1
  have pR : paid ⊆ R := fun _ hx => (m.fromBoth hx).2.2
  have pC : paid ⊆ out := fun _ hx => (m.fromBoth hx).1
  have Lp := sameSizeReverse m.paidND pL (Nat.le_trans hl q)
  have Rp := sameSizeReverse m.paidND pR (Nat.le_trans hr q)
  have Cp : out ⊆ paid := by
    intro x hx
    exact (List.mem_append.mp (m.source hx)).elim (fun h => Lp h) (fun h => Rp h)
  have lp := m.costLeft
  have rp := m.costRight
  have pc := m.paidND.length_le_of_subset pC
  have cp := m.outND.length_le_of_subset Cp
  exact ⟨by omega, by omega, by omega, by omega,
    fun _ => ⟨fun h => pL h, fun h => Lp h⟩,
    fun _ => ⟨fun h => pR h, fun h => Rp h⟩,
    fun _ => ⟨fun h => pC h, fun h => Cp h⟩⟩

/-- 目标数 n、目标收费 t、末混合点收费 v。严格超支时恰超一门，第二、三点均满额。 -/
theorem onlyOverrun [DecidableEq G] {a b N p c d O q : List G} {n t v : Nat}
    (mN : Merge a b N p) (ha : a.length ≤ 2) (hb : b.length ≤ 2)
    (mO : Merge c d O q) (hc : c.length ≤ N.length) (hd : d.length ≤ N.length)
    (hv : v ≤ 1) (ht : t ≤ n) (over : n + 4 < t + p.length + q.length + v) :
    t + p.length + q.length + v = n + 5 ∧ t = n ∧ v = 1 ∧
    a.length = 2 ∧ b.length = 2 ∧ N.length + p.length = 4 ∧
    Same N (a ++ b) ∧ (∀ x, x ∈ p ↔ x ∈ a ∧ x ∈ b) ∧
    c.length = N.length ∧ d.length = N.length ∧
    O.length = N.length ∧ q.length = N.length ∧
    Same q c ∧ Same q d ∧ Same q O := by
  have h1 := mN.cost
  have h2 := mO.costLeft
  have h3 := mO.costRight
  have h4 := mN.saturated (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    h4.1, h4.2, thirdFull mO hc hd (by omega)⟩

/-- O 的新类在投影图中的实用边只余 V 的至多两个输入和直接退出的至多一个输入。
    这里将实用边限制作为假设，不能把原式中相消的项当成实用边。 -/
theorem useBound {C V E : List K} (nd : C.Nodup) (uses : C ⊆ V ++ E)
    (hv : V.length ≤ 2) (he : E.length ≤ 1) :
    C.length ≤ 3 ∧ (C.length = 3 →
      V.length = 2 ∧ E.length = 1 ∧ (V ++ E).Nodup ∧ Same C (V ++ E)) := by
  have hb := nd.length_le_of_subset uses
  rw [List.length_append] at hb
  refine ⟨by omega, ?_⟩
  intro full
  have hlen : (V ++ E).length ≤ C.length := by rw [List.length_append]; omega
  have rev := sameSizeReverse nd uses hlen
  exact ⟨by omega, by omega, sameSizeNodup nd uses hlen,
    fun _ => ⟨fun h => uses h, fun h => rev h⟩⟩

theorem twoNoExitUses {C V : List K} (nd : C.Nodup) (uses : C ⊆ V)
    (hc : C.length = 2) (hv : V.length ≤ 2) :
    V.length = 2 ∧ V.Nodup ∧ Same C V := by
  have hb := nd.length_le_of_subset uses
  have rev := sameSizeReverse nd uses (by omega)
  exact ⟨by omega, sameSizeNodup nd uses (by omega), fun _ => ⟨fun h => uses h, fun h => rev h⟩⟩

theorem anotherMember {C : List K} (nd : C.Nodup) (hc : 2 ≤ C.length) (z : K) :
    ∃ x, x ∈ C ∧ x ≠ z := by
  apply Classical.byContradiction
  intro hn
  have hs : C ⊆ [z] := by
    intro x hx
    by_cases h : x = z
    · simp [h]
    · exact False.elim (hn ⟨x, hx, h⟩)
  have h := nd.length_le_of_subset hs
  simp at h
  omega

theorem twoWithExitUses {C V : List K} {z : K} (nd : C.Nodup)
    (uses : C ⊆ V ++ [z]) (hc : 2 ≤ C.length) :
    ∃ x, x ∈ C ∧ x ∈ V ∧ x ≠ z := by
  obtain ⟨x, hx, hn⟩ := anotherMember nd hc z
  exact ⟨x, hx, (List.mem_append.mp (uses hx)).resolve_right (by simp [hn]), hn⟩

#print axioms thirdFull
#print axioms onlyOverrun
#print axioms useBound
#print axioms twoNoExitUses
#print axioms twoWithExitUses



/-- 每个非空有限类都有权重最小者。 -/
private theorem minInList (L : List G) (P : G → Prop) (rank : G → Int)
    (ex : ∃ x, x ∈ L ∧ P x) :
    ∃ y, y ∈ L ∧ P y ∧ ∀ z, z ∈ L → P z → rank y ≤ rank z := by
  induction L with
  | nil => simp at ex
  | cons a L ih =>
    by_cases other : ∃ x, x ∈ L ∧ P x
    · obtain ⟨y, hy, py, least⟩ := ih other
      by_cases first : P a ∧ rank a < rank y
      · refine ⟨a, by simp, first.1, ?_⟩
        intro z hz pz
        rcases List.mem_cons.mp hz with he | ht
        · exact he ▸ Int.le_refl _
        · exact Int.le_trans (Int.le_of_lt first.2) (least z ht pz)
      · refine ⟨y, List.mem_cons.mpr (.inr hy), py, ?_⟩
        intro z hz pz
        rcases List.mem_cons.mp hz with he | ht
        · subst z
          have h : ¬ rank a < rank y := fun h => first ⟨pz, h⟩
          omega
        · exact least z ht pz
    · have only : ∀ z, z ∈ a :: L → P z → z = a := by
        intro z hz pz
        exact (List.mem_cons.mp hz).resolve_right (fun ht => other ⟨z, ht, pz⟩)
      obtain ⟨x, hx, px⟩ := ex
      have xe := only x hx px
      subst x
      refine ⟨a, by simp, px, ?_⟩
      intro z hz pz
      exact (only z hz pz) ▸ Int.le_refl _

/-- 第 3 节的重复退出。q 为输出级，v 为分量类，m 为清除公共分母后的最小幂次。
    输出级外的消去使同类前驱的幂次相差固定 b。b=0 时非零标量不改变支撑，另行排除。 -/
theorem repeatedSingleClass {L : List G} {q : G} {v : G → K} {b : Int}
    (m : G → Int) (hb : b ≠ 0)
    (step : ∀ x, x ∈ L → x ≠ q → ∃ y, y ∈ L ∧ v y = v x ∧ m x = m y + b) :
    ∀ x, x ∈ L → q ∈ L ∧ v x = v q := by
  let rank : G → Int := fun x => if 0 < b then m x else -m x
  intro x hx
  obtain ⟨z, hz, hzx, least⟩ :=
    minInList L (fun y => v y = v x) rank ⟨x, hx, rfl⟩
  by_cases hq : z = q
  · subst z
    exact ⟨hz, hzx.symm⟩
  · obtain ⟨y, hy, hyz, he⟩ := step z hz hq
    have hl := least y hy (hyz.trans hzx)
    by_cases hp : 0 < b
    · simp [rank, hp] at hl
      omega
    · simp [rank, hp] at hl
      omega

#print axioms repeatedSingleClass

section Grades

open Lean.Grind.AddCommMonoid Lean.Grind.AddCommGroup

variable [Lean.Grind.AddCommGroup G]

def shift (d : G) (L : List G) : List G := L.map (d + ·)

theorem shiftMem {x d : G} {L : List G} (hx : x ∈ L) : d + x ∈ shift d L :=
  List.mem_map_of_mem hx

theorem cancelLeft {a b c : G} (h : a + b = a + c) : b = c := by
  have H := congrArg (fun z => -a + z) h
  simpa [← add_assoc, neg_add_cancel, zero_add] using H

theorem cancelRight {a b c : G} (h : b + a = c + a) : b = c :=
  cancelLeft ((add_comm a b).trans (h.trans (add_comm c a)))

private theorem zeroOfAbsorb {a b : G} (h : a + b = b) : a = 0 :=
  cancelRight (h.trans (zero_add b).symm)

private theorem negOfZero {a b : G} (h : a + b = 0) : a = -b :=
  cancelRight (h.trans (neg_add_cancel b).symm)

theorem nonzeroOfDouble {u : G} (hu : u + u ≠ 0) : u ≠ 0 := by
  intro h
  exact hu (by rw [h, add_zero])

theorem oppositeNe {u : G} (hu : u + u ≠ 0) : u ≠ -u := by
  intro h
  exact hu ((congrArg (fun x => u + x) h).trans (add_neg_cancel u))

theorem oppositeNonzero {u : G} (hu : u + u ≠ 0) : -u ≠ 0 := by
  intro h
  exact nonzeroOfDouble hu ((zero_add u).symm.trans (h ▸ neg_add_cancel u))

theorem crossedNodup {u : G} (hu : u + u ≠ 0) : [0, u, -u].Nodup := by
  simp [(nonzeroOfDouble hu).symm, (oppositeNonzero hu).symm, oppositeNe hu]

theorem pairTouches {u d : G} (h : ∃ x, x ∈ [0, u] ∧ x ∈ shift d [0, u]) :
    d = 0 ∨ d = u ∨ d = -u := by
  obtain ⟨x, hx, hy⟩ := h
  simp [shift, add_zero] at hx hy
  rcases hy with rfl | rfl
  · exact hx.imp_right Or.inl
  · exact hx.elim (fun hz => .inr (.inr (negOfZero hz))) (fun he => .inl (zeroOfAbsorb he))

theorem pairAligned {u d : G} (hu : u + u ≠ 0)
    (h : shift d [0, u] ⊆ [0, u]) : d = 0 := by
  have h0 := h (shiftMem (d := d) (x := 0) (show (0 : G) ∈ [0, u] by simp))
  have h1 := h (shiftMem (d := d) (x := u) (show u ∈ [0, u] by simp))
  simp [add_zero] at h0 h1
  rcases h0 with rfl | rfl
  · rfl
  · exact h1.elim (fun hz => False.elim (hu hz)) zeroOfAbsorb

/-- 非零平移保持三点支撑时，u 的阶为三，平移量为 ±u。 -/
theorem tripleCycle {u d : G} (hu : u + u ≠ 0) (hd : d ≠ 0)
    (h : shift d [0, u, u + u] ⊆ [0, u, u + u]) :
    u + u + u = 0 ∧ (d = u ∨ d = -u) := by
  have h0 := h (shiftMem (d := d) (x := 0) (show (0 : G) ∈ [0, u, u+u] by simp))
  have h1 := h (shiftMem (d := d) (x := u) (show u ∈ [0, u, u+u] by simp))
  have h2 := h (shiftMem (d := d) (x := u+u) (show u+u ∈ [0, u, u+u] by simp))
  simp [add_zero] at h0 h1 h2
  have mem : u + u + u = 0 ∨ u + u + u = u ∨ u + u + u = u + u := by
    rcases h0.resolve_left hd with rfl | rfl
    · rw [add_assoc]
      exact h2
    · exact h1
  have hz : u + u + u = 0 := by
    rcases mem with he | he | he
    · exact he
    · exact False.elim (hu (zeroOfAbsorb he))
    · have ha : u + (u + u) = u + u := (add_assoc _ _ _).symm.trans he
      exact False.elim (nonzeroOfDouble hu (zeroOfAbsorb ha))
  exact ⟨hz, (h0.resolve_left hd).imp_right (fun he => he.trans (negOfZero hz))⟩


omit [Lean.Grind.AddCommGroup G] in
theorem sameLength {A B : List G} (ha : A.Nodup) (hb : B.Nodup)
    (h : Same A B) : A.length = B.length :=
  Nat.le_antisymm (ha.length_le_of_subset (fun x hx => (h x).mp hx))
    (hb.length_le_of_subset (fun x hx => (h x).mpr hx))

/-- 第二混合点的全部满额情形。负向相交时，可将两份输入交换后整体平移 u。 -/
theorem secondShapes [DecidableEq G] {u d : G} {N P : List G}
    (hu : u + u ≠ 0) (m : Merge [0, u] (shift d [0, u]) N P)
    (sat : 4 ≤ N.length + P.length) :
    (N.length = 2 ∧ d = 0 ∧ Same N [0, u] ∧ Same P [0, u]) ∨
    (N.length = 3 ∧ d = u ∧ Same N [0, u, u+u] ∧ Same P [u]) ∨
    (N.length = 3 ∧ d = -u ∧ Same N [-u, 0, u] ∧ Same P [0]) ∨
    (N.length = 4 ∧ P = [] ∧ ¬∃ x, x ∈ [0, u] ∧ x ∈ shift d [0, u]) := by
  have hc := m.cost
  simp [shift] at hc
  obtain ⟨out, paid⟩ := m.saturated (by simpa [shift] using sat)
  have u0 := nonzeroOfDouble hu
  have nu0 := oppositeNonzero hu
  have un := oppositeNe hu
  have du : u + u ≠ u := fun h => u0 (zeroOfAbsorb h)
  by_cases inter : ∃ x, x ∈ [0, u] ∧ x ∈ shift d [0, u]
  · rcases pairTouches inter with hd | hd | hd <;> subst d
    · have hp : Same P [0, u] := by
        intro x
        simpa [shift, zero_add] using paid x
      have ho : Same N [0, u] := by
        intro x
        simpa [shift, zero_add, or_assoc, or_left_comm, or_comm] using out x
      have hsz := sameLength m.outND (by simp [u0.symm]) ho
      exact .inl ⟨hsz, rfl, ho, hp⟩
    · have hp : Same P [u] := by
        intro x
        rw [paid]
        simp [shift, add_zero]
        grind
      have ho : Same N [0, u, u+u] := by
        intro x
        simpa [shift, add_zero, or_assoc] using out x
      have hsz := sameLength m.outND (by simp [u0.symm, hu.symm, du.symm]) ho
      exact .inr (.inl ⟨hsz, rfl, ho, hp⟩)
    · have hp : Same P [0] := by
        intro x
        rw [paid]
        simp [shift, add_zero, neg_add_cancel]
        grind
      have ho : Same N [-u, 0, u] := by
        intro x
        rw [out]
        simp [shift, add_zero, neg_add_cancel]
        grind
      have hsz := sameLength m.outND (by simp [u0.symm, nu0, un.symm]) ho
      exact .inr (.inr (.inl ⟨hsz, rfl, ho, hp⟩))
  · have pn : P = [] := by
      cases P with
      | nil => rfl
      | cons x xs => exact False.elim (inter ⟨x, (paid x).mp (by simp)⟩)
    rw [pn] at sat hc
    simp at sat hc
    exact .inr (.inr (.inr ⟨by omega, pn, inter⟩))

theorem orientNegative {u : G} {A : List G} (h : Same A [-u, 0, u]) :
    Same (shift u A) [0, u, u+u] := by
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hm := (h a).mp ha
    simp at hm
    rcases hm with rfl | rfl | rfl <;> simp [add_zero, add_neg_cancel]
  · intro hx
    simp at hx
    rcases hx with he | he | he <;> subst x
    · exact List.mem_map.mpr ⟨-u, (h _).mpr (by simp), add_neg_cancel u⟩
    · exact List.mem_map.mpr ⟨0, (h _).mpr (by simp), add_zero u⟩
    · exact List.mem_map.mpr ⟨u, (h _).mpr (by simp), rfl⟩

#print axioms secondShapes
#print axioms orientNegative


/-- 两份 O 在 0 级错开对齐。每个单独贡献的级必须在下一列表中有非零项。
    无直接退出时下一列表为 V 的支撑，有直接退出时为第三个乘子项的支撑。 -/
def Singles (L R W : List G) : Prop :=
  (∀ x, x ∈ L → x ∉ R → x ∈ W) ∧ (∀ x, x ∈ R → x ∉ L → x ∈ W)

theorem crossedResidual {a b u : G} (hu : u + u ≠ 0)
    (ha : a + 0 = 0) (hb : b + u = 0) :
    u ∈ shift a [0, u] ∧ u ∉ shift b [0, u] ∧
    -u ∈ shift b [0, u] ∧ -u ∉ shift a [0, u] ∧
    (∀ x, x ∈ shift a [0, u] ∧ x ∈ shift b [0, u] ↔ x = 0) := by
  rw [add_zero] at ha
  have he := negOfZero hb
  subst a b
  have nu0 := oppositeNonzero hu
  have u0 := nonzeroOfDouble hu
  have un := oppositeNe hu
  simp [shift, add_zero, zero_add, neg_add_cancel, nu0, u0, un, un.symm]
  grind

theorem crossedThree {a b u : G} {W : List G} (hu : u + u ≠ 0)
    (ha : a + 0 = 0) (hb : b + u = 0)
    (h0 : 0 ∈ W) (single : Singles (shift a [0, u]) (shift b [0, u]) W) :
    [0, u, -u] ⊆ W ∧ 3 ≤ W.length := by
  obtain ⟨l, nr, r, nl, _⟩ := crossedResidual hu ha hb
  have hp := single.1 u l nr
  have hm := single.2 (-u) r nl
  have hs : [0, u, -u] ⊆ W := by
    intro x hx
    simp at hx
    rcases hx with he | he | he <;> subst x <;> assumption
  exact ⟨hs, (crossedNodup hu).length_le_of_subset hs⟩

/-- s=2 且存在 O,V 退出时，第三个乘子项没有足够多的级。 -/
theorem twoExitImpossible {a b u : G} {W : List G} (hu : u + u ≠ 0)
    (ha : a + 0 = 0) (hb : b + u = 0)
    (h0 : 0 ∈ W) (single : Singles (shift a [0, u]) (shift b [0, u]) W)
    (cap : W.length ≤ 2) : False := by
  have h := (crossedThree hu ha hb h0 single).2
  omega

/-- 无直接退出而 S 消耗 O 的两个不同分量时，V 恰为三点。 -/
theorem twoNoExitBirth {a b u : G} {V P : List G} (hu : u + u ≠ 0)
    (ha : a + 0 = 0) (hb : b + u = 0)
    (h0 : 0 ∈ V) (single : Singles (shift a [0, u]) (shift b [0, u]) V)
    (m : Merge (shift a [0, u]) (shift b [0, u]) V P) :
    V.length = 3 ∧ Same V [0, u, -u] := by
  have sub := (crossedThree hu ha hb h0 single).1
  rw [add_zero] at ha
  have he := negOfZero hb
  subst a b
  have hs : Same V [0, u, -u] := by
    intro x
    refine ⟨fun hx => ?_, fun hx => sub hx⟩
    have h := m.source hx
    simp [shift, add_zero, zero_add, neg_add_cancel] at h
    simp
    grind
  exact ⟨sameLength m.outND (crossedNodup hu) hs, hs⟩

#print axioms crossedResidual
#print axioms twoExitImpossible
#print axioms twoNoExitBirth


/-- 一个收费齐次退出。q 是 V 在输出级所用的原分量，d 把 V 的级号换到同伴 P 的级号。
    只列证明所需的正向覆盖及输出级以外的类匹配。 -/
structure Exit (V P : List G) (v p : G → K) (q d : G) : Prop where
  hit : q ∈ V
  toPartner : ∀ {x}, x ∈ V → d + x ∈ P
  off : ∀ {x}, x ∈ V → x ≠ q → v x = p (d + x)

namespace Exit

variable {V P W : List G} {v p w : G → K} {q d r e s : G}

/-- V 的新类只能位于输出级。该结论对每个具有此类的分量分别适用。 -/
theorem forced (h : Exit V P v p q d) (hs : s ∈ V)
    (fresh : ∀ y, y ∈ P → v s ≠ p y) : s = q := by
  apply Classical.byContradiction
  intro hn
  exact fresh _ (h.toPartner hs) (h.off hs hn)

theorem disjointImpossible (h : Exit V P v p q d) (nd : V.Nodup)
    (many : 2 ≤ V.length) (disj : ∀ x, x ∈ V → ∀ y, y ∈ P → v x ≠ p y) :
    False := by
  obtain ⟨x, hx, hn⟩ := anotherMember nd many q
  exact disj x hx _ (h.toPartner hx) (h.off hx hn)

theorem noRepetition (h : Exit V P v p q d) (nd : V.Nodup)
    (many : 2 ≤ V.length) (hs : s ∈ V) (fresh : ∀ y, y ∈ P → v s ≠ p y)
    (constant : ∀ x, x ∈ V → v x = v s) : False := by
  have hq := h.forced hs fresh
  subst q
  obtain ⟨x, hx, hn⟩ := anotherMember nd many s
  exact fresh _ (h.toPartner hx) ((constant x hx).symm.trans (h.off hx hn))

theorem noOtherPartner (h : Exit V P v p q d) (h' : Exit V W v w r e)
    (nd : V.Nodup) (many : 2 ≤ V.length) (hs : s ∈ V)
    (fp : ∀ y, y ∈ P → v s ≠ p y) (fw : ∀ z, z ∈ W → v s ≠ w z)
    (disj : ∀ y, y ∈ P → ∀ z, z ∈ W → p y ≠ w z) : False := by
  have hq := h.forced hs fp
  have hr := h'.forced hs fw
  subst q r
  obtain ⟨x, hx, hn⟩ := anotherMember nd many s
  exact disj _ (h.toPartner hx) _ (h'.toPartner hx) ((h.off hx hn).symm.trans (h'.off hx hn))

/-- 当 P 的类两两不同，两个退出必选同一个输出级，且相对平移一致。 -/
theorem uniqueAlignment (h : Exit V P v p q d) (h' : Exit V P v p r e)
    (nd : V.Nodup) (many : 2 ≤ V.length) (hs : s ∈ V)
    (fresh : ∀ y, y ∈ P → v s ≠ p y)
    (inj : ∀ y, y ∈ P → ∀ z, z ∈ P → p y = p z → y = z) :
    q = r ∧ d = e := by
  have hq := h.forced hs fresh
  have hr := h'.forced hs fresh
  subst q r
  obtain ⟨x, hx, hn⟩ := anotherMember nd many s
  have eq := inj _ (h.toPartner hx) _ (h'.toPartner hx) ((h.off hx hn).symm.trans (h'.off hx hn))
  exact ⟨rfl, cancelRight eq⟩

/-- 给定非零分量上的单位乘法可消去，输出级外任一约束都固定同一个相对单位。
    这里 value y t 表示单位 t 乘 P 的第 y 分量，rhs x 表示 V 第 x 分量的相反数。 -/
theorem uniqueUnit {U : Type} {T : Type} {a b : U}
    (h : Exit V P v p q d) (h' : Exit V P v p r e)
    (nd : V.Nodup) (many : 2 ≤ V.length) (hs : s ∈ V)
    (fresh : ∀ y, y ∈ P → v s ≠ p y)
    (inj : ∀ y, y ∈ P → ∀ z, z ∈ P → p y = p z → y = z)
    (value : G → U → T) (rhs : G → T)
    (free : ∀ y, y ∈ P → ∀ a b, value y a = value y b → a = b)
    (c1 : ∀ x, x ∈ V → x ≠ q → value (d + x) a = rhs x)
    (c2 : ∀ x, x ∈ V → x ≠ r → value (e + x) b = rhs x) :
    q = r ∧ d = e ∧ a = b := by
  obtain ⟨hq, hd⟩ := h.uniqueAlignment h' nd many hs fresh inj
  subst r e
  obtain ⟨x, hx, hn⟩ := anotherMember nd many q
  exact ⟨rfl, rfl, free _ (h.toPartner hx) _ _ ((c1 x hx hn).trans (c2 x hx hn).symm)⟩

theorem supportBound (h : Exit V P v p q d) (nd : V.Nodup) :
    V.length ≤ P.length := by
  have hn : (shift d V).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (cancelLeft eq)) nd)
  have sub : shift d V ⊆ P := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h.toPartner hx
  simpa [shift] using hn.length_le_of_subset sub

end Exit

#print axioms Exit.disjointImpossible
#print axioms Exit.noRepetition
#print axioms Exit.noOtherPartner
#print axioms Exit.uniqueUnit
#print axioms Exit.supportBound


/-- s=2 或 s=3 时的实用边分类。B 是 S 的两个输入中来自 O 的那部分，按 O 的级号记。
    实用性只要求每个 O 级号进入 B 或进入某次退出，不预设退出次数上界。 -/
theorem liveCases {O V B : List G} {o v : G → K} {s : G}
    (on : O.Nodup) (om : 2 ≤ O.length) (vn : V.Nodup) (vm : 2 ≤ V.length)
    (hs : s ∈ V) (fresh : ∀ y, y ∈ O → v s ≠ o y)
    (inj : ∀ y, y ∈ O → ∀ z, z ∈ O → o y = o z → y = z)
    (cap : B.length ≤ 2)
    (live : ∀ x, x ∈ O → x ∈ B ∨ ∃ q d, Exit V O v o q d ∧ x = d + q) :
    (O.length = 2 ∧ B.length = 2 ∧ B.Nodup ∧ Same O B ∧
      ¬∃ q d, Exit V O v o q d) ∨
    (O.length = 2 ∧ ∃ q d, Exit V O v o q d ∧ ∃ x, x ∈ O ∧ x ∈ B ∧ x ≠ d + q) ∨
    (O.length = 3 ∧ ∃ q d, Exit V O v o q d ∧
      B.length = 2 ∧ (B ++ [d + q]).Nodup ∧ Same O (B ++ [d + q])) := by
  by_cases hx : ∃ q d, Exit V O v o q d
  · obtain ⟨q, d, ex⟩ := hx
    have uses : O ⊆ B ++ [d + q] := by
      intro x h
      apply List.mem_append.mpr
      rcases live x h with hb | ⟨r, e, other, he⟩
      · exact .inl hb
      · obtain ⟨qr, de⟩ := ex.uniqueAlignment other vn vm hs fresh inj
        subst r e
        exact .inr (List.mem_singleton.mpr he)
    have cost := useBound on uses cap (by simp)
    by_cases hlen : O.length = 2
    · exact .inr (.inl ⟨hlen, q, d, ex, twoWithExitUses on uses om⟩)
    · have hi := cost.1
      have three : O.length = 3 := by omega
      obtain ⟨hb, _, hn, hsupp⟩ := cost.2 three
      exact .inr (.inr ⟨three, q, d, ex, hb, hn, hsupp⟩)
  · have sub : O ⊆ B := by
      intro x h
      rcases live x h with hb | ⟨q, d, ex, _⟩
      · exact hb
      · exact False.elim (hx ⟨q, d, ex⟩)
    have hl := on.length_le_of_subset sub
    have two : O.length = 2 := by omega
    obtain ⟨hb, hn, hsupp⟩ := twoNoExitUses on sub two cap
    exact .inl ⟨two, hb, hn, hsupp, hx⟩

/-- 直接退出时两份 O 的先后次序不影响二点支撑的矛盾。 -/
theorem twoExitUnordered {a b i j u : G} {W : List G}
    (hu : u + u ≠ 0) (hi : i ∈ [0, u]) (hj : j ∈ [0, u]) (hne : i ≠ j)
    (ha : a + i = 0) (hb : b + j = 0)
    (h0 : 0 ∈ W) (single : Singles (shift a [0, u]) (shift b [0, u]) W)
    (cap : W.length ≤ 2) : False := by
  simp at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> subst i j
  · exact hne rfl
  · exact twoExitImpossible hu ha hb h0 single cap
  · exact twoExitImpossible hu hb ha h0 ⟨single.2, single.1⟩ cap
  · exact hne rfl

/-- V 的两个孤立点分别来自 O 的两个不同类。V 若须退出，既不能自配，也不能配小支撑。 -/
theorem twoNoExitImpossible {a b u : G} {V P : List G} {v : G → K}
    (hu : u + u ≠ 0) (ha : a + 0 = 0) (hb : b + u = 0)
    (h0 : 0 ∈ V) (single : Singles (shift a [0, u]) (shift b [0, u]) V)
    (m : Merge (shift a [0, u]) (shift b [0, u]) V P)
    (different : v u ≠ v (-u))
    (exitOrRepeat : (∀ x, x ∈ V → v x = v 0) ∨
      ∃ (W : List G) (w : G → K) (q d : G), W.length ≤ 2 ∧ Exit V W v w q d) :
    False := by
  obtain ⟨size, supp⟩ := twoNoExitBirth hu ha hb h0 single m
  rcases exitOrRepeat with c | ⟨W, w, q, d, cap, ex⟩
  · have pu := c u ((supp _).mpr (by simp))
    have mu := c (-u) ((supp _).mpr (by simp))
    exact different (pu.trans mu.symm)
  · have h := ex.supportBound m.outND
    omega

/-- 三个乘子分别将三个不同的 O 分量送到 0 级，故其级号恰为 0、u、-u。 -/
theorem normalizeTriple {u x y z a b c : G} (cycle : u + u + u = 0)
    (hs : Same [x, y, z] [0, u, u+u])
    (ha : a + x = 0) (hb : b + y = 0) (hc : c + z = 0) :
    Same [a, b, c] [0, u, -u] := by
  have h0 : -(0 : G) = 0 := (negOfZero (zero_add 0)).symm
  have huu : u + u = -u := negOfZero cycle
  have hax := negOfZero ha
  have hby := negOfZero hb
  have hcz := negOfZero hc
  have aux (r t : G) : -r = t ↔ r = -t := by
    constructor
    · intro h
      rw [← h, neg_neg]
    · intro h
      rw [h, neg_neg]
  intro r
  rw [hax, hby, hcz]
  have h := hs (-r)
  simp [huu, aux, neg_neg, h0] at h
  simp
  grind

#print axioms liveCases
#print axioms twoExitUnordered
#print axioms twoNoExitImpossible
#print axioms normalizeTriple


/-- 齐次目标的两个平移支撑。左侧以 q 为输出级，右侧同一位置的原级号为 d+q。
    此处仍允许单侧输出，以检查首次使用时是否真的需要预设两侧都有贡献。 -/
structure Target (L R : List G) (l r : G → K) (q d : G) (t : K) : Prop where
  output : q ∈ L ∨ d + q ∈ R
  onlyLeft : q ∈ L → d + q ∉ R → t = l q
  onlyRight : d + q ∈ R → q ∉ L → t = r (d + q)
  support : ∀ x, x ≠ q → (x ∈ L ↔ d + x ∈ R)
  cancel : ∀ x, x ≠ q → x ∈ L → l x = r (d + x)

namespace Target

variable {L R : List G} {l r : G → K} {q d s : G} {t : K}

/-- 在集合计数中，最后混合点除一个类外均被伙伴覆盖。无需伙伴在该点之前。 -/
theorem cover (h : Target L R l r q d t) : L.map l ⊆ l q :: R.map r := by
  intro k hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
  by_cases eq : x = q
  · exact List.mem_cons.mpr (.inl (congrArg l eq))
  · have hm := (h.support x eq).mp hx
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨d + x, hm, (h.cancel x eq hx).symm⟩))

theorem ofBoth (h : Target L R l r q d t) (hl : q ∈ L) (hr : d + q ∈ R) :
    Exit L R l r q d := by
  refine ⟨hl, ?_, fun {x} hx hn => h.cancel x hn hx⟩
  intro x hx
  by_cases eq : x = q
  · exact eq ▸ hr
  · exact (h.support x eq).mp hx

/-- 已经可用的类与当前目标都不重合，故不能有单边输出。 -/
theorem freshBoth (h : Target L R l r q d t)
    (fl : ∀ x, x ∈ L → l x ≠ t) (fr : ∀ x, x ∈ R → r x ≠ t) :
    Exit L R l r q d := by
  have hl : q ∈ L := by
    apply Classical.byContradiction
    intro hn
    have hr := h.output.resolve_left hn
    exact fr _ hr (h.onlyRight hr hn).symm
  have hr : d + q ∈ R := by
    apply Classical.byContradiction
    intro hn
    exact fl _ hl (h.onlyLeft hl hn).symm
  exact h.ofBoth hl hr

/-- 最后混合点若有一个伙伴与目标都没有的新类，输出级强制等于该级，
    并强制两方都作贡献。此处无需先断言 V 的其他类与未来目标不重合。 -/
theorem lastFresh (h : Target L R l r q d t) (hs : s ∈ L)
    (novel : ∀ y, y ∈ R → l s ≠ r y) (nonTarget : l s ≠ t) :
    s = q ∧ Exit L R l r q d := by
  have eq : s = q := by
    apply Classical.byContradiction
    intro hn
    exact novel _ ((h.support s hn).mp hs) (h.cancel s hn hs)
  subst s
  have hr : d + q ∈ R := by
    apply Classical.byContradiction
    intro hn
    exact nonTarget (h.onlyLeft hs hn).symm
  exact ⟨rfl, h.ofBoth hs hr⟩

end Target

#print axioms Target.cover
#print axioms Target.freshBoth
#print axioms Target.lastFresh


/-- 目标门可能消费的类。A 包括全部锚点以及第一、二混合点的类。
    两个不同晚点的配对统一用 V,O 的次序，实际输入允许交换。
    自配时的全体同类由 repeatedSingleClass 单独保证。 -/
inductive OutputUse (A : List K) (O V : List G) (o v : G → K) (k : K) : Prop where
  | earlier (old : k ∈ A)
  | oldWithO {W : List G} {w : G → K} {q d : G}
      (old : ∀ y, y ∈ W → w y ∈ A) (ex : Exit O W o w q d) (eq : k = o q)
  | oldWithV {W : List G} {w : G → K} {q d : G}
      (old : ∀ y, y ∈ W → w y ∈ A) (ex : Exit V W v w q d) (eq : k = v q)
  | repeatO {x : G} (hx : x ∈ O) (same : ∀ y, y ∈ O → o y = o x) (eq : k = o x)
  | repeatV {x : G} (hx : x ∈ V) (same : ∀ y, y ∈ V → v y = v x) (eq : k = v x)
  | pair {q d : G} (ex : Exit V O v o q d) (eq : k = v q ∨ k = o (d + q))

/-- 逐项排除从 V 的免费副本绕回消费 O 的可能。这样才能把实用性送给 liveCases。 -/
theorem liveFromOutputUse {A : List K} {O V B : List G} {o v : G → K} {s : G}
    (on : O.Nodup) (om : 2 ≤ O.length)
    (oldO : ∀ y, y ∈ O → o y ∉ A)
    (inj : ∀ y, y ∈ O → ∀ z, z ∈ O → o y = o z → y = z)
    (hs : s ∈ V) (oldV : v s ∉ A) (fresh : ∀ y, y ∈ O → v s ≠ o y)
    (live : ∀ x, x ∈ O → x ∈ B ∨ OutputUse A O V o v (o x)) :
    ∀ x, x ∈ O → x ∈ B ∨ ∃ q d, Exit V O v o q d ∧ x = d + q := by
  intro x hx
  rcases live x hx with hb | use
  · exact .inl hb
  apply Or.inr
  cases use with
  | earlier old => exact False.elim (oldO _ hx old)
  | oldWithO old ex _ =>
    apply False.elim
    apply ex.disjointImpossible on om
    intro y hy z hz eq
    exact oldO y hy (eq.symm ▸ old z hz)
  | oldWithV old ex eq =>
    have hq := ex.forced hs (fun y hy he => oldV (he.symm ▸ old y hy))
    exact False.elim (fresh x hx ((congrArg v hq).trans eq.symm))
  | @repeatO y hy same _ =>
    obtain ⟨z, hz, hn⟩ := anotherMember on om y
    exact False.elim (hn (inj z hz y hy (same z hz)))
  | repeatV _ same eq =>
    exact False.elim (fresh x hx ((same s hs).trans eq.symm))
  | @pair q d ex eq =>
    rcases eq with ev | eo
    · have hq := ex.forced hs fresh
      exact False.elim (fresh x hx ((congrArg v hq).trans ev.symm))
    · exact ⟨q, d, ex, inj x hx _ (ex.toPartner ex.hit) eo⟩

#print axioms liveFromOutputUse

end Grades

#print axioms pairAligned
#print axioms tripleCycle

end QfSupport
