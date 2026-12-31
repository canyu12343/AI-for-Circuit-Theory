import FaGuard
import FrExample

namespace Fixed.Four.Power

def system : Addresses where
  has := valid
  step := by
    rintro _ ⟨n,rfl⟩
    exact step n
  unique := by
    intro a b c d va vb vc vd ne eq
    have u := unique (l:=[a,d]) (r:=[c,b]) (by simp) rfl
      (by simp [va,vd]) (by simp [vc,vb]) (by simp; omega)
    have : a ∈ [c,b] := u.subset (by simp)
    simpa [ne] using this

def span (start count : Nat) : List Int := (List.range' start count).map addr

theorem span_length (a n : Nat) : (span a n).length = n := by
  simp [span]

theorem span_index {a n : Nat} {x : Int} (m : x ∈ span a n) :
    ∃ i, addr i = x ∧ a ≤ i ∧ i < a+n := by
  obtain ⟨i,mi,eq⟩ := List.mem_map.mp m
  obtain ⟨j,lt,f⟩ := List.mem_range'.mp mi
  exact ⟨i,eq,by omega,by omega⟩

theorem span_valid {a n : Nat} {x : Int} (m : x ∈ span a n) : valid x := by
  obtain ⟨i,e,_⟩ := span_index m
  exact ⟨i,e⟩

theorem addr_clean {l : List Nat} (clean : l.Nodup) : (l.map addr).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp clean
    refine List.nodup_cons.mpr ⟨?_,ih b⟩
    intro m
    obtain ⟨j,mj,e⟩ := List.mem_map.mp m
    exact a (inj e ▸ mj)

theorem span_clean (a n : Nat) : (span a n).Nodup :=
  addr_clean (List.nodup_range' 1)

/-- The three elementary letters occupy 0..8 in FrExample. -/
def D : List Int := span 9 8

def P : List Int := span 17 32

theorem apart_table {c : Fin 3} {a n : Nat} {x : Int}
    (high : 9 ≤ a) (m : x ∈ span a n) : x ∉ table c := by
  intro u
  obtain ⟨i,e,l,h⟩ := span_index m
  obtain ⟨j,f,r,s⟩ := table_index u
  have := inj (e.trans f.symm)
  omega

theorem apart_DP {x : Int} (m : x ∈ P) : x ∉ D := by
  intro u
  obtain ⟨i,e,l,h⟩ := span_index m
  obtain ⟨j,f,r,s⟩ := span_index u
  have := inj (e.trans f.symm)
  omega

theorem bridgeD : book.WithD system D where
  len := span_length _ _
  clean := span_clean _ _
  positive _ m := Int.le_of_lt (span_valid m).pos
  inside _ m := span_valid m
  base _ _ m := table_valid m
  disjoint _ _ m := apart_table (by decide) m

theorem bridgeP : GuardBlock system P where
  len := span_length _ _
  clean := span_clean _ _
  nonneg _ m := Int.le_of_lt (span_valid m).pos
  inside _ m := span_valid m

/-- Slots may contain any single letter or pair of letters, at arbitrary
    offsets. This covers A, B, C, A+B, A+C, 2B+C and D. -/
def letter (w : Word) : Prop := w.addr=D ∨ ∃ c, w.addr=table c

theorem menu {ws : List Word} (few : ws.length ≤ 2)
    (known : ∀ w ∈ ws, letter w) : Offered system P ws := by
  constructor
  · intro w m
    rcases known w m with e|⟨c,e⟩
    · rw [e]; exact bridgeD.inside
    rw [e]; exact bridgeD.base c
  · intro w m x mx
    rcases known w m with e|⟨c,e⟩
    · rw [e]; exact apart_DP mx
    rw [e]; exact apart_table (by decide) mx
  · exact few
  intro w m
  rcases known w m with e|⟨c,e⟩
  · rw [e,bridgeD.len]; exact Nat.le_refl _
  rw [e]
  exact Nat.le_trans (Nat.le_of_eq (book.len c)) (by decide)

#print axioms system
#print axioms bridgeD
#print axioms bridgeP
#print axioms menu
end Fixed.Four.Power
