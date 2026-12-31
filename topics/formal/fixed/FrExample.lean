import FrBasis
import FrPower

/-! One explicit nonempty instance of the assumptions of Book. Indices 9 and
above remain available to D and P; uniqueness holds for their union as well. -/
namespace Fixed.Four.Power

def table (c : Fin 3) : List Int :=
  [addr (3*c.val), addr (3*c.val + 1), addr (3*c.val + 2)]

theorem table_index {c : Fin 3} {x : Int} (m : x ∈ table c) :
    ∃ i, addr i = x ∧ 3*c.val ≤ i ∧ i < 3*c.val + 3 := by
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact ⟨_,rfl,by omega,by omega⟩
  · exact ⟨_,rfl,by omega,by omega⟩
  · exact ⟨_,rfl,by omega,by omega⟩

theorem table_valid {c : Fin 3} {x : Int} (m : x ∈ table c) : valid x := by
  obtain ⟨i,e,_⟩ := table_index m
  exact ⟨i,e⟩

theorem table_clean (c : Fin 3) : (table c).Nodup := by
  have a : addr (3*c.val) ≠ addr (3*c.val+1) := fun e => by have := inj e; omega
  have b : addr (3*c.val) ≠ addr (3*c.val+2) := fun e => by have := inj e; omega
  have d : addr (3*c.val+1) ≠ addr (3*c.val+2) := fun e => by have := inj e; omega
  simp [table,a,b,d]

def book : Book where
  words := table
  len _ := rfl
  clean := table_clean
  nonneg _ _ m := Int.le_of_lt (table_valid m).pos
  site c d x m n := by
    obtain ⟨i,e,l,h⟩ := table_index m
    obtain ⟨j,f,r,s⟩ := table_index n
    have := inj (e.trans f.symm)
    omega
  step _ _ m := by
    obtain ⟨i,rfl⟩ := table_valid m
    exact step _
  four l r hl hr vl vr eq := by
    apply unique (Nat.le_of_eq hl) (hr.trans hl.symm) _ _ eq
    · intro x m
      obtain ⟨_,a⟩ := vl x m
      exact table_valid a
    · intro x m
      obtain ⟨_,a⟩ := vr x m
      exact table_valid a

end Fixed.Four.Power

#print axioms Fixed.Four.Power.book
