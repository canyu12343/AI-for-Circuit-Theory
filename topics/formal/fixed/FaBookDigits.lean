import FaAtlas
import FaDigits

namespace Fixed.Four.Power

theorem address_gap {i j : Nat} (lt : i<j) : addr i + 2049 ≤ addr j := by
  have h := sep lt
  have a : (0:Int)<5^i := Int.pow_pos (by decide)
  unfold addr at h ⊢
  omega

theorem span_spaced (s : Nat) {n : Nat} (p : 0<n) : Spaced (span s n) where
  nonempty := by
    intro e
    have h := span_length s n
    rw [e,List.length_nil] at h
    omega
  positive _ m := Int.le_of_lt (span_valid m).pos
  gap := by
    apply List.pairwise_map.mpr
    have g : (List.range' s n).Pairwise (fun i j => i<j) := List.pairwise_lt_range'
    exact g.imp (fun h => by have := address_gap h; omega)

theorem letter_spaced (c : Fin 3) : Spaced (book.words c) where
  nonempty := by
    intro e
    have h := book.len c
    rw [e,List.length_nil] at h
    omega
  positive := book.nonneg c
  gap := by
    change (table c).Pairwise _
    have e : table c =
        [3*c.val,3*c.val+1,3*c.val+2].map addr := rfl
    rw [e,List.pairwise_map]
    have g : [3*c.val,3*c.val+1,3*c.val+2].Pairwise (fun i j => i<j) := by
      simp
    exact g.imp (fun h => by have := address_gap h; omega)

theorem letter_gap {a b : Fin 3} (ord : a<b) {i j : Int}
    (x : i ∈ book.words a) (y : j ∈ book.words b) : i+2049 ≤ j := by
  obtain ⟨u,rfl,g,h⟩ := table_index x
  obtain ⟨v,rfl,g',h'⟩ := table_index y
  exact address_gap (by omega)

theorem joint_spaced {a b : Fin 3} (ord : a<b) :
    Spaced (book.words a ++ book.words b) :=
  (letter_spaced a).append (letter_spaced b)
    (fun _ x _ y => by have := letter_gap ord x y; omega)

theorem twice_spaced {a b : Fin 3} (ord : a<b) :
    Spaced ((book.words a).map (fun i => i+1) ++ book.words b) := by
  refine ((letter_spaced a).offset 1).append (letter_spaced b) ?_
  intro x mx y my
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
  have := letter_gap ord mz my
  omega

theorem D_spaced : Spaced D := span_spaced 9 (by decide : 0<8)
theorem P_spaced : Spaced P := span_spaced 17 (by decide : 0<32)

def guardBits : List Nat := lower P
def guardShift : Nat := low P
def guardOdd : Int := binary guardBits

theorem guard_scaled : weight P=2^guardShift*guardOdd := P_spaced.scaled
theorem guard_odd : ¬(2:Int) ∣ guardOdd := P_spaced.odd
theorem guard_pos : 0<guardOdd := P_spaced.pos
theorem guard_ordered : guardBits.Pairwise (fun i j => i+2048 ≤ j) := P_spaced.ordered
theorem guard_length : guardBits.length=32 := (lower_length P).trans bridgeP.len

#print axioms guard_scaled
#print axioms guard_odd
#print axioms guard_ordered
end Fixed.Four.Power
