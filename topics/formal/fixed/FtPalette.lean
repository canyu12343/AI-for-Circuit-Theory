import FtRecover

namespace Fixed.Probes
open Four.Power Ratios

def pair (j : Axis) : Pair :=
  if j=0 then ⟨0,1,0⟩ else if j=1 then ⟨0,2,0⟩ else ⟨1,2,1⟩

theorem triangleInventory :
    ∀ i j k : Axis, i ≠ j → i ≠ k → j ≠ k →
      (pair i).exp.natAbs + (pair j).exp.natAbs + (pair k).exp.natAbs = 1 := by
  decide

theorem triangleCover :
    ∀ i j : Axis, i ≠ j → ∀ c, (pair i).present c ∨ (pair j).present c := by
  unfold Pair.present
  decide

theorem nameAt (j : Axis) : (name j.val).total = weight (book.words j) := by
  rcases ((show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) j) with rfl|rfl|rfl <;> rfl

theorem dyadicValue {s : Label} {x : Int} {b : Bool} {t : Nat}
    (e : x = times b t s.value) : Dyadic x s.total := by
  refine ⟨⟨true,s.shift⟩,⟨b,t⟩,?_⟩
  rw [e,s.scaled, Budget.act, Budget.act]
  change times true s.shift (times b t s.value) = times b t (2^s.shift*s.value)
  cases b <;> simp [times,Int.mul_neg,←Int.mul_assoc,Int.mul_comm (2^s.shift) (2^t)]

private theorem pairFromDyad {i j : Axis} (ij : i ≠ j) (g : Nat) {x : Int}
    (h : Dyadic x ((2:Int)^g * weight (book.words i) + weight (book.words j))) :
    Decode book ⟨i,j,g⟩ x := by
  obtain ⟨a,b,eq⟩ := h
  refine ⟨b.times ⟨true,g⟩,b,a,ij,?_,?_⟩
  · rw [Shift.n_times]
    change (g:Int) = ↑(b.n+g) - (b.n:Int)
    omega
  · rw [eq,Shift.act,Int.mul_add,Int.mul_assoc]
    rfl

theorem decodePair {i : Axis} {x : Int} (h : Dyadic x (name (i.val+3)).total) :
    Decode book (pair i) x := by
  rcases ((show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) i) with rfl|rfl|rfl
  · exact pairFromDyad (show (0:Axis)≠1 by decide) 0
      (by rw [Int.pow_zero,Int.one_mul];exact h)
  · exact pairFromDyad (show (0:Axis)≠2 by decide) 0
      (by rw [Int.pow_zero,Int.one_mul];exact h)
  · exact pairFromDyad (show (1:Axis)≠2 by decide) 1 (by rw [Int.pow_one];exact h)

end Fixed.Probes
