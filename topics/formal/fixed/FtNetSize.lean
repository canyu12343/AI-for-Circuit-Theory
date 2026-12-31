import FtNet

namespace Fixed.Probes.Net.Realizes
open Ratios Four.Power
variable {m : Nat} {N : Net m} (L : N.Realizes)

include L
theorem initial (i : Fin 7) : Budget (N.atTree i) (name i.val).need := by
  rw [←L.count]
  exact (Tree.expand (L.trees i)).1

theorem guardBits : Budget N.guard 32 := by
  have w := Budget.gate L.root (Tree.expand L.g1).1 (Tree.expand L.g2).1
  rw [L.leftCount,L.rightCount] at w
  exact w

theorem step (i : Nat) (hi : i < m) : Budget (N.X (i+1)) 6 ∧ Budget (N.Y i) 6 ∧ Budget (N.Z i) 6 := by
  have left : Budget (N.firstSide i) 3 := by
    unfold firstSide
    split
    · exact L.initial 1
    · exact L.initial 2
  have right : Budget (N.nextSide i) 3 := by
    unfold nextSide
    split
    · exact L.initial 2
    · exact L.initial 1
  exact ⟨Budget.gate (L.makeX i hi) (L.initial 0) right,
    Budget.gate (L.makeY i hi) (L.initial 0) right,
    Budget.gate (L.makeZ i hi) left right⟩

theorem inside (i : Nat) (hi : i < m) (j : Axis) (v : Int)
    (used : (N.tests i j).uses v) : Budget v 26 := by
  obtain ⟨x,y,z⟩ := L.step i hi
  have prev : Budget (N.X i) 6 := by
    cases i with
    | zero => rw [L.init];exact L.initial 3
    | succ i => exact (L.step i (by omega)).1
  have pair : Budget (N.pairSide i) 6 := by
    unfold pairSide
    split
    · exact L.initial 3
    · exact L.initial 4
  rcases ((show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) j) with rfl|rfl|rfl
  · exact Block.expand (L.test1 i hi) prev y (L.initial 5) (L.initial 6) used
  · exact Block.expand (L.test2 i hi) y z pair (L.initial 6) used
  · exact Block.expand (L.test3 i hi) prev z x (L.initial 6) used

theorem measured (s : Assignment.Slot m) : Budget (N.inspected s) (Assignment.cap s) := by
  unfold inspected
  split
  · rename_i h
    have u : (name s.val).need = Assignment.cap s := by
      rw [sizes]
      unfold Assignment.cap Assignment.need
      grind
    rw [←u]
    exact L.initial ⟨s.val,h⟩
  · rename_i h
    rw [show Assignment.cap s = 26 by unfold Assignment.cap;grind]
    exact L.inside _ (by omega) _ _ (.inr (.inr rfl))

theorem seen {v : Int} (hit : N.Hits v) : Seen N.guard N.probes v := by
  rcases hit with e|⟨j,e⟩|h|h|⟨j,h⟩|⟨i,hi,u⟩
  · exact ⟨.inl none,e.symm⟩
  · exact ⟨.inl (some j),e.symm⟩
  · exact ⟨.inr ⟨v,((Tree.expand L.g1).2 _ h).weaken (by rw [L.leftCount];decide)⟩,rfl⟩
  · exact ⟨.inr ⟨v,((Tree.expand L.g2).2 _ h).weaken (by rw [L.rightCount];decide)⟩,rfl⟩
  · have t := (Tree.expand (L.trees j)).2 v h
    rw [L.count] at t
    exact ⟨.inr ⟨v,t.weaken (by cases name j.val <;> decide)⟩,rfl⟩
  · refine ⟨.inr ⟨v,?_⟩,rfl⟩
    obtain ⟨x,y,z⟩ := L.step i hi
    rcases u with rfl|rfl|rfl|⟨j,h⟩
    · exact x.weaken (by decide)
    · exact y.weaken (by decide)
    · exact z.weaken (by decide)
    · exact L.inside i hi j _ h

end Fixed.Probes.Net.Realizes
