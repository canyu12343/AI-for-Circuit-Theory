import FuTests

namespace Fixed.Build
open Ratios Four.Power Probes
variable {m : Nat} {N : Net m}

/-- The balanced initial trees and all strictly physical gate relations
    are checked against the same net and slot indices as the lower bound. -/
structure Physical (N : Net m) : Prop where
  trees : ∀ j : Fin 7, Made (name j.val).value (height (name j.val)) (N.trees j)
  count : ∀ j, (N.trees j).leaves = (name j.val).need
  g1 : Made guardOdd 4 N.guardL
  g2 : Made guardOdd 4 N.guardR
  leftCount : N.guardL.leaves=16
  rightCount : N.guardR.leaves=16
  root : RealGate N.guardL.value N.guardR.value N.guard
  init : N.X 0 = N.atTree 3
  makeX : ∀ i < m, RealGate (N.atTree 0) (N.nextSide i) (N.X (i+1))
  makeY : ∀ i < m, RealGate (N.atTree 0) (N.nextSide i) (N.Y i)
  makeZ : ∀ i < m, RealGate (N.firstSide i) (N.nextSide i) (N.Z i)
  test1 : ∀ i < m, PhysicalBlock (N.tests i 0) (N.X i) (N.Y i) (N.atTree 5) (N.atTree 6)
  test2 : ∀ i < m, PhysicalBlock (N.tests i 1) (N.Y i) (N.Z i) (N.pairSide i) (N.atTree 6)
  test3 : ∀ i < m, PhysicalBlock (N.tests i 2) (N.X i) (N.Z i) (N.X (i+1)) (N.atTree 6)
  read : ∀ s, RealGate N.guard (N.inspected s) (N.probes s)
  demand : N.guard=guardOdd
  demands : ∀ s, N.probes s=request s.val

theorem Physical.realizes (h : Physical N) : N.Realizes where
  trees j := (h.trees j).built
  count := h.count
  g1 := h.g1.built
  g2 := h.g2.built
  leftCount := h.leftCount
  rightCount := h.rightCount
  root := h.root.gate
  init := h.init
  makeX i hi := (h.makeX i hi).gate
  makeY i hi := (h.makeY i hi).gate
  makeZ i hi := (h.makeZ i hi).gate
  test1 i hi := (h.test1 i hi).holds
  test2 i hi := (h.test2 i hi).holds
  test3 i hi := (h.test3 i hi).holds
  read i := (h.read i).gate
  demand := .inl h.demand.symm
  demands i := .inr (.inl ⟨i,(h.demands i).symm⟩)

structure Canonical (N : Net m) : Prop where
  roots : ∀ j : Fin 7, Made (name j.val).value (height (name j.val)) (N.trees j) ∧
    (N.trees j).leaves=(name j.val).need ∧ N.atTree j=(name j.val).value
  g1 : Made guardOdd 4 N.guardL
  g2 : Made guardOdd 4 N.guardR
  leftCount : N.guardL.leaves=16
  rightCount : N.guardR.leaves=16
  root : RealGate N.guardL.value N.guardR.value guardOdd
  guardEq : N.guard=guardOdd
  x : N.X=X
  y : N.Y=Y
  z : N.Z=Z
  checks : N.tests=tests
  probes : ∀ s, N.probes s=request s.val

theorem canonical (m : Nat) : ∃ N : Net m, Canonical N := by
  obtain ⟨t,ht⟩ := Made.roots
  obtain ⟨l,r,hl,hr,nl,nr,ok⟩ := Made.guard_halves
  exact ⟨⟨t,l,r,guardOdd,X,Y,Z,tests,fun s => request s.val⟩,
    ht,hl,hr,nl,nr,ok,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

namespace Canonical

variable (h : Canonical N)
include h

theorem at_tree (j : Fin 7) : N.atTree j=(name j.val).value := (h.roots j).2.2

theorem first_side (i : Nat) : N.firstSide i=(leftLabel i).value := by
  rw [Net.firstSide,h.at_tree,h.at_tree,leftLabel]
  split <;> rfl

theorem next_side (i : Nat) : N.nextSide i=(rightLabel i).value := by
  rw [Net.nextSide,h.at_tree,h.at_tree,rightLabel]
  split <;> rfl

theorem pair_side (i : Nat) : N.pairSide i=(pairLabel i).value := by
  rw [Net.pairSide,h.at_tree,h.at_tree,pairLabel]
  split <;> rfl

theorem point (s : Assignment.Slot m) : N.inspected s=(name s.val).value := by
  rw [Net.inspected]
  split
  · exact h.at_tree _
  · rename_i hi
    have e : name s.val = .d := by unfold name; grind
    rw [h.checks,last_d,e]

theorem physical : Physical N where
  trees j := (h.roots j).1
  count j := (h.roots j).2.1
  g1 := h.g1
  g2 := h.g2
  leftCount := h.leftCount
  rightCount := h.rightCount
  root := by rw [h.guardEq];exact h.root
  init := by rw [h.x,start,h.at_tree];rfl
  makeX i _ := by rw [h.at_tree,h.next_side,h.x]; exact makeX i
  makeY i _ := by rw [h.at_tree,h.next_side,h.y]; exact makeY i
  makeZ i _ := by rw [h.first_side,h.next_side,h.z]; exact makeZ i
  test1 i _ := by
    rw [h.checks,h.x,h.y,h.at_tree,h.at_tree]
    exact test_one i
  test2 i _ := by
    rw [h.checks,h.y,h.z,h.pair_side,h.at_tree]
    exact test_two i
  test3 i _ := by
    rw [h.checks,h.x,h.z,h.at_tree]
    exact test_three i
  read s := by rw [h.guardEq,h.point,h.probes]; exact request_gate s.val
  demand := h.guardEq
  demands := h.probes

end Canonical

/-- Simultaneous physical witness for every number of rows. The last
    conjunct plugs directly into the previously verified lower theorem. -/
theorem feasible (m : Nat) : ∃ N : Net m, Physical N ∧ N.Realizes := by
  obtain ⟨N,w⟩ := canonical m
  exact ⟨N,w.physical,w.physical.realizes⟩

#print axioms feasible
end Fixed.Build
