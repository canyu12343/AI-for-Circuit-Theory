import FtTree

namespace Fixed.Probes
open Ratios Four.Power
variable {m : Nat}

structure Net (m : Nat) where
  trees : Fin 7 → Tree
  guardL : Tree
  guardR : Tree
  guard : Int
  X : Nat → Int
  Y : Nat → Int
  Z : Nat → Int
  tests : Nat → Axis → Block
  probes : Assignment.Slot m → Int

namespace Net
variable (N : Net m)
def atTree (j : Fin 7) := (N.trees j).value
def firstSide (i : Nat) := if i%2=0 then N.atTree 1 else N.atTree 2
def nextSide (i : Nat) := if i%2=0 then N.atTree 2 else N.atTree 1
def pairSide (i : Nat) := if i%2=0 then N.atTree 3 else N.atTree 4

def inspected (s : Assignment.Slot m) : Int :=
  if h : s.val < 7 then N.atTree ⟨s.val,h⟩
  else (N.tests ((s.val-7)/3) ⟨(s.val-7)%3,by omega⟩).last

theorem finalProbe (i : Fin m) (j : Axis) :
    N.inspected (lastSlot i j) = (N.tests i.val j).last := by
  unfold inspected lastSlot
  simp only [show ¬ 7+3*i.val+j.val<7 by omega,dite_false]
  rw [show (7+3*i.val+j.val-7)/3=i.val by omega]
  have q : (⟨(7+3*i.val+j.val-7)%3,by omega⟩ : Axis) = j := Fin.ext (by simp;omega)
  rw [q]

/-- Coverage of the original outputs. They may occur at any vertex,
    including a non-root vertex of any initial tree or inside a test. -/
def Hits (v : Int) :=
  v=N.guard ∨ (∃ j, v=N.probes j) ∨ N.guardL.uses v ∨ N.guardR.uses v ∨
  (∃ j, (N.trees j).uses v) ∨
  (∃ i < m, v=N.X (i+1) ∨ v=N.Y i ∨ v=N.Z i ∨ ∃ j, (N.tests i j).uses v)

/-- Initial trees may have any shapes with the given leaf counts.
    Relaxing the physical gate operations can only strengthen a lower bound. -/
structure Realizes : Prop where
  trees : ∀ j, (N.trees j).built
  count : ∀ j, (N.trees j).leaves = (name j.val).need
  g1 : N.guardL.built
  g2 : N.guardR.built
  leftCount : N.guardL.leaves=16
  rightCount : N.guardR.leaves=16
  root : Gate N.guardL.value N.guardR.value N.guard
  init : N.X 0 = N.atTree 3
  makeX : ∀ i < m, Gate (N.atTree 0) (N.nextSide i) (N.X (i+1))
  makeY : ∀ i < m, Gate (N.atTree 0) (N.nextSide i) (N.Y i)
  makeZ : ∀ i < m, Gate (N.firstSide i) (N.nextSide i) (N.Z i)
  test1 : ∀ i < m, (N.tests i 0).holds (N.X i) (N.Y i) (N.atTree 5) (N.atTree 6)
  test2 : ∀ i < m, (N.tests i 1).holds (N.Y i) (N.Z i) (N.pairSide i) (N.atTree 6)
  test3 : ∀ i < m, (N.tests i 2).holds (N.X i) (N.Z i) (N.X (i+1)) (N.atTree 6)
  read : ∀ s, Gate N.guard (N.inspected s) (N.probes s)
  demand : N.Hits guardOdd
  demands : ∀ s : Assignment.Slot m, N.Hits (request s.val)

end Net
end Fixed.Probes
