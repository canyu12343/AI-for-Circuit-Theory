import FtDepth
namespace Fixed.Probes
open Four.Power Ratios

theorem AtDepth.pad {n d : Nat} {x : Int} (h : AtDepth d x) (s : d ≤ n) :
    AtDepth n x := by
  induction h generalizing n with
  | root => exact .root
  | node _ _ op ih jh =>
    cases n with
    | zero => omega
    | succ n => exact .node (ih (by omega)) (jh (by omega)) op

theorem Block.level {x y z w : Int} {t : Block} (h : t.holds x y z w)
    (p : AtDepth 3 x) (q : AtDepth 3 y) (r : AtDepth 3 z) (s : AtDepth 3 w) :
    AtDepth 5 t.last :=
  .node (.node p q h.1) (.node r s h.2.1) h.2.2

theorem treeLevel {c : Int} {n : Nat} {t : Tree} (h : Build.Made c n t) :
    AtDepth n t.value := by
  induction h with
  | leaf => exact .root
  | fork _ _ _ op _ ih jh => exact .node ih jh op.gate

namespace Net
variable {m : Nat} {N : Net m} (p : Build.Physical N)
include p

theorem childLevel (i : Nat) (hi : i < m) :
    AtDepth 3 (N.X (i+1)) ∧ AtDepth 3 (N.Y i) ∧ AtDepth 3 (N.Z i) := by
  have left : AtDepth 2 (N.firstSide i) := by
    unfold firstSide
    split
    · exact treeLevel (p.trees 1)
    · exact treeLevel (p.trees 2)
  have right : AtDepth 2 (N.nextSide i) := by
    unfold nextSide
    split
    · exact treeLevel (p.trees 2)
    · exact treeLevel (p.trees 1)
  exact ⟨.node (treeLevel (p.trees 0)) right (p.makeX i hi).gate,
    .node (treeLevel (p.trees 0)) right (p.makeY i hi).gate,
    .node left right (p.makeZ i hi).gate⟩

theorem testLevel (i : Nat) (hi : i < m) (j : Axis) :
    AtDepth 5 (N.tests i j).last := by
  obtain ⟨x,y,z⟩ := childLevel p i hi
  have prev : AtDepth 3 (N.X i) := by
    cases i with
    | zero => rw [p.init];exact treeLevel (p.trees 3)
    | succ i => exact (childLevel p i (by omega)).1
  have pair : AtDepth 3 (N.pairSide i) := by
    unfold pairSide
    split
    · exact treeLevel (p.trees 3)
    · exact treeLevel (p.trees 4)
  have d : AtDepth 3 (N.atTree 6) := treeLevel (p.trees 6)
  rcases ((show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) j) with rfl|rfl|rfl
  · exact Block.level (p.realizes.test1 i hi) prev y (treeLevel (p.trees 5)) d
  · exact Block.level (p.realizes.test2 i hi) y z pair d
  · exact Block.level (p.realizes.test3 i hi) prev z x d

theorem inspectionLevel (s : Assignment.Slot m) : AtDepth 5 (N.inspected s) := by
  unfold inspected
  split
  · rename_i hs
    exact (treeLevel (p.trees ⟨s.val,hs⟩)).pad (by cases name s.val <;> decide)
  exact testLevel p _ (by omega) _

theorem six (s : Assignment.Slot m) : AtDepth 6 (request s.val) := by
  have g : AtDepth 5 N.guard := .node (treeLevel p.g1) (treeLevel p.g2) p.root.gate
  rw [←p.demands s]
  exact .node g (inspectionLevel p _) (p.read s).gate

end Net
end Fixed.Probes
