import FtBound
namespace Fixed.Probes
open Ratios

/-- Explicit initial binary tree. Internal labels are chosen by the
    realization. Leaves all read the common input 1. -/
inductive Tree where
  | one
  | fork (out : Int) (l r : Tree)

namespace Tree
def value : Tree → Int
  | one => 1
  | fork z _ _ => z

def leaves : Tree → Nat
  | one => 1
  | fork _ l r => l.leaves+r.leaves

def built : Tree → Prop
  | one => True
  | fork z l r => l.built ∧ r.built ∧ Gate l.value r.value z

def uses (x : Int) : Tree → Prop
  | one => x=1
  | fork z l r => x=z ∨ uses x l ∨ uses x r

/-- A tree of prescribed capacity gives the same bound for the
    expansion of every one of its internal values. -/
theorem expand {t : Tree} (ok : t.built) : Budget t.value t.leaves ∧
    ∀ x, t.uses x → Budget x t.leaves := by
  induction t with
  | one =>
    refine ⟨Budget.one,fun x h => ?_⟩
    change x=1 at h
    rw [h];exact Budget.one
  | fork z l r ih jh =>
    obtain ⟨bl,br,gate⟩ := ok
    obtain ⟨ul,vl⟩ := ih bl
    obtain ⟨ur,vr⟩ := jh br
    have bz := Budget.gate gate ul ur
    refine ⟨bz,fun x h => ?_⟩
    rcases h with rfl|e|e
    · exact bz
    · exact (vl _ e).weaken (Nat.le_add_right _ _)
    · exact (vr _ e).weaken (Nat.le_add_left _ _)

end Tree

/-- Data for a single three-gate test. -/
structure Block where
  left : Int
  right : Int
  last : Int

def Block.holds (t : Block) (x y z d : Int) : Prop :=
  Gate x y t.left ∧ Gate z d t.right ∧ Gate t.left t.right t.last

def Block.uses (t : Block) (v : Int) := v=t.left ∨ v=t.right ∨ v=t.last

theorem Block.checked {x y z d : Int} {t : Block} (h : t.holds x y z d) :
    Checked x y z d t.last := ⟨_,_,h⟩

theorem Block.expand {x y z d : Int} {t : Block} (h : t.holds x y z d)
    (a : Budget x 6) (b : Budget y 6) (c : Budget z 6) (e : Budget d 8)
    {v : Int} (u : t.uses v) : Budget v 26 := by
  have p := Budget.gate h.1 a b
  have q := Budget.gate h.2.1 c e
  rcases u with rfl|rfl|rfl
  · exact p.weaken (by decide)
  · exact q.weaken (by decide)
  · exact Budget.gate h.2.2 p q

end Fixed.Probes
