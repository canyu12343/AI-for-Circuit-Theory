import ExBase

/-!
Graph incidence vectors with the ground coordinate retained. The global
input vector is index i minus ground. In the small-width construction the
two additional public vectors can be represented as extra i minus ground
and index i minus extra i.
-/

namespace Excess

inductive Node (n : Nat)
  | ground
  | point (owner id : Nat)
  | index (i : Fin n)
  | extra (i : Fin n)
  deriving DecidableEq

abbrev Word (n : Nat) := Node n → Rat
abbrev Graph (n : Nat) := Node n → Node n → Prop

variable {n : Nat} {c : Nat} {u v w : Node n} {f : Word n} {G : Graph n}

def unit (u p : Node n) : Rat := if p = u then 1 else 0
def arc (u v : Node n) : Word n := fun p => unit u p - unit v p

theorem arc_left (h : u ≠ v) : arc u v u = 1 := by simp [arc, unit, h]; grind

theorem arc_right (h : u ≠ v) : arc u v v = -1 := by simp [arc, unit, Ne.symm h]; grind

theorem arc_out (a : w ≠ u) (b : w ≠ v) : arc u v w = 0 := by simp [arc, unit, a, b]; grind

theorem arc_sum (u v w p : Node n) : arc u v p - arc u w p = arc w v p := by
  unfold arc
  grind

theorem arc_rev (u v p : Node n) : arc u v p = -arc v u p := by
  unfold arc
  grind

def EndHere (c : Nat) (v : Node n) : Prop :=
  v = .ground ∨ ∃ j, v = .point c j

def Near (c : Nat) (v : Node n) : Prop :=
  EndHere c v ∨ ∃ i, v = .index i

def Symmetric (G : Graph n) : Prop := ∀ {u v}, G u v → G v u

def Via (G : Graph n) (u v : Node n) : Prop :=
  G u v ∨ ∃ w, G u w ∧ G w v

/-- Local input links are allowed to meet an index node. -/
def Internal (G : Graph n) (c : Nat) (f : Word n) : Prop :=
  ∃ u v, Near c u ∧ Near c v ∧ G u v ∧ f = arc u v

def Away (c : Nat) (f : Word n) : Prop := ∀ i, f (.point c i) = 0

/-- A single external parent is harmless unless it is a scalar multiple of
    a pure input. The latter possibility must be paid for. -/
def Shield (s : List (Fin n)) (c : Nat) (f : Word n) : Prop :=
  Away c f ∧ ∀ i (r : Rat), (∀ p, r * f p = arc (.index i) .ground p) → i ∈ s

def Admitted (s : List (Fin n)) (G : Graph n) (c : Nat) (f : Word n) : Prop :=
  Internal G c f ∨ Shield s c f

/-- Orient a nonzero incident arc at the chosen vertex. -/
theorem incident (sym : Symmetric G) (edge : Internal G c f) (nz : f u ≠ 0) :
    ∃ z, z ≠ u ∧ Near c z ∧ G u z ∧ ∀ p, f p = f u * arc u z p := by
  obtain ⟨a, d, la, ld, ad, rfl⟩ := edge
  by_cases ua : u = a
  · subst a
    have ne : u ≠ d := by intro e; subst d; unfold arc at nz; grind
    refine ⟨d, Ne.symm ne, ld, ad, ?_⟩
    intro p
    rw [arc_left ne, Rat.one_mul]
  · by_cases ud : u = d
    · subst d
      refine ⟨a, Ne.symm ua, la, sym ad, ?_⟩
      intro p
      rw [arc_right (Ne.symm ua), arc_rev a u p]
      grind
    · exact False.elim (nz (arc_out ua ud))

end Excess
