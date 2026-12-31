import ExWire

/-!
A topologically numbered monotone circuit for each copy. Both inputs
of an OR or an AND may have the same source number. An OR with the same
source and the same wire data twice represents a unary wire.
-/

namespace Excess.Construction

inductive Tile (n : Nat)
  | input (i : Fin n) (feedback : Wire)
  | join (a f : Nat) (left right : Wire)
  | meet (a f u v : Nat) (left right : Wire) (path : Path)

variable {n : Nat}

def Tile.evaluate (s : List (Fin n)) (truth : Nat → Prop) : Tile n → Prop
  | .input i _ => i ∈ s
  | .join a f _ _ => truth a ∨ truth f
  | .meet a f _ _ _ _ _ => truth a ∧ truth f

def Tile.valid (xs : List Nat) (extra : Fin n → Nat) (x : Nat → Nat)
    (out j : Nat) : Tile n → Prop
  | .input i back => Move xs (extra i) (x j) ∧ Link xs out (x j) back
  | .join a f left right =>
    a < j ∧ f < j ∧ Link xs (x a) (x j) left ∧ Link xs (x f) (x j) right
  | .meet a f u v left right path =>
    a < j ∧ f < j ∧ Link xs (x a) u left ∧ Link xs (x f) v right ∧ Chain xs u v (x j) path

def Tile.inside (z : Nat) : Tile n → Prop
  | .input _ back => Piece back z
  | .join _ _ left right => Piece left z ∨ Piece right z
  | .meet _ _ u v left right path =>
    z = u ∨ z = v ∨ Piece left z ∨ Piece right z ∨ ∃ i, z = path i

structure Wiring (n : Nat) where
  size : Nat
  output : Nat
  tile : Nat → Nat → Tile n
  line : Nat → Nat → Nat
  extra : Fin n → Nat
  truth : List (Fin n) → Nat → Nat → Prop

/-- Local obligations for the constructive side. The only independent
    derivations are public labels and the individual activated inputs.
    No order for computing all remaining requests is supplied. -/
structure Wired (b : Board n) (w : Nat) (D : Wiring n) : Prop where
  output_lt : D.output < D.size
  finish : ∀ c, c < copies n → D.line c D.output = b.finish c
  valid : ∀ c, c < copies n → ∀ j, j < D.size →
    Tile.valid b.targets D.extra (D.line c) (b.finish c) j (D.tile c j)
  values : ∀ s c, c < copies n → ∀ j, j < D.size →
    (D.truth s c j ↔ Tile.evaluate s (D.truth s c) (D.tile c j))
  answer : ∀ s c, c < copies n → (D.truth s c D.output ↔ b.accepts s)
  extra : ∀ i, D.extra i ≠ 1 ∧ D.extra i < 2^w ∧
    Can (D.extra i :: b.targets) (D.extra i)
  fit : ∀ x ∈ b.targets, x < 2^w
  inventory : ∀ z ∈ b.targets, Can b.targets z ∨
    ∃ c, c < copies n ∧ ∃ j, j < D.size ∧
      (z = D.line c j ∨ Tile.inside z (D.tile c j))

variable {xs ys : List Nat} {s : List (Fin n)} {f : Nat → Prop}
  {j out : Nat} {extra : Fin n → Nat} {x : Nat → Nat} {op : Tile n}

theorem Tile.all (valid : Tile.valid xs extra x out j op)
    (prev : ∀ a, a < j → f a) : Tile.evaluate (List.finRange n) f op := by
  cases op with
  | input i => exact List.mem_finRange i
  | join a b => exact Or.inl (prev a valid.1)
  | meet a b => exact ⟨prev a valid.1, prev b valid.2.1⟩

/-- Forward evaluation of just those gates that are true. -/
theorem Tile.forward (valid : Tile.valid xs extra x out j op) (sub : xs ⊆ ys)
    (seed : ∀ i ∈ s, Can ys (extra i)) (prev : ∀ a, a < j → f a → Can ys (x a))
    (active : Tile.evaluate s f op) : Can ys (x j) := by
  cases op with
  | input i => exact valid.1.go sub (seed i active)
  | join a b =>
    rcases active with ha | hb
    · exact (valid.2.2.1.go sub (prev a valid.1 ha)).1
    · exact (valid.2.2.2.go sub (prev b valid.2.1 hb)).1
  | meet a b =>
    have left := (valid.2.2.1.go sub (prev a valid.1 active.1)).1
    have right := (valid.2.2.2.1.go sub (prev b valid.2.1 active.2)).1
    exact (valid.2.2.2.2.go sub left right).1

/-- Once the output has been reached, feedback makes every input ready.
    The second traversal must also supply the hidden wire labels. -/
theorem Tile.complete (valid : Tile.valid xs extra x out j op) (sub : xs ⊆ ys)
    (back : Can ys out) (prev : ∀ a, a < j → Can ys (x a)) :
    Can ys (x j) ∧ ∀ z, Tile.inside z op → Can ys z := by
  cases op with
  | input => exact valid.2.go sub back
  | join a b =>
    obtain ⟨dest, left⟩ := valid.2.2.1.go sub (prev a valid.1)
    obtain ⟨_, right⟩ := valid.2.2.2.go sub (prev b valid.2.1)
    exact ⟨dest, fun z h => Or.elim h (left z) (right z)⟩
  | meet a b =>
    obtain ⟨u, left⟩ := valid.2.2.1.go sub (prev a valid.1)
    obtain ⟨v, right⟩ := valid.2.2.2.1.go sub (prev b valid.2.1)
    obtain ⟨dest, middle⟩ := valid.2.2.2.2.go sub u v
    refine ⟨dest, ?_⟩
    intro z h
    rcases h with rfl | rfl | hl | hr | ⟨i, rfl⟩
    · exact u
    · exact v
    · exact left z hl
    · exact right z hr
    · exact middle i

end Excess.Construction
