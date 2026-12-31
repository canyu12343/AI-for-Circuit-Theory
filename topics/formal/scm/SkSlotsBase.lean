import SkBoard
namespace Single.Board
/-- A selected vertex offers a private, non-anchor mate for every edge anchor it covers. -/
structure Slots (B : Board) (t : List Nat) (gap : Nat → Nat) : Prop where
  mate : ∀ x ∈ t, B.anchor x = true → ∀ v, B.hit x v →
    x + gap v ∈ t ∧ B.anchor (x + gap v) = false
  apart : ∀ x ∈ t, B.anchor x = true → ∀ y ∈ t, B.anchor y = true →
    ∀ v w, B.hit x v → B.hit y w → x + gap v = y + gap w → x = y
end Single.Board
