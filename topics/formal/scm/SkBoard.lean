import SkTree
namespace Single

def Apart (xs ys : List Nat) : Prop := ∀ x ∈ xs, x ∉ ys

structure Board where
  valid : Nat → Prop
  anchor : Nat → Bool
  hit : Nat → Nat → Prop
  choose : ∀ x, valid x → anchor x = true → ∃ v, hit x v

namespace Board
variable (B : Board)
def Good (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, B.valid x

def Star (xs : List Nat) : Prop :=
  ∃ v, ∀ x ∈ xs, B.anchor x = true ∧ B.hit x v

def Duo (xs : List Nat) (v : Nat) : Prop :=
  xs.length = 2 ∧ (∃ x ∈ xs, B.anchor x = true) ∧
    ∀ x ∈ xs, B.anchor x = true → B.hit x v

/-- The geometric input to the covering argument. -/
def Separates : Prop :=
  ∀ (xs ys : List Nat), B.Good xs → B.Good ys →
    2 ≤ xs.length → 2 ≤ ys.length → Apart xs ys → Related xs ys →
    B.Star xs ∨ B.Star ys ∨
      ∃ v, ∀ (zs : List Nat), B.Good zs → Related xs zs → B.Duo zs v

end Board
end Single
