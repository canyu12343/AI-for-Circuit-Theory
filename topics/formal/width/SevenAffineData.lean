import SevenWide
namespace Safe.Seven.Mesh
open Gap Safe.Dual
variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

structure Aff where
  slope : Int
  bias : Int
  deriving Repr, DecidableEq

def Aff.eval (z : Aff) (X : Int) := z.slope * X + z.bias

structure Grid where
  a : Aff
  B : Aff
  C : Aff
  d : Aff
  rows : List (Aff × Aff)
  deriving Repr, DecidableEq

structure Instance (z : Grid) (w : Nat) (M J H a B C d : Int) : Prop where
  hw : 9≤w
  eqM : M=2^w
  mid : M≤J
  top : J<H
  oj : IsOdd J
  eqA : z.a.eval (2^(w-8))=a
  eqB : z.B.eval (2^(w-8))=B
  eqC : z.C.eval (2^(w-8))=C
  eqD : z.d.eval (2^(w-8))=d
  cover : ∀ x y, Small M x → Small M y → Gate x y J →
    ∃ p∈z.rows, Same (p.1.eval (2^(w-8))) (p.2.eval (2^(w-8))) x y
  gates : ∀ p∈z.rows, Gate (p.1.eval (2^(w-8))) (p.2.eval (2^(w-8))) J

def Universe (count : Nat) (grids : Nat → List Grid) :=
  ∀ {w p r s u h i τ : Nat} {M J H a B C d b c η f g q : Int},
    Frame w M J H a B C d b c η p r s u f h i q τ g → h≤4 →
    ∃ idx, idx<count ∧ ∃ z∈grids idx, Instance z w M J H a B C d

end Safe.Seven.Mesh
