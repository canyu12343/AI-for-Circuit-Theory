import Std

namespace Single

/-- An occurrence tree. Each internal node retains its physical gate index. -/
inductive Tree where
  | leaf (e:Nat)
  | join (gate:Nat) (left right:Tree)

/-- The exponent at each occurrence of the unit input, in left-to-right order. -/
def Tree.leaves : Tree → List Nat
  | .leaf e => [e]
  | .join _ l r => l.leaves ++ r.leaves

/-- In preorder, each non-leaf occurrence and its ordered list of exponents. -/
def Tree.trace : Tree → List (Nat × List Nat)
  | .leaf _ => []
  | .join i l r => (i,l.leaves ++ r.leaves) :: (l.trace ++ r.trace)

def Related (xs ys:List Nat) : Prop :=
  ∃ a b : Nat, xs.map (·+a) = ys.map (·+b)

structure Coherent (n:Nat) (q:Tree) : Prop where
  index : ∀ i xs, (i,xs) ∈ q.trace → i < n
  same : ∀ i xs ys, (i,xs) ∈ q.trace → (i,ys) ∈ q.trace → Related xs ys

inductive Perfect : Nat → Tree → Prop where
  | leaf {e:Nat} : Perfect 0 (.leaf e)
  | join {k i:Nat} {l r:Tree} :
      Perfect k l → Perfect k r → Perfect (k+1) (.join i l r)

end Single
