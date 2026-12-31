import Std

namespace Single.Square

/-- A linear family of triples. The first m triples are active.
    The first s slot indices include private slots and any padding.
    Pairwise intersections encode the graph. -/
structure Web where
  m : Nat
  s : Nat
  a : Nat → Nat
  b : Nat → Nat
  c : Nat → Nat
  proper : ∀v,v<m → a v<s ∧ b v<s ∧ c v<s ∧ [a v,b v,c v].Nodup
  linear : ∀u,u<m → ∀v,v<m → u≠v →
    ∀i,i∈[a u,b u,c u] → i∈[a v,b v,c v] →
    ∀j,j∈[a u,b u,c u] → j∈[a v,b v,c v] → i=j

namespace Web

def triple (W:Web) (v:Nat) := [W.a v,W.b v,W.c v]

def Adj (W:Web) (u v:Nat) :=
  u≠v ∧ ∃i,i∈W.triple u ∧ i∈W.triple v

def Free (W:Web) :=
  ∀u,u<W.m → ∀v,v<W.m → ∀w,w<W.m → ∀r,r<W.m →
    W.Adj u v → W.Adj u w → W.Adj u r →
    W.Adj v w → W.Adj v r → W.Adj w r → False

/-- A complete incidence-preserving realization of the prescribed
    parallelograms as positions of nonzero bits. -/
structure Realized (W:Web) (t:List Nat) (F:Nat→List Nat) : Prop where
  len : t.length=W.s+W.m
  zero : 0∈t
  spaced : t.Pairwise (fun i j=>i+2≤j ∨ j+2≤i)
  small : ∀x,x∈t → x≤9*t.length^4
  block : ∀v,v<W.m → ∃a b c d,F v=[a,b,c,d] ∧ a+b=c+d ∧
    (F v).Nodup ∧ F v⊆t
  equal : ∀x,x∈t → ∀y,y∈t → ∀z,z∈t → ∀w,w∈t → x+y=z+w →
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) ∨
      ∃v,v<W.m ∧ [x,y,z,w].Nodup ∧ [x,y,z,w]⊆F v
  linear : ∀u,u<W.m → ∀v,v<W.m → u≠v →
    ∀i,i∈F u → i∈F v → ∀j,j∈F u → j∈F v → i=j
  overlap : ∀u,u<W.m → ∀v,v<W.m → u≠v →
    (W.Adj u v ↔ ∃x,x∈F u ∧ x∈F v)

end Web
end Single.Square
