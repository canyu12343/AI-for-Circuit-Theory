import SevenAffineData
namespace Safe.Seven.Mesh
open Gap Safe.Dual
variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

structure Key where
  h : Nat
  i : Nat
  j : Nat
  g : Int
  q : Int
  η : Int
  deriving Repr, DecidableEq

def qSize (i:Nat) : Nat := 2^(max 1 i)
def gSize (h:Nat) : Nat := 2^(h-1)-1
def count : Nat := 1364

/-- Mixed-radix decoder for one fixed pair (h,i). -/
def unpack (h i n:Nat) : Key :=
  let nq:=n/2
  let ng:=nq/qSize i
  ⟨h,i,ng/gSize h+1,3+2*((ng%gSize h:Nat):Int),1-(qSize i:Int)+2*((nq%qSize i:Nat):Int),
    if n%2=0 then -1 else 1⟩

def key (n:Nat) : Key :=
  if n<28 then unpack 2 0 n else
  if n<52 then unpack 2 1 (n-28) else
  if n<92 then unpack 2 2 (n-52) else
  if n<156 then unpack 2 3 (n-92) else
  if n<252 then unpack 2 4 (n-156) else
  if n<336 then unpack 3 0 (n-252) else
  if n<408 then unpack 3 1 (n-336) else
  if n<528 then unpack 3 2 (n-408) else
  if n<720 then unpack 3 3 (n-528) else
  if n<916 then unpack 4 0 (n-720) else
  if n<1084 then unpack 4 1 (n-916) else
  unpack 4 2 (n-1084)

/-- Odd part of 2^n*g*X+b for odd g and X a positive even power of two.
    In the nonzero-bias case we require |b|<2^(n+1). -/
def carve : Nat→Int→Int→Aff
  | 0,g,b => if b=0 then ⟨0,g⟩ else ⟨g,b⟩
  | n+1,g,b => if b%2=1 then ⟨2^(n+1)*g,b⟩ else carve n g (b/2)

def unsigned (v:Aff) : Aff :=
  if v.eval 64<0 then ⟨-v.slope,-v.bias⟩ else v

def ltBound (v:Aff) (s:Int) : Bool := decide (v.slope<s ∨ v.eval 2<2*s)
def gtBound (v:Aff) (s:Int) : Bool := decide (s<v.slope ∨ 2*s<v.eval 2)

def Key.first (k:Key) : Aff := ⟨2^(8-k.j)*k.g,-(k.η*k.q)⟩
def Key.second (k:Key) (f:Int) : Aff := unsigned ⟨2^(8-k.i)*k.q,-(k.η*f)⟩
def Key.third (k:Key) (f:Int) : Aff :=
  unsigned ⟨2^(8-k.i)*k.q-2^(8-k.h)*f,-(k.η*f)⟩
def Key.last (k:Key) : Aff := carve ((k.j-k.h)+(8-k.j)) k.g
  (2^(k.j-k.h)*(-(k.η*k.q))+k.η*(2^(k.h-k.j)*k.g))
def Key.z (k:Key) (t:Int) : Aff :=
  carve ((6-k.h-k.i)+(8-k.j)) k.g (D k.h k.i*(-(k.η*k.q))+t)
def Key.l (k:Key) (f t:Int) : Aff := unsigned ⟨-(2^(8-(6-k.h))*t),f⟩

def Key.row (k:Key) (f t:Int) := (k.z t,k.l f t)
def rowTest (p:Aff×Aff) : Bool := ltBound p.1 256 && ltBound p.2 256
def ts (h:Nat) : List Int :=
  let b:Nat:=2^(6-h)
  (List.range (2*b+1)).map (fun n:Nat=>(n:Int)-b)
def Key.rows (k:Key) (f:Int) : List (Aff×Aff) :=
  ((ts k.h).map (k.row f)).filter rowTest
def Key.grid (k:Key) (f:Int) : Grid := ⟨k.first,k.second f,k.third f,k.last,k.rows f⟩

def fs (h:Nat) : List Int :=
  let b:Nat:=2^(h+1)
  ((List.range b).map (fun n:Nat=>1-(b:Int)+2*n)).filter (fun x=>decide (x≤-3 ∨ 3≤x))

def Key.aTest (k:Key) : Bool :=
  ltBound k.first 256 && gtBound ⟨D k.h k.i*k.first.slope,D k.h k.i*k.first.bias⟩ 128 &&
    ltBound k.last 256

def Key.bcTest (k:Key) (f:Int) : Bool :=
  ltBound (k.second f) 256 && ltBound (k.third f) 256

def Key.all (k:Key) : List Grid :=
  if k.aTest then ((fs k.h).filter k.bcTest).map k.grid else []

def grids (idx:Nat) : List Grid := (key idx).all

end Safe.Seven.Mesh
