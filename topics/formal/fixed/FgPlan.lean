import FtTree
import FuGate

namespace Fixed.Low
open Ratios Probes

def pairBits (j : Axis) : List Nat :=
  if j=0 then [0,15,100,121] else if j=1 then [0,15,200,235]
  else [32668,32689,0,35]

def dBits (j : Axis) : List Nat :=
  if j=0 then [231,336] else if j=1 then [275,380] else [239,344]

def padBits (j : Axis) : List Nat :=
  if j=0 then [240,253,263,277,289,305,355,366,400,507]
  else if j=1 then [329,362,433,496,553,594,632,776,844,888]
  else [264,361,445,570,642,797,911,954,1010,1119]

def board (j : Axis) := pairBits j ++ dBits j ++ padBits j
def calTarget (j : Axis) := binary (board j)
def small (j : Axis) : Nat := if j=0 then 15 else if j=1 then 21 else 35
def unit (j : Axis) : Int := 1+2^(small j)
def mark : Int := 1+2^105
def ask (j : Nat) : Int := mark+2^(40000+j)*unit 0

abbrev Op := Int → Int → Int → Prop

def Full (G : Op) : Nat → Tree → Prop
  | 0, .one => True
  | k+1, .fork z l r => Full G k l ∧ Full G k r ∧ G l.value r.value z
  | _,_ => False

structure Pad where
  two : Tree
  eight : Tree
  mid : Int
  left : Int
  out : Int

structure Pad.Ready (p : Pad) (G : Op) (q d : Int) : Prop where
  tail : Full G 1 p.two
  oct : Full G 3 p.eight
  mid : G d p.two.value p.mid
  left : G q p.mid p.left
  out : G p.left p.eight.value p.out

def Pad.Hits (p : Pad) (v : Int) :=
  p.two.uses v ∨ p.eight.uses v ∨ v=p.mid ∨ v=p.left ∨ v=p.out

def Test (G : Op) (t : Block) (x y z d : Int) :=
  G x y t.left ∧ G z d t.right ∧ G t.left t.right t.last

structure Net where
  leaf : Axis → Int
  pair : Axis → Int
  d : Int
  pad : Axis → Pad
  X : Nat → Int
  Y : Nat → Int
  Z : Nat → Int
  tests : Nat → Axis → Block

namespace Net
variable (N : Net)
def b (i : Nat) := if i%2=0 then N.leaf 1 else N.leaf 2
def c (i : Nat) := if i%2=0 then N.leaf 2 else N.leaf 1
def alt (i : Nat) := if i%2=0 then N.pair 0 else N.pair 1

structure Run (G : Op) (m : Nat) : Prop where
  first : ∀ j, G 1 1 (N.leaf j)
  tag : G 1 1 N.d
  ab : G (N.leaf 0) (N.leaf 1) (N.pair 0)
  ac : G (N.leaf 0) (N.leaf 2) (N.pair 1)
  bc : G (N.leaf 1) (N.leaf 2) (N.pair 2)
  pads : ∀ j, (N.pad j).Ready G (N.pair j) N.d
  start : N.X 0 = N.pair 0
  makeX : ∀ i < m, G (N.leaf 0) (N.c i) (N.X (i+1))
  makeY : ∀ i < m, G (N.leaf 0) (N.c i) (N.Y i)
  makeZ : ∀ i < m, G (N.b i) (N.c i) (N.Z i)
  one : ∀ i < m, Test G (N.tests i 0) (N.X i) (N.Y i) (N.pair 2) N.d
  two : ∀ i < m, Test G (N.tests i 1) (N.Y i) (N.Z i) (N.alt i) N.d
  three : ∀ i < m, Test G (N.tests i 2) (N.X i) (N.Z i) (N.X (i+1)) N.d

def Hits (m : Nat) (v : Int) :=
  v=1 ∨ v=N.d ∨ (∃ j, v=N.leaf j ∨ v=N.pair j ∨ (N.pad j).Hits v) ∨
  (∃ i < m, v=N.X (i+1) ∨ v=N.Y i ∨ v=N.Z i ∨ ∃ j, (N.tests i j).uses v)

def Has (m : Nat) :=
  (∀ j, N.Hits m (calTarget j)) ∧ (∀ j < 3*m, N.Hits m (ask j))

def Bound (m w : Nat) :=
  ∀ v, N.Hits m v → Build.Odd v ∧ v.natAbs < 2^w

end Net
end Fixed.Low
