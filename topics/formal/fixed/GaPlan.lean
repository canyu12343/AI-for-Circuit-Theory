import FgPlan

namespace Fixed.Tri
open Ratios
open Probes (Block)
open Low (Op)

def Q : Nat := 256
def g₁ : Nat := Q
def g₂ : Nat := 3*Q
def c : Nat := 7*Q
def r : Nat := 10*Q
def e (i : Nat) : Nat := (40+i)*Q
def B₀ (m : Nat) : Nat := (50+m)*Q
def B (m : Nat) : Nat := (2000+1000*m)*Q
def start (m : Nat) : Nat := 1000*B m
def d (m j : Nat) : Nat := (100+100*m+28*(j/2)+14*(1-j%2))*Q
def h (m j : Nat) : Nat := (500+300*m+j)*Q
def s (m j : Nat) : Nat := (1000+500*m+2*j)*Q
def F (p : Nat) : Int := 1+2^p

def owner (t : Nat) : Nat :=
  if t<7 then 0 else if t<12 then 1 else if t<15 then 2 else (t-15)/2+3
def seed (m a : Nat) : Nat :=
  if a=0 then g₁ else if a=1 then g₂ else if a=2 then start m else h m (a-3)
def p (m t : Nat) := seed m (owner t)
def z (m t k : Nat) := 3^k*(4*start m)+4*(k+1)*t*Q
def cal (m t : Nat) := [0,p m t,z m t 0,z m t 1,z m t 2,z m t 3,z m t 4,z m t 5]
def link (i : Nat) := [0,g₁,r,r+g₂,e i,e i+c]
def ask (m j : Nat) := [0,d m j,s m j,s m j+h m j]
def C (m t : Nat) := binary (cal m t)
def P (i : Nat) := binary (link i)
def T (m j : Nat) := binary (ask m j)

structure Panel where
  f : Int
  g : Int
  k : Int
  left : Int
  right : Int
  out : Int

structure Panel.Run (A : Panel) (G : Op) (a : Int) : Prop where
  one : G 1 1 A.f
  two : G 1 1 A.g
  three : G 1 1 A.k
  l : G a A.f A.left
  r : G A.g A.k A.right
  o : G A.left A.right A.out

def Panel.Hits (A : Panel) (v : Int) :=
  v=A.f ∨ v=A.g ∨ v=A.k ∨ v=A.left ∨ v=A.right ∨ v=A.out

structure Net where
  S : Nat → Int
  X : Nat → Int
  Y : Nat → Int
  pad : Nat → Panel
  R : Int
  L : Nat → Int
  Z : Nat → Int
  test : Nat → Block

namespace Net
variable (N : Net)

structure Run (G : Op) (m : Nat) : Prop where
  source : ∀ a<2*m+3, G 1 1 (N.S a)
  beginX : N.X 0=N.S 2
  install : ∀ t<4*m+15, (N.pad t).Run G (N.S (owner t))
  shared : G (N.S 0) (N.S 1) N.R
  newY : ∀ i<m, G 1 1 (N.Y i)
  newX : ∀ i<m, G 1 1 (N.X (i+1))
  pair : ∀ i<m, G (N.X i) (N.Y i) (N.L i)
  lock : ∀ i<m, G N.R (N.L i) (N.Z i)
  even : ∀ i<m, Low.Test G (N.test (2*i)) (N.X i) (N.X i) (N.X (i+1)) (N.S (2*i+3))
  odd : ∀ i<m, Low.Test G (N.test (2*i+1)) (N.Y i) (N.Y i) (N.X (i+1)) (N.S (2*i+1+3))

def Hits (m : Nat) (v : Int) :=
  v=1 ∨ v=N.R ∨ (∃ a<2*m+3,v=N.S a) ∨ (∃ t<4*m+15,(N.pad t).Hits v) ∨
    (∃ i<m,v=N.Y i ∨ v=N.X (i+1) ∨ v=N.L i ∨ v=N.Z i) ∨
    ∃ j<2*m,(N.test j).uses v

def Has (m : Nat) :=
  (∀ t<4*m+15,N.Hits m (C m t)) ∧ (∀ i<m,N.Hits m (P i)) ∧ (∀ j<2*m,N.Hits m (T m j))

def Bound (m w : Nat) :=
    ∀ v, N.Hits m v → Build.Odd v ∧ v.natAbs < 2^w

end Net
end Fixed.Tri
