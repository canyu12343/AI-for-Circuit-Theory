import DualBasic

/- Public interface between the incidence argument and the arithmetic
   plus finite-certificate part of the 3w−7 upper bound. -/
namespace Safe.Seven
open Safe.Dual Gap

abbrev Event := List Int × Int

def Single (x : Int) := ∃ k : Nat, x=2^k ∨ x= -(2^k)

structure Stage (w : Nat) (M J H a B C d b c η : Int) (p r s : Nat) : Prop where
  hw : 9≤w
  base : M=2^w
  high : 2^(3*w-7)≤H
  mid : M≤J
  top : J<H
  oj : IsOdd J
  oh : IsOdd H
  sa : Small M a
  sb : Small M B
  sc : Small M C
  sd : Small M d
  pp : 1≤p
  pr : 1≤r
  ps : 1≤s
  sb' : Signed b B
  sc' : Signed c C
  sign : η=1 ∨ η= -1
  eq1 : H=2^p*a+b
  eq2 : H=2^r*J+c
  eq3 : H+η*J=2^s*d

def Five (a B C d : Int) (forced : List Event) :=
  forced=[([a,B],C),([a,B],d)] ∨
  forced=[([C,a],B),([C],d)] ∨
  forced=[([d,a],B),([d],C)] ∨
  forced=[([C,B],a),([C],d)] ∨
  forced=[([d,B],a),([d],C)]

def Layout (J a B C d : Int) (basis : List Int) (forced : List Event) :=
  (basis=[a,B,C] ∧ forced=[([],d)]) ∨
  (basis=[a,B,d] ∧ forced=[([],C)]) ∨
  (∃ x y, basis=[x,y] ∧ Gate x y J ∧ Five a B C d forced)

def Goal (forced : List Event) (used : Int → Int → Prop) (y : Int) :=
  y∈forced.map Prod.snd ∨ ∃ x, used x y

structure History (J : Int) (T basis : List Int) (forced : List Event)
    (prior used : Int → Int → Prop) : Prop where
  irrefl : ∀ x, ¬prior x x
  trans : ∀ x y z, prior x y → prior y z → prior x z
  start : ∀ x∈basis, x∈T
  start_prior : ∀ x∈basis, ∀ y, Goal forced used y → prior x y
  fixed : ∀ e∈forced, e.2∈T ∧ ∀ x∈e.1, x∈T ∧ prior x e.2
  distinct : (forced.map Prod.snd).Nodup
  extra : ∀ x y, used x y → x∈T ∧ y∈T ∧ prior x y ∧ Gate x y J ∧ y∉forced.map Prod.snd

def Closed (T : List Int) (u v : Int) (known : Int → Prop) :=
  ∀ x y z, known x → known y → (z∈T ∨ z=u ∨ z=v) → Gate x y z → known z

def Rebuild (H : Int) (T basis : List Int) (forced : List Event)
    (prior used : Int → Int → Prop) :=
  ∃ u v : Int, Small H u ∧ Small H v ∧
    ∀ known : Int → Prop, known 1 → (∀ x∈basis, known x) → Closed T u v known →
    ∀ y, Goal forced used y → (∀ x, prior x y → known x) → known y

def Handles (M J H a B C d : Int) :=
  ∀ T : List Int, (∀ x∈T, Small M x) → 1∈T → a∈T → B∈T → C∈T → d∈T →
  ∀ (basis : List Int) (forced : List Event) (prior used : Int → Int → Prop),
    Layout J a B C d basis forced → History J T basis forced prior used →
    Rebuild H T basis forced prior used

def Classification :=
  ∀ {w : Nat} {M J H a B C d b c η : Int} {p r s : Nat},
    Stage w M J H a B C d b c η p r s →
    Single (b-c) ∨ Single (b+η*J) ∨
    (Gate a B J ∧ Gate B B C ∧ Gate a a d) ∨ Handles M J H a B C d

end Safe.Seven
