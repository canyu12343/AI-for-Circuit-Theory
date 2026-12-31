import Std

/-!
A finite certificate for the wire gadgets. Each role and its Boolean
value determines a colour. Colour 0 is ground. The table of masks is a
witness, not trusted data. Every edge of every permitted gadget is
checked against it by ordinary kernel computation.
-/

namespace Excess.Palette

inductive Dest
  | main
  | first
  | second

inductive Flow
  | off
  | incomingFalse
  | on

def Flow.num : Flow → Nat
  | .off => 0
  | .incomingFalse => 1
  | .on => 2

def Flow.before : Flow → Bool
  | .off => false
  | .incomingFalse => false
  | .on => true

def Flow.after : Flow → Bool
  | .off => false
  | .incomingFalse => true
  | .on => true

/-- A wire valuation is precisely one of the three implications. -/
theorem flow_of_implication (x y : Bool) (imp : x = true → y = true) :
    ∃ f : Flow, f.before = x ∧ f.after = y := by
  cases x <;> cases y
  · exact ⟨.off, rfl, rfl⟩
  · exact ⟨.incomingFalse, rfl, rfl⟩
  · exact False.elim (by have := imp rfl; contradiction)
  · exact ⟨.on, rfl, rfl⟩

def Dest.num : Dest → Nat
  | .main => 0
  | .first => 1
  | .second => 2

def main (x : Bool) := 1 + x.toNat
def globalInput (x : Bool) := 3 + x.toNat
def detour (x : Bool) := 5 + x.toNat

def dest : Dest → Bool → Nat
  | .main, x => main x
  | .first, x => 7 + x.toNat
  | .second, x => 9 + x.toNat

def startC (f : Flow) (direct : Bool) := 11 + 2*f.num + direct.toNat
def startD (f : Flow) (direct : Bool) := 17 + 2*f.num + direct.toNat
def wireZ (y : Bool) := 23 + y.toNat
def portZ (p q : Bool) := 25 + 2*p.toNat + q.toNat
def slotT (y : Bool) := 29 + y.toNat
def slotU (y : Bool) := 31 + y.toNat
def slotV (role : Dest) (y : Bool) := 33 + 2*role.num + y.toNat
def slotA (y : Bool) := 39 + y.toNat

structure Stripe where
  src : Nat
  dst : Nat
  lit : Bool

/-- For the path c,d,z,t,u,v,a,Y list seven adjacent differences, six
    differences at distance two, the public a and the destination Y. -/
def chain (c d z : Nat) (role : Dest) (y : Bool) : List Stripe :=
  let t := slotT y
  let u := slotU y
  let v := slotV role y
  let a := slotA y
  let last := dest role y
  [⟨0, a, true⟩, ⟨0, last, y⟩,
   ⟨c,d,y⟩, ⟨d,z,y⟩, ⟨z,t,y⟩, ⟨t,u,y⟩, ⟨u,v,y⟩, ⟨v,a,y⟩, ⟨a,last,y⟩,
   ⟨c,z,true⟩, ⟨d,t,true⟩, ⟨z,u,true⟩, ⟨t,v,true⟩, ⟨u,a,true⟩, ⟨v,last,true⟩]

def wire (f : Flow) (direct : Bool) (role : Dest) : List Stripe :=
  let x := f.before
  let c := startC f direct
  let d := startD f direct
  let r := detour x
  let src := main x
  [⟨0,src,x⟩, ⟨0,r,x⟩, ⟨0,c,x⟩, ⟨0,d,x⟩,
   ⟨src,if direct then c else d,true⟩,
   ⟨src,r,true⟩, ⟨r,if direct then d else c,true⟩] ++
   chain c d (wireZ f.after) role f.after

def conjunction (p q : Bool) : List Stripe :=
  let c := dest .first p
  let d := dest .second q
  [⟨0,c,p⟩, ⟨0,d,q⟩] ++ chain c d (portZ p q) .main (p && q)

def input (x : Bool) : List Stripe :=
  [⟨0,globalInput x,x⟩, ⟨0,main x,x⟩, ⟨main x,globalInput x,true⟩]

/-- Bit j in mask i records a possible true edge from colour i to j.
    False edges must have disjoint masks at their two endpoints. -/
def mask : Nat → Nat
  | 0 => 1649273832788
  | 1 => 8590610472
  | 2 => 1116693659729
  | 3 => 2
  | 4 => 5
  | 5 => 1320962
  | 6 => 4227077
  | 7 => 34460401664
  | 8 => 1168633758721
  | 9 => 137975824384
  | 10 => 1376268583169
  | 11 => 8388640
  | 12 => 8388610
  | 13 => 17301536
  | 14 => 17825794
  | 15 => 18874433
  | 16 => 20971525
  | 17 => 536870914
  | 18 => 536870944
  | 19 => 1090527234
  | 20 => 1090535456
  | 21 => 1090551813
  | 22 => 1090584641
  | 23 => 2147489792
  | 24 => 5376696320
  | 25 => 2147483776
  | 26 => 2147483776
  | 27 => 2147483904
  | 28 => 5368710400
  | 29 => 180389021184
  | 30 => 365365298176
  | 31 => 549999083520
  | 32 => 1461647835136
  | 33 => 536870914
  | 34 => 1104880336900
  | 35 => 536871040
  | 36 => 1104880337152
  | 37 => 536871424
  | 38 => 1104880337920
  | 39 => 2147483649
  | 40 => 365072221445
  | _ => 0

def check (a : Stripe) : Bool :=
  if a.lit then (mask a.src).testBit a.dst && (mask a.dst).testBit a.src
  else (mask a.src &&& mask a.dst) == 0

theorem input_ok (x : Bool) : (input x).all check = true := by
  cases x <;> decide

theorem conjunction_ok (p q : Bool) : (conjunction p q).all check = true := by
  cases p <;> cases q <;> decide

theorem wire_ok (f : Flow) (direct : Bool) (role : Dest) :
    (wire f direct role).all check = true := by
  cases f <;> cases direct <;> cases role <;> decide

inductive Member (a : Stripe) : Prop
  | variableEdge {x} : a ∈ input x → Member a
  | andEdge {p q} : a ∈ conjunction p q → Member a
  | link {f direct role} : a ∈ wire f direct role → Member a

theorem Member.checked {a : Stripe} (m : Member a) : check a = true := by
  cases m with
  | variableEdge h => exact List.all_eq_true.mp (input_ok _) _ h
  | andEdge h => exact List.all_eq_true.mp (conjunction_ok _ _) _ h
  | link h => exact List.all_eq_true.mp (wire_ok _ _ _) _ h

end Excess.Palette
