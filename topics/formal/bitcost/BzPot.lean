import BzData
/- A second potential on the tight edges lower-bounds the depth of
   every graph attaining the cut bound. Tight edges also have r=0. -/
namespace WordBits.Lowpass
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def strengthened (q:Int→Int) (us:List Cut) (s:Int→Nat) (c:Cell) : Bool :=
  bound q us c && decide (q c.z+contributions us c<offset c ∨
    (c.r=0 ∧ s c.z≤max (s c.x) (s c.y)+1))

theorem join {x:Int} {xs:List Int} {p:Int→Bool}
    (a:p x=true) (b:xs.all p=true) : (x::xs).all p=true:=by
  rw [List.all_cons,a,b]
  rfl

def eta25 (z:Int) : Nat :=
  if z=5 then 1 else
  if z=7 then 8 else
  if z=13 then 2 else
  if z=17 then 1 else
  if z=19 then 6 else
  if z=21 then 2 else
  if z=27 then 7 else
  if z=41 then 2 else
  if z=43 then 8 else
  if z=45 then 3 else
  if z=53 then 3 else
  if z=61 then 4 else
  if z=79 then 8 else
  if z=93 then 5 else
  if z=101 then 3 else
  if z=103 then 5 else
  if z=113 then 9 else
  if z=133 then 2 else
  if z=137 then 2 else
  if z=199 then 6 else
  if z=331 then 8 else
  if z=333 then 3 else
  if z=613 then 4 else
  if z=1097 then 3 else
  if z=1197 then 8 else
  0

def check25 := strengthened q25 cuts25 eta25

def eta26 (z:Int) : Nat :=
  if z=3 then 1 else
  if z=5 then 1 else
  if z=7 then 6 else
  if z=13 then 2 else
  if z=17 then 1 else
  if z=19 then 2 else
  if z=21 then 2 else
  if z=27 then 2 else
  if z=41 then 2 else
  if z=43 then 3 else
  if z=45 then 3 else
  if z=53 then 3 else
  if z=61 then 3 else
  if z=79 then 3 else
  if z=93 then 4 else
  if z=101 then 2 else
  if z=103 then 4 else
  if z=113 then 2 else
  if z=133 then 2 else
  if z=137 then 3 else
  if z=199 then 5 else
  if z=331 then 3 else
  if z=333 then 3 else
  if z=613 then 3 else
  if z=1097 then 4 else
  if z=1197 then 4 else
  0

def check26 := strengthened q26 cuts26 eta26

end WordBits.Lowpass
