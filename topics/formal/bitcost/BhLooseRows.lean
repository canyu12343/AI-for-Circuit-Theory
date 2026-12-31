import BhPorts

namespace LP.Loose
open WordBits WordBits.Lowpass WordBits.ByCase

set_option maxHeartbeats 2600000
set_option maxRecDepth 5500

def extra (q:Bool) := (subgroup q).map Int.ofNat

def expanded (q:Bool) (D:List Int) := 1::(D++extra q)

def bump (q:Bool) (x:Int) : Nat :=
  if q=false ∧ x∈extra q then 1 else 0

def value (q:Bool) (c:Cell) : Int :=
  let a:=width c.z.toNat+c.r
  let ψ:Int:=if width c.x.toNat+bump q c.x+c.p<a ∧ width c.y.toNat+bump q c.y<a then 1 else 0
  (width c.z.toNat:Int)-normalGain c-ψ

def extendedTest (q strict:Bool) (D:List Int) (w:Int→Int) (U:List Cut) (c:Cell) :=
  if c.z=3 ∧ (c.x=1027 ∨ c.y=1027) then true else
  if c.x∈expanded q D ∧ c.y∈expanded q D ∧ c.z∈D ∧
        (c.x∈extra q ∨ c.y∈extra q) then
    decide (w c.z+contributions U c≤value q c ∧
      (strict=true→w c.z+contributions U c<value q c))
  else true

def verifyAll (c:Cell) :=
  if c.x∈extra false ∨ c.y∈extra false then
    extendedTest true true augmented q26 cuts26 c &&
    extendedTest true true paired q27 cuts27 c &&
    extendedTest false false augmented q26 cuts26 c &&
    extendedTest false true paired q27 cuts27 c
  else true

def region := expanded false paired

private theorem row1 : rowTest region verifyAll 1=true:=by decide +kernel
private theorem row9 : rowTest region verifyAll 9=true:=by decide +kernel
private theorem row3 : rowTest region verifyAll 3=true:=by decide +kernel
private theorem row5 : rowTest region verifyAll 5=true:=by decide +kernel
private theorem row7 : rowTest region verifyAll 7=true:=by decide +kernel
private theorem row13 : rowTest region verifyAll 13=true:=by decide +kernel
private theorem row17 : rowTest region verifyAll 17=true:=by decide +kernel
private theorem row19 : rowTest region verifyAll 19=true:=by decide +kernel
private theorem row21 : rowTest region verifyAll 21=true:=by decide +kernel
private theorem row27 : rowTest region verifyAll 27=true:=by decide +kernel
private theorem row41 : rowTest region verifyAll 41=true:=by decide +kernel
private theorem row43 : rowTest region verifyAll 43=true:=by decide +kernel
private theorem row45 : rowTest region verifyAll 45=true:=by decide +kernel
private theorem row53 : rowTest region verifyAll 53=true:=by decide +kernel
private theorem row61 : rowTest region verifyAll 61=true:=by decide +kernel
private theorem row79 : rowTest region verifyAll 79=true:=by decide +kernel
private theorem row93 : rowTest region verifyAll 93=true:=by decide +kernel
private theorem row101 : rowTest region verifyAll 101=true:=by decide +kernel
private theorem row103 : rowTest region verifyAll 103=true:=by decide +kernel
private theorem row113 : rowTest region verifyAll 113=true:=by decide +kernel
private theorem row133 : rowTest region verifyAll 133=true:=by decide +kernel
private theorem row137 : rowTest region verifyAll 137=true:=by decide +kernel
private theorem row199 : rowTest region verifyAll 199=true:=by decide +kernel
private theorem row331 : rowTest region verifyAll 331=true:=by decide +kernel
private theorem row333 : rowTest region verifyAll 333=true:=by decide +kernel
private theorem row613 : rowTest region verifyAll 613=true:=by decide +kernel
private theorem row1097 : rowTest region verifyAll 1097=true:=by decide +kernel
private theorem row1197 : rowTest region verifyAll 1197=true:=by decide +kernel
private theorem row257 : rowTest region verifyAll 257=true:=by decide +kernel
private theorem row513 : rowTest region verifyAll 513=true:=by decide +kernel
private theorem row769 : rowTest region verifyAll 769=true:=by decide +kernel
private theorem row1025 : rowTest region verifyAll 1025=true:=by decide +kernel
private theorem row1027 : rowTest region verifyAll 1027=true:=by decide +kernel
private theorem row1281 : rowTest region verifyAll 1281=true:=by decide +kernel
private theorem row1537 : rowTest region verifyAll 1537=true:=by decide +kernel
private theorem row1793 : rowTest region verifyAll 1793=true:=by decide +kernel

theorem all_extra : Exhaust region verifyAll:=by
  refine ⟨by decide +kernel,?_⟩
  exact join row1 (
    join row9 (
    join row3 (
    join row5 (
    join row7 (
    join row13 (
    join row17 (
    join row19 (
    join row21 (
    join row27 (
    join row41 (
    join row43 (
    join row45 (
    join row53 (
    join row61 (
    join row79 (
    join row93 (
    join row101 (
    join row103 (
    join row113 (
    join row133 (
    join row137 (
    join row199 (
    join row331 (
    join row333 (
    join row613 (
    join row1097 (
    join row1197 (
    join row257 (
    join row513 (
    join row769 (
    join row1025 (
    join row1027 (
    join row1281 (
    join row1537 (
    join row1793 (rfl))))))))))))))))))))))))))))))))))))

#print axioms all_extra
end LP.Loose
