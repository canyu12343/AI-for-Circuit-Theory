import FpHead

namespace Fixed.Low.Emit
open Ratios Probes Build

theorem ask_odd (j : Nat) : Odd (ask j) :=
  (readout _ _ mark_odd (unit_odd 0) (show 0 < 40000+j by omega)).out

namespace Plan
variable {u v w : Int} (P : Plan u v w)

def r (j : Nat) := 2^(40000+j)*(P.q.weight*w)+2^P.f*mark

noncomputable def left := Rep.normalize _ P.nz
noncomputable def right (j : Nat) := Rep.normalize _ (P.sep (40000+j))

noncomputable def cell (j : Nat) : Block :=
  ⟨P.left.value,(P.right j).value,ask j⟩

theorem side_gate (j : Nat) : Gate w mark (P.r j) := by
  let s : Shift := ⟨true,40000+j⟩
  refine ⟨s.times P.q,⟨true,P.f⟩,Shift.one,?_⟩
  rw [Shift.act,Int.mul_assoc,Shift.value_one,Int.one_mul]
  rfl

theorem output_gate (j : Nat) : Gate P.l (P.r j) (ask j) := by
  refine ⟨⟨true,40000+j⟩,Shift.one,⟨true,P.f⟩,?_⟩
  rw [Shift.value_one,Int.one_mul]
  change 2^(40000+j)*P.l+(2^(40000+j)*(P.q.weight*w)+2^P.f*mark)
    =2^P.f*(mark+2^(40000+j)*A)
  rw [←Int.add_assoc,←Int.mul_add,P.identity,Int.mul_add,Int.add_comm]
  congr 1
  rw [←Int.mul_assoc,Int.mul_comm (2^(40000+j) : Int),Int.mul_assoc]

theorem ok (j : Nat) (a : Rep u) (b : Rep v) (c : Rep w) :
    Test RealGate (P.cell j) a.value b.value c.value mark :=
  ⟨a.gate b P.left P.head,c.gate dRep (P.right j) (P.side_gate j),
    P.left.gate (P.right j) (Rep.plain (ask_odd j)) (P.output_gate j)⟩
end Plan

noncomputable def test (i : Nat) (j : Axis) : Block :=
  if j=0 then (first i).cell (3*i)
  else if j=1 then (second i).cell (3*i+1)
  else (third i).cell (3*i+2)

theorem t1 (i : Nat) :
    Test RealGate (test i 0) (xr i).value (yr i).value (pair 2) mark :=
  (first i).ok _ (xr i) (yr i) wRep

theorem t2 (i : Nat) :
    Test RealGate (test i 1) (yr i).value (zr i).value (pair (link i)) mark :=
  (second i).ok _ (yr i) (zr i) (Rep.plain (pair_odd _))

theorem t3 (i : Nat) :
    Test RealGate (test i 2) (xr i).value (zr i).value (xr (i+1)).value mark :=
  (third i).ok _ (xr i) (zr i) (xr (i+1))

theorem output (i : Nat) : ∀ j : Axis, (test i j).last = ask (3*i+j.val) :=
  all3 rfl rfl rfl

#print axioms Plan.ok
#print axioms t1
#print axioms t2
#print axioms t3
end Fixed.Low.Emit
