import FpBase

namespace Fixed.Low.Emit
open Ratios Probes Build

def aRep : Rep A := Rep.plain (unit_odd 0)
def dRep : Rep mark := Rep.plain mark_odd
def wRep : Rep W := ⟨pair 2,pair_odd 2,⟨true,200⟩,W_eq⟩
def bRep (i : Nat) : Rep (b i) :=
  ⟨unit (side i),unit_odd _,⟨true,if i%2=0 then 100 else 200⟩,by
    unfold side b
    split <;> rfl⟩
def cRep (i : Nat) : Rep (c i) :=
  ⟨unit (other i),unit_odd _,⟨true,if i%2=0 then 200 else 100⟩,by
    unfold other c
    split <;> rfl⟩

theorem rep_pos {x : Int} (u : Rep x) (p : u.scale.sign=true) : 0<x := by
  have h : 0 < (2:Int)^u.scale.n*u.value := Int.mul_pos (Int.pow_pos (by decide)) u.odd.pos
  rw [u.eqn,Shift.weight,p,ite_eq_left rfl]
  exact h

theorem b_pos (i : Nat) : 0<b i := rep_pos (bRep i) rfl
theorem c_pos (i : Nat) : 0<c i := rep_pos (cRep i) rfl

theorem same_odd {x y : Int} {j k : Nat} (hx : Odd x) (hy : Odd y)
    (h : 2^j*x=2^k*y) : x=y := by
  obtain ⟨p,a⟩ := odd_scale hx.odd h
  obtain ⟨q,b⟩ := odd_scale hy.odd h.symm
  exact Int.le_antisymm
    (Int.le_of_dvd hy.pos ⟨2^p,a.trans (Int.mul_comm _ _)⟩)
    (Int.le_of_dvd hx.pos ⟨2^q,b.trans (Int.mul_comm _ _)⟩)

theorem side_ne (i : Nat) : A ≠ b i := by
  unfold b
  split <;> decide

theorem other_ne (i f : Nat) : 2^f*A ≠ c i := by
  intro eq
  let u := cRep i
  have h : 2^f*A=2^u.scale.n*u.value := eq.trans u.eqn
  have z : unit 0 = unit (other i) := same_odd (unit_odd 0) u.odd h
  unfold other at z
  split at z <;> revert z <;> decide

theorem mark_ne (s f : Nat) : 2^s*W ≠ 2^f*mark := by
  intro h
  rw [W_eq,←Int.mul_assoc,←Int.pow_add] at h
  exact (Int.ne_of_gt W_gt) (same_odd (pair_odd 2) mark_odd h)

def x (i : Nat) := mulX i*A+b i
def y (i : Nat) := mulY i*A+c i
def z (i : Nat) := mulY i*b i+c i

theorem A_pos : 0<A := (unit_odd 0).pos
theorem x_pos (i : Nat) : 0 < x i :=
  Int.add_pos (Int.mul_pos (Int.pow_pos (by decide)) A_pos) (b_pos i)
theorem y_pos (i : Nat) : 0 < y i :=
  Int.add_pos (Int.mul_pos (Int.pow_pos (by decide)) A_pos) (c_pos i)
theorem z_pos (i : Nat) : 0 < z i :=
  Int.add_pos (Int.mul_pos (Int.pow_pos (by decide)) (b_pos i)) (c_pos i)

noncomputable def xr : (i : Nat) → Rep (x i)
  | 0 => ⟨pair 0,pair_odd _,Shift.one,by
      change 1*A+B=1*(A+B)
      rw [Int.one_mul,Int.one_mul]⟩
  | i+1 => Rep.normalize _ (Int.ne_of_gt (x_pos _))

noncomputable def yr (i : Nat) := Rep.normalize _ (Int.ne_of_gt (y_pos i))
noncomputable def zr (i : Nat) := Rep.normalize _ (Int.ne_of_gt (z_pos i))

theorem binary_form (n : Nat) (p q : Int) : Gate p q (2^n*p+q) :=
  ⟨⟨true,n⟩,Shift.one,Shift.one,by simp [Shift.weight,Shift.one]⟩

theorem make_x (i : Nat) :
    RealGate A (unit (other i)) (xr (i+1)).value :=
  aRep.gate (cRep i) (xr _) (by rw [x,b_next]; exact binary_form _ _ _)

theorem make_y (i : Nat) :
    RealGate A (unit (other i)) (yr i).value :=
  aRep.gate (cRep i) (yr _) (binary_form _ _ _)

theorem make_z (i : Nat) :
    RealGate (unit (side i)) (unit (other i)) (zr i).value :=
  (bRep i).gate (cRep i) (zr _) (binary_form _ _ _)

#print axioms mark_ne
#print axioms make_x
#print axioms make_z
end Fixed.Low.Emit
