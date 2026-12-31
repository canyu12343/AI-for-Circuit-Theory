import FpBlock
import FpPad

namespace Fixed.Low.Emit
open Ratios Probes Build

theorem units (j : Axis) : RealGate 1 1 (unit j) := by
  have p : 0<small j := by unfold small; split <;> first | decide | split <;> decide
  simpa only [Int.mul_one,unit] using readout _ _ Odd.one Odd.one p

theorem make_mark : RealGate 1 1 mark := by
  simpa only [Int.mul_one,mark] using readout _ _ Odd.one Odd.one (show 0<105 by decide)

theorem ab : RealGate (unit 0) (unit 1) (pair 0) :=
  readout _ _ (unit_odd 0) (unit_odd 1) (show 0<100 by decide)

theorem ac : RealGate (unit 0) (unit 2) (pair 1) :=
  readout _ _ (unit_odd 0) (unit_odd 2) (show 0<200 by decide)

theorem bc : RealGate (unit 1) (unit 2) (pair 2) := by
  have h := (readout _ _ (unit_odd 2) (unit_odd 1) (show 0<32668 by decide)).swap
  rw [Int.add_comm] at h
  exact h

noncomputable def system : Net where
  leaf := unit
  pair := pair
  d := mark
  pad := fun j => Classical.choose (pad j)
  X := fun i => (xr i).value
  Y := fun i => (yr i).value
  Z := fun i => (zr i).value
  tests := test

theorem sys_b (i : Nat) : system.b i=unit (side i) := by
  unfold Net.b side
  split <;> rfl

theorem sys_c (i : Nat) : system.c i=unit (other i) := by
  unfold Net.c other
  split <;> rfl

theorem sys_link (i : Nat) : system.alt i=pair (link i) := by
  unfold Net.alt link
  split <;> rfl

theorem sys_run (m : Nat) : system.Run RealGate m where
  first := units
  tag := make_mark
  ab := ab
  ac := ac
  bc := bc
  pads := fun j => (Classical.choose_spec (pad j)).1
  start := rfl
  makeX := fun i _ => by rw [sys_c]; exact make_x i
  makeY := fun i _ => by rw [sys_c]; exact make_y i
  makeZ := fun i _ => by rw [sys_b,sys_c]; exact make_z i
  one := fun i _ => t1 i
  two := fun i _ => by rw [sys_link]; exact t2 i
  three := fun i _ => t3 i

theorem sys_has (m : Nat) : system.Has m := by
  constructor
  · intro j
    exact .inr (.inr (.inl ⟨j,.inr (.inr (.inr (.inr (.inr (.inr
      (Classical.choose_spec (pad j)).2.1.symm)))))⟩))
  intro j hj
  let i := j/3
  let a : Axis := ⟨j%3,by omega⟩
  have hi : i<m := by unfold i; omega
  have h : 3*i+a.val=j := by unfold i a; simp; omega
  have goal : (system.tests i a).last=ask j := (output i a).trans (congrArg ask h)
  exact .inr (.inr (.inr ⟨i,hi,.inr (.inr (.inr ⟨a,.inr (.inr goal.symm)⟩))⟩))

#print axioms sys_run
#print axioms sys_has
end Fixed.Low.Emit
