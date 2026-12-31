import FuBound
import FuShifts
import FtDistance

namespace Fixed.Build
open Ratios Four.Power Probes
variable {x y z : Int} {m w p r : Nat} {N : Net m}

theorem EqAt.within (h : EqAt p r x y z) (a : p ≤ w) : Within w x y z := by
  rcases h with e|e|e
  · exact ⟨⟨true,p⟩,⟨true,0⟩,⟨true,r⟩,a,Nat.zero_le _,
      by simpa [Shift.weight] using e⟩
  · exact ⟨⟨true,p⟩,⟨false,0⟩,⟨true,r⟩,a,Nat.zero_le _,
      by simpa [Shift.weight,Int.sub_eq_add_neg] using e⟩
  exact ⟨⟨false,p⟩,⟨true,0⟩,⟨true,r⟩,a,Nat.zero_le _,
    by simp [Shift.weight,Int.neg_mul];omega⟩

theorem Limited.within (h : Limited w x y z) : Within w x y z := by
  obtain ⟨_,_,a,_,e|e⟩ := h
  · exact e.within a
  obtain ⟨u,v,t,hu,hv,g⟩ := e.within a
  exact ⟨v,u,t,hv,hu,by rw [Int.add_comm];exact g⟩

theorem Made.limited {d : Nat} {cap : Int} {t : Probes.Tree} (h : Made cap d t)
    (room : Fits w cap) : t.limited w ∧ Fits w t.value := by
  induction h with
  | leaf u => exact ⟨trivial,room.shrink (by decide : (0:Int)≤1) u⟩
  | fork _ _ _ op small ih jh =>
    have zfit := room.shrink (Int.le_of_lt op.out.pos) small
    exact ⟨⟨ih.1,jh.1,(op.limited ih.2 jh.2 zfit).within⟩,zfit⟩

theorem Canonical.localLimit (h : Canonical N) (hm : 0<m) :
    N.LocalLimit (width m) := by
  have trees (j : Fin 7) := (h.roots j).1.limited
    ((reserve_value _).widen (reserve_le m))
  refine ⟨(trees 0).1,(trees 1).1,(trees 2).1,?_⟩
  have vx : Fits (width m) (N.nextSide (m-1)) := by
    unfold Net.nextSide
    split
    · exact (trees 2).2
    · exact (trees 1).2
  have x : Fits (width m) (N.X m) := by
    rw [h.x]
    exact (X_fits (Nat.le_refl m)).widen (stack_le m)
  have g := h.physical.makeX (m-1) (by omega)
  rw [show m-1+1=m by omega] at g
  exact (g.limited (trees 0).2 vx x).within

/-- A single width bounds all stored signed magnitudes, and both shifts
    in every physical equation on values occurring in this witness. -/
structure Bounded (N : Net m) (w : Nat) : Prop where
  stored : ∀ x, N.Hits x → Odd x ∧ x.natAbs < 2^w
  shifts : ∀ x y z, N.Hits x → N.Hits y → N.Hits z →
    ∀ p r, EqAt p r x y z → p ≤ w ∧ r ≤ w
  localLimit : 0<m → N.LocalLimit w

theorem Canonical.bounded (h : Canonical N) : Bounded N (width m) where
  stored _ u := h.range u
  shifts _ _ _ hx hy hz _ _ eq :=
    shift_bound (h.range hx).1 (h.range hy).1 (h.range hz).1
      (h.range hx).2 (h.range hy).2 (h.range hz).2 eq
  localLimit := h.localLimit

theorem upper_fixed (m : Nat) :
    ∃ N : Net m, Physical N ∧ N.Realizes ∧ Bounded N (width m) := by
  obtain ⟨N,h⟩ := canonical m
  exact ⟨N,h.physical,h.physical.realizes,h.bounded⟩

/-- The simultaneous upper bound has an absolute additive constant
    and the exact rounded leading term. -/
theorem upper : ∃ C : Nat, ∀ m : Nat, ∃ N : Net m,
    Physical N ∧ N.Realizes ∧ Bounded N (C+level m) :=
  ⟨2*reserve+32,upper_fixed⟩

#print axioms upper_fixed
#print axioms upper
end Fixed.Build
