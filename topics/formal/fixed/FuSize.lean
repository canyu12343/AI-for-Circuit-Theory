import FuProgram

namespace Fixed.Build
open Ratios Four.Power Probes

def Fits (w : Nat) (x : Int) : Prop := x.natAbs < 2^w

namespace Fits
variable {w v : Nat} {x y : Int}

theorem widen (h : Fits w x) (e : w ≤ v) : Fits v x :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) e)

theorem shrink (h : Fits w y) (u : 0≤x) (b : x≤y) : Fits w x := by
  unfold Fits at h ⊢
  omega

theorem of_rep (h : Fits w x) (u : Rep x) : Fits w u.value := by
  have a := u.small
  have b := u.odd.pos
  unfold Fits at h ⊢
  omega

theorem add (a : Fits w x) (b : Fits w y) : Fits (w+1) (x+y) := by
  unfold Fits at *
  have := Int.natAbs_add_le x y
  rw [Nat.pow_succ]
  omega

theorem shift (a : Fits w x) (s : Shift) (h : s.n ≤ v) :
    Fits (w+v) (s.weight*x) := by
  unfold Fits
  rw [Int.natAbs_mul,s.eval_abs,Nat.add_comm,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))

theorem raised (a : Fits w x) {j : Nat} (h : j≤v) : Fits (w+v) (2^j*x) :=
  a.shift ⟨true,j⟩ h
end Fits

/-- A coarse, finite bit bound using only small exponents and counts.
    No integer of the form 2^(addr i) is evaluated by the proof. -/
def room (l : List Int) : Nat := (l.map Int.toNat).sum+l.length+1

theorem room_ok (l : List Int) : Fits (room l) (weight l) := by
  induction l with
  | nil => simp [Fits,room,weight]
  | cons i l ih =>
    let u := i.toNat+room l
    have first : Fits u ((2:Int)^i.toNat) := by
      unfold Fits
      rw [Int.natAbs_pow]
      change (2:Nat)^i.toNat < 2^u
      apply Nat.pow_lt_pow_right (by decide)
      unfold u room
      omega
    have e : room (i::l)=u+1 := by simp [room,u];omega
    rw [e]
    exact first.add (ih.widen (by unfold u;omega))

end Fixed.Build
