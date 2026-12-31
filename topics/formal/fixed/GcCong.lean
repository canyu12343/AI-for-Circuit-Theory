import GaPlan
import FgSlice

namespace Fixed.Tri
open Ratios Low

def Bin (x : Nat) (a : Int) := a=2^x+1 ∨ a=2^x-1
def Width (a : Int) (x : Nat) := ∃ u : Int, Bin x u ∧ Dyadic a u
def EqM (u a b : Int) := u ∣ a-b

namespace EqM
variable {u v w y a b f g : Int}

theorem same (a : Int) : EqM u a a := by simp [EqM]
theorem ofEq (h : a=b) : EqM u a b := h ▸ same _
theorem rev (h : EqM u a b) : EqM u b a := by
  unfold EqM;rw [←Int.neg_sub];exact Int.dvd_neg.mpr h
theorem chain (h : EqM u a b) (l : EqM u b f) : EqM u a f := by
  unfold EqM
  rw [show a-f=a-b+(b-f) by omega];exact Int.dvd_add h l
theorem plus (h : EqM u a b) (l : EqM u f g) : EqM u (a+f) (b+g) := by
  unfold EqM;rw [show a+f-(b+g)=a-b+(f-g) by omega];exact Int.dvd_add h l
theorem neg (h : EqM u a b) : EqM u (-a) (-b) := by
  unfold EqM;rw [show -a - -b=b-a by omega];exact h.rev
theorem scale (c : Int) (h : EqM u a b) : EqM u (c*a) (c*b) := by
  unfold EqM;rw [←Int.mul_sub];exact Int.dvd_mul_of_dvd_right h
theorem right (c : Int) (h : EqM u a b) : EqM u (a*c) (b*c) := by
  rw [Int.mul_comm a,Int.mul_comm b];exact h.scale c
theorem mul (h : EqM u a b) (q : EqM u f g) : EqM u (a*f) (b*g) :=
  (h.right _).chain (q.scale _)
theorem powers (h : EqM u a b) (n : Nat) : EqM u (a^n) (b^n) := by
  induction n with
  | zero => rw [Int.pow_zero,Int.pow_zero];exact same _
  | succ n ih => rw [Int.pow_succ,Int.pow_succ];exact ih.mul h

theorem small (h : EqM u a b) (m : a-b<u) (n : b-a<u) : a=b := by
  rcases Int.lt_trichotomy a b with p|p|p
  · have := Int.le_of_dvd (show 0<b-a by omega) h.rev
    omega
  · exact p
  have := Int.le_of_dvd (show 0<a-b by omega) h
  omega
end EqM

namespace Bin
variable {x n : Nat} {u : Int}

theorem reduce (h : Bin x u) : EqM u (2^x) 1 ∨ EqM u (2^x) (-1) := by
  unfold EqM
  rcases h with rfl|rfl
  · right;rw [Int.sub_neg];exact Int.dvd_refl _
  left;exact Int.dvd_refl _

theorem double (h : Bin x u) : EqM u (2^(2*x)) 1 := by
  rw [Nat.two_mul,Int.pow_add]
  rcases h.reduce with e|e <;> exact (e.mul e).chain (.ofEq (by decide))
end Bin
end Fixed.Tri
