import FgGrowth
import FuUpper

namespace Fixed.Low
open Ratios Build
open Probes (Within)
variable {x : Int} {a k m : Nat} {i : Axis} {N : Net}

theorem oddHeight (u : Dyadic x (unit i)) (h : ¬(2:Int) ∣ x) :
    x.natAbs < 2^36 := by
  obtain ⟨s,t,e⟩ := u
  have g := congrArg Int.natAbs e
  rw [Int.natAbs_mul,Int.natAbs_mul,s.eval_abs,t.eval_abs] at g
  have d : t.n ≤ s.n := by
    apply Classical.byContradiction
    intro lt
    have two := Nat.pow_dvd_pow 2 (show s.n+1≤t.n by omega)
    obtain ⟨f,z⟩ := two
    rw [z,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at g
    have e := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s.n) g
    exact h (Int.natAbs_dvd_natAbs.mp ⟨_,e⟩)
  have z : x.natAbs ≤ (unit i).natAbs := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s.n)
    rw [g]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) d)
  exact Nat.lt_of_le_of_lt z (unit_lemma i).2

theorem fromUnit (u : Dyadic x (unit i)) (g : LeftGate 1 1 x) :
    x.natAbs < 2^36 := by
  obtain ⟨p,r,h⟩ := g
  change EqAt p r 1 1 x at h
  by_cases e : p=0
  · subst p
    have t := (h.within (Nat.le_refl _)).bounded (w:=1) (by decide) (by decide)
    exact Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) (by decide))
  apply oddHeight u
  intro bad
  have even : (2:Int)∣2^p*1 := even_shift 1 p (by omega)
  have even' : (2:Int)∣2^r*x := Int.dvd_mul_of_dvd_right bad
  unfold EqAt at h
  omega

/-- Only the two unit-input gates feeding the variable must obey the
    one-left-shift syntax. Its own incoming shifts are bounded by k. -/
def Net.Last (N : Net) (m k : Nat) :=
  LeftGate 1 1 (N.leaf 0) ∧ LeftGate 1 1 (N.c (m-1)) ∧
    Within k (N.leaf 0) (N.c (m-1)) (N.X m)

theorem finalShift (h : N.Run Gate m) (ok : N.Has m) (atLast : N.Last m k) :
    2000*2^m ≤ k+35109 := by
  obtain ⟨P⟩ := guide h ok
  obtain ⟨a,b,c⟩ := atLast
  have ux := fromUnit P.left a
  have uy := fromUnit (P.nextSide _) b
  have n := forced h ok (c.bounded ux uy)
  omega

#print axioms finalShift
end Fixed.Low
