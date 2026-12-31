import GpTightRule

namespace Fixed.Tri.Tight
open Build Provide

/-- The low and high endpoints of the current repeated operand and
    the next variable meet at 2u = y+d. -/
structure Scene where
  u : Nat
  y : Nat
  d : Nat
  s : Nat
  h : Nat
  pd : 0<d
  ds : d<s
  ph : 0<h
  wide : s+h+4<u
  meet : 2*u=y+d

namespace Scene
variable (a : Scene)

def v := a.u-a.d
def l := a.s+a.v
def left (positive : Bool) :=
  if positive then F a.y+2^a.u+2^a.v else F a.y-2^a.u-2^a.v
def right (positive : Bool) :=
  if positive then F a.y-2^a.l*F a.h else F a.y+2^a.l*F a.h
def input (positive : Bool) := if positive then F a.u else negTail a.u
def result := F a.d+2^a.s*F a.h

theorem facts : 0<a.v ∧ 0<a.u ∧ 0<a.l ∧
    a.u+3≤a.y ∧ a.v+3≤a.y ∧ a.l+a.h+3≤a.y ∧ a.v+a.u=a.y ∧ a.v+a.d=a.u := by
  have := a.meet
  have := a.ds
  have := a.wide
  unfold l v
  omega

theorem left_small (b : Bool) : Odd (a.left b) ∧ Fits (a.y+1) (a.left b) := by
  obtain ⟨p,q,_,t,u,_⟩ := a.facts
  exact two_bits q p t u (by unfold left;split <;> omega)

theorem right_small (b : Bool) : Odd (a.right b) ∧ Fits (a.y+1) (a.right b) := by
  obtain ⟨_,_,p,_,_,t,_⟩ := a.facts
  apply two_bits p (show 0<a.l+a.h by omega) (by omega) t
  unfold right
  rw [pair_eval']
  split <;> omega

theorem legacy_small :
    Odd (F a.y+2^(a.s-a.d)*F a.h) ∧ Fits (a.y+1) (F a.y+2^(a.s-a.d)*F a.h) := by
  have p := a.ds
  have w := a.wide
  have y := a.facts.2.2.2.1
  rw [pair_eval',←Int.add_assoc]
  exact two_bits (by omega : 0<a.s-a.d) (by omega : 0<a.s-a.d+a.h)
    (by omega) (by omega) (.inl rfl)

theorem left_gate (b : Bool) :
    AtShift a.v (a.input b) (a.input b) (a.left b) := by
  obtain ⟨p,q,_,_,_,_,f,_⟩ := a.facts
  cases b with
  | true =>
    have i := (first q).out
    refine leftOp i i (a.left_small true).1 (.inl ?_)
    change 2^a.v*F a.u+F a.u=2^0*(F a.y+2^a.u+2^a.v)
    rw [pair_eval',f,Int.pow_zero,Int.one_mul]
    unfold F
    omega
  | false =>
    have i := (minus q).real.out
    refine leftOp i i (a.left_small false).1 (.inr (.inl ?_))
    change 2^a.v*negTail a.u-negTail a.u=2^0*(F a.y-2^a.u-2^a.v)
    rw [negTail,Int.mul_sub,Int.mul_one,←Int.pow_add,f,Int.pow_zero,Int.one_mul,F]
    omega

theorem right_gate (b : Bool) :
    AtShift a.l (F a.y) (F a.h) (a.right b) := by
  have p := a.facts.2.2.1
  have w := a.facts.2.2.2.1
  have f := (first (show 0<a.y by omega)).out
  cases b with
  | true =>
    refine rightOp f (first a.ph).out (a.right_small true).1 (.inr (.inr ?_))
    rw [Int.pow_zero,Int.one_mul]
    rfl
  | false => exact join f (first a.ph).out p

theorem result_scaled :
    2^a.v*a.result = 2^a.v+2^a.u+2^a.l*F a.h := by
  have f := a.facts.2.2.2.2.2.2.2
  rw [result,Int.mul_add,pair_eval',f,←Int.mul_assoc,←Int.pow_add,Nat.add_comm a.v a.s]
  rfl

theorem result_gate {w r : Nat} (b : Bool) (h : a.v≤r) :
    ShiftBox w r (a.left b) (a.right b) a.result := by
  have o : Odd a.result :=
    (joined (first a.pd).out (first a.ph).out (Nat.lt_trans a.pd a.ds)).out
  apply divide (a.left_small b).1 (a.right_small b).1 o h
  rw [a.result_scaled]
  cases b <;> simp only [left,right,↓reduceIte,Bool.false_eq_true] <;> omega

#print axioms left_gate
#print axioms right_gate
#print axioms result_gate
end Scene
end Fixed.Tri.Tight
