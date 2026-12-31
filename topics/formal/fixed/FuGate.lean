import FtGate
import FaAction

namespace Fixed.Build
open Ratios

/-- Physical coefficients are positive odd integers. -/
structure Odd (x : Int) : Prop where
  pos : 0 < x
  odd : ¬(2:Int) ∣ x

/-- One left shift on the first operand, one of the three possible
    positive sums/differences, and an exact nonnegative right shift. -/
def LeftGate (x y z : Int) : Prop :=
  ∃ p r : Nat, 2^p*x+y=2^r*z ∨ 2^p*x-y=2^r*z ∨ y-2^p*x=2^r*z

structure RealGate (x y z : Int) : Prop where
  fst : Odd x
  snd : Odd y
  out : Odd z
  rule : LeftGate x y z ∨ LeftGate y x z

variable {x y z : Int}

theorem Odd.one : Odd 1 := ⟨by decide,by decide⟩

theorem gate_swap (h : Gate x y z) : Gate y x z := by
  obtain ⟨a,b,r,eq⟩ := h
  exact ⟨b,a,r,by rw [Int.add_comm]; exact eq⟩

theorem LeftGate.gate (h : LeftGate x y z) : Gate x y z := by
  obtain ⟨p,r,e|e|e⟩ := h
  · refine ⟨⟨true,p⟩,⟨true,0⟩,⟨true,r⟩,?_⟩
    simpa [Shift.weight] using e
  · refine ⟨⟨true,p⟩,⟨false,0⟩,⟨true,r⟩,?_⟩
    simpa [Shift.weight,Int.sub_eq_add_neg] using e
  refine ⟨⟨false,p⟩,⟨true,0⟩,⟨true,r⟩,?_⟩
  simp [Shift.weight,Int.neg_mul]
  omega

theorem RealGate.gate (h : RealGate x y z) : Gate x y z :=
  h.rule.elim LeftGate.gate (fun g => gate_swap g.gate)

theorem signed_identity (a b r : Bool) (p m n : Nat)
    (h : times a (m+p) x + times b m y = times r n z) :
    2^n*z = 2^m*(times (a == r) p x + times (b == r) 0 y) := by
  cases a <;> cases b <;> cases r <;>
    simp [times,Int.pow_add,Int.mul_assoc,Int.mul_add,Int.mul_neg] at h ⊢ <;> omega

theorem left_of_gate (hx : Odd x) (hy : Odd y) (hz : Odd z) {a b r : Shift}
    (le : b.n ≤ a.n) (h : a.weight*x+b.weight*y=r.weight*z) :
    LeftGate x y z := by
  let p := a.n-b.n
  have hx' : times a.sign (b.n+p) x = a.weight*x := by
    rw [show b.n+p=a.n by unfold p;omega]
    by_cases e : a.sign=true <;> simp [times,Shift.weight,e,Int.neg_mul]
  have hy' : times b.sign b.n y = b.weight*y := by
    by_cases e : b.sign=true <;> simp [times,Shift.weight,e,Int.neg_mul]
  have hz' : times r.sign r.n z = r.weight*z := by
    by_cases e : r.sign=true <;> simp [times,Shift.weight,e,Int.neg_mul]
  have e := signed_identity (x:=x) (y:=y) (z:=z) a.sign b.sign r.sign p b.n r.n
    (by rw [hx',hy',hz']; exact h)
  obtain ⟨t,q⟩ := odd_scale hz.odd e
  have up : 0 < (2:Int)^p*x := Int.mul_pos (Int.pow_pos (by decide)) hx.pos
  have uz : 0 < (2:Int)^t*z := Int.mul_pos (Int.pow_pos (by decide)) hz.pos
  have sy := hy.pos
  refine ⟨p,t,?_⟩
  unfold times at q
  split at q <;> split at q <;> simp only [Int.pow_zero,Int.one_mul] at q <;> omega

/-- Clearing arbitrary signed dyadic multipliers first yields a Gate.
    On positive odd labels this converts back to the ordinary grammar. -/
theorem RealGate.of_gate (hx : Odd x) (hy : Odd y) (hz : Odd z)
    (h : Gate x y z) : RealGate x y z := by
  refine ⟨hx,hy,hz,?_⟩
  obtain ⟨a,b,r,op⟩ := h
  by_cases le : b.n ≤ a.n
  · exact .inl (left_of_gate hx hy hz le op)
  exact .inr (left_of_gate hy hx hz (a:=b) (b:=a) (r:=r)
    (by omega) (by rw [Int.add_comm];exact op))

theorem RealGate.swap (h : RealGate x y z) : RealGate y x z :=
  ⟨h.snd,h.fst,h.out,h.rule.symm⟩

#print axioms RealGate.of_gate
#print axioms RealGate.gate
end Fixed.Build
