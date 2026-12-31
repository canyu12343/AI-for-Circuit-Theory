import GtParity
import GtResidue
import GtMagnitude
import GpPanel

namespace Fixed.Tri
open Ratios Build Low

namespace Sweep

variable {V Y M L R Z : Int} {d h y r : Nat}

theorem outer {p r : Nat} (e : EqAt p r L R Z) :
    ∃ c q : Shift, c.weight*L+q.weight*R=2^r*Z := by
  rcases e with a|a|a
  · exact ⟨⟨true,p⟩,Shift.one,by rw [Shift.value_one,Int.one_mul];exact a⟩
  · refine ⟨⟨true,p⟩,Shift.one.neg,?_⟩
    rw [Shift.changeSign,Shift.value_one,Int.neg_mul,Int.one_mul]
    rw [Int.sub_eq_add_neg] at a
    exact a
  refine ⟨⟨false,p⟩,Shift.one,?_⟩
  rw [Shift.value_one,Int.one_mul,Int.add_comm]
  change R + -(2^p)*L=_
  rw [Int.neg_mul,←Int.sub_eq_add_neg]
  exact a

/-- Clear the right branch denominators without losing the exponent
    of the physical final division. -/
theorem clear_right (right : Gate Y M R)
    (last : ∃ p : Nat, EqAt p r L R Z ∨ EqAt p r R L Z)
    (ny : Dyadic Y (F y)) (mk : Dyadic M (F h)) :
    ∃ (n : Nat) (c a b : Shift), n≤c.n ∧
      c.weight*L+(a.weight*F y+b.weight*F h)=2^(n+r)*Z := by
  have h1 : ∃ c q : Shift, c.weight*L+q.weight*R=2^r*Z := by
    obtain ⟨p,t|t⟩ := last
    · exact outer t
    obtain ⟨q,c,f⟩ := outer t
    exact ⟨c,q,(Int.add_comm _ _).trans f⟩
  obtain ⟨c,q,eq⟩ := h1
  obtain ⟨i,j,n,e⟩ := (right.transfer ny mk (.same _)).scalePos
  let u : Shift := ⟨true,n⟩
  refine ⟨n,u.times c,q.times i,q.times j,by rw [Shift.n_times]; exact Nat.le_add_right _ _,?_⟩
  rw [Shift.act,Shift.act,Shift.act,Int.mul_assoc q.weight,Int.mul_assoc q.weight,
    ←Int.mul_add q.weight,e,Int.mul_left_comm q.weight,Int.pow_add,Int.mul_assoc (2^n),
    ←eq,Int.mul_add (2^n) (c.weight*L),Int.mul_assoc u.weight]
  rfl

end Sweep

/-- If the left operand of a low-branch test occupies fewer than 2x
    bits, its last operation must divide by at least 2^(x-d). This
    does not assume any intermediate value is positive, odd, or small
    except for the explicit storage cap on L. -/
theorem low_trade {m i j x y r : Nat} {V Y M L R : Int}
    (hi : i<2*m) (hj : j<2*m) (large : 3*B m<x)
    (left : Ratios.Gate V V L) (right : Ratios.Gate Y M R)
    (last : ∃ p : Nat, Build.EqAt p r L R (T m i) ∨ Build.EqAt p r R L (T m i))
    (v : Width V x) (ny : Ratios.Dyadic Y (F y))
    (mk : Ratios.Dyadic M (F (h m j)))
    (eq : y+d m i=2*x) (small : L.natAbs<2^(2*x-1)) :
    x-d m i ≤ r := by
  obtain ⟨q,f,w⟩ := v
  obtain ⟨n,c,a,b,nc,g⟩ := Sweep.clear_right right last ny mk
  have z : EqM q (a.weight*F y+b.weight*F (h m j)) (2^(n+r)*T m i) := by
    rw [←g]
    have e := ((zeroPair (by omega) f w left).scale c.weight).rev
    simpa only [Int.mul_zero,Int.zero_add] using
      e.plus (.same (a.weight*F y+b.weight*F (h m j)))
  obtain ⟨ab,bn,same,gap⟩ := Sweep.pin hi hj large eq f z
  have bp : 40<B m := by unfold B Q;omega
  have dp := d_pos m i
  have hp : 4≤h m j := by unfold h Q;omega
  have d0 := d_small hi
  have py : 4≤y := by omega
  obtain ⟨first,thenC⟩ := Sweep.align (Provide.first (show 0<y by omega)).out
    (Provide.first (h_pos m j)).out (T_odd m i).1 g ab bn
  apply Classical.byContradiction
  intro bad
  have pos : n+r+d m i≤a.n := by omega
  exact Sweep.high hi large g (thenC (by omega)) (by omega) gap py hp small

#print axioms low_trade
end Fixed.Tri
