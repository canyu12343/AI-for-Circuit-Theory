import FtCommon

namespace Fixed.Ratios
open Four

/-- Three simultaneous constraints on actual integer gates, with no
    signs or shift distances fixed by these constraints. -/
def Checked (x y z p t : Int) : Prop :=
  ∃ u v, Gate x y u ∧ Gate z p v ∧ Gate u v t

theorem Checked.identity {B : Book} {d : List Int} {A G H : Pair} {x y z p t : Int}
    (nonnegative : ∀ i ∈ d, 0 ≤ i)
    (chk : Checked x y z p t) (dx : Decode B A x) (dy : Decode B G y) (dz : Decode B H z)
    (pin : Dyadic p (weight d)) (out : Dyadic t (weight d)) :
    A.test B d G H := by
  obtain ⟨u,v,h1,h2,h3⟩ := chk
  obtain ⟨a,b,c,h,r,eq⟩ := Gate.compose h1 h2 h3
  have ev := ((((dx.clears a).both (dy.clears b)).both (dz.clears c)).both
      (Dyadic.clears nonnegative pin h)).both (Dyadic.clears nonnegative out r.neg)
  obtain ⟨s,⟨⟨⟨⟨P,p1,p2,p3⟩,⟨Q,q1,q2,q3⟩⟩,⟨R,r1,r2,r3⟩⟩,⟨j,j1,j2⟩⟩,⟨l,l1,l2⟩⟩ := ev.use
  refine ⟨P,Q,R,j,l,0,p1,q1,r1,?_,j1,l1,?_⟩
  · simp only [Slot.three,coeffs_append,proper_append]
    exact ⟨⟨p2,q2⟩,r2⟩
  · simp only [twoWords,Slot.three,Book.expand_append,score_append,j2,l2,p3,q3,r3,
      Shift.changeSign,Int.neg_mul,Int.mul_neg]
    have hmul := congrArg (fun i => s*i) eq
    simp only [Int.mul_add] at hmul
    omega

theorem Decode.rev {B : Book} {P : Pair} {x : Int}
    (h : Decode B P x) : Decode B P.rev x := by
  obtain ⟨a,b,r,neq,g,t⟩ := h
  refine ⟨b,a,r,neq.symm,?_,?_⟩
  · simp only [Pair.rev,g];omega
  · exact (Int.add_comm _ _).trans t

theorem Decode.orient {B : Book} {P : Pair} {x k : Int} {a b : Axis}
    (h : Decode B P x) (dir : P.oriented a b k) : Decode B ⟨a,b,k⟩ x := by
  rcases dir with e|e
  · rw [←e]; exact h
  · rw [←e]; exact h.rev

end Fixed.Ratios
