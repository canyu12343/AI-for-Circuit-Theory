import GpTight

namespace Fixed.Tri.Tight
open Provide
variable {m j : Nat}

/-- Three physical policies. In the second, only the even test of the
    last row is compact. In the third, both last tests are compact. -/
def onlyFirst (m j : Nat) := decide (j=2*(m-1))
def onlyLast (m j : Nat) := decide (2*(m-1)≤j)

theorem bottom (hm : 0<m) :
    optimal m m + d m 0 = 2*optimal m (m-1) := by
  let i := m-1
  have e : i+1=m := by unfold i;omega
  have j : rev m i=0 := by unfold rev i; omega
  have q := op_step m i
  rw [e,pick,j,Nat.mul_zero] at q
  have a := (big m i).2
  have z := d_small (m:=m) (j:=0) (by omega)
  change _=2*optimal m i
  omega

theorem last_turn0 (m : Nat) : turn m (2*(m-1))=0 := by
  unfold turn rev
  omega

theorem last_turn1 (m : Nat) : turn m (2*(m-1)+1)=1 := by
  unfold turn rev
  omega

theorem final_even (m : Nat) :
    need m (2*(m-1))=optimal m (m-1)-d m 0 := by
  rw [need,u_even,last_turn0]

theorem final_odd (hm : 0<m) :
    need m (2*(m-1)+1)=optimal m (m-1)-d m 0+c := by
  rw [need,u_odd,last_turn1]
  have a := (big m (m-1)).2
  have b := d_small (m:=m) (j:=0) (by omega)
  have c0 : d m 0=2*c+d m 1 := gap_pair m 0
  omega

theorem first_fits (hm : 0<m) : optimal m m+1≤2*(optimal m (m-1)-c) := by
  have a := bottom hm
  have b : 2*c<d m 0 := by unfold d c Q;omega
  omega

theorem earlier (hj : j<2*(m-1)) : 2*u m j < optimal m m := by
  have p : 0<m := by omega
  have x := first_le m (m-1)
  have d0 := d_small (m:=m) (j:=0) (by omega)
  have a := bottom p
  have e := test_eq m j
  have d1 := d_small (turn_bound (show j<2*m by omega))
  have y0 : y m j≤optimal m (m-1) :=
    mono _ (show j/2+1≤m-1 by omega)
  unfold start at x
  have := B_pos m
  omega

theorem room0 (hm : 0<m) : Storage m (fun _ => false) (2*optimal m (m-1)) := by
  intro j hj _
  have p := mono m (show j/2≤m-1 by omega)
  unfold u
  omega

theorem room1 (hm : 0<m) : Storage m (onlyFirst m) (2*(optimal m (m-1)-c)) := by
  intro j hj h
  have q : j≠2*(m-1) := by simpa [onlyFirst] using h
  by_cases r : j<2*(m-1)
  · have := earlier r
    have := first_fits hm
    omega
  rw [show j=2*(m-1)+1 by omega,u_odd]
  exact Nat.le_refl _

theorem room2 (m : Nat) : Storage m (onlyLast m) (optimal m m+1) := by
  intro j _ h
  have q : j<2*(m-1) := by simpa [onlyLast] using h
  have := earlier q
  omega

theorem right0 (m : Nat) : Demand m (fun _ => false) 0 := by
  intro _ _ h
  contradiction

theorem right1 (m : Nat) : Demand m (onlyFirst m) (optimal m (m-1)-d m 0) := by
  intro j _ h
  have q : j=2*(m-1) := by simpa [onlyFirst] using h
  rw [q,final_even]
  exact Nat.le_refl _

theorem right2 (hm : 0<m) : Demand m (onlyLast m) (optimal m (m-1)-d m 0+c) := by
  intro j hj h
  have q : 2*(m-1)≤j := by simpa [onlyLast] using h
  rcases (show j=2*(m-1) ∨ j=2*(m-1)+1 by omega) with rfl|rfl
  · rw [final_even]
    omega
  rw [final_odd hm]
  exact Nat.le_refl _

end Fixed.Tri.Tight


namespace Fixed.Tri
open Tight
variable {m : Nat}

theorem tier0 (hm : 12≤m) :
    ∃ N, Witness m (2*optimal m (m-1)) (optimal m m) 0 N := by
  have h : 0<m := by omega
  have a := Provide.shift_room hm
  have b := first_fits h
  exact ⟨_,witness (by omega) (by omega) (room0 h) (by omega)
    (Nat.le_refl _) (right0 _)⟩

theorem tier1 (hm : 12≤m) :
    ∃ N, Witness m (2*(optimal m (m-1)-c)) (optimal m m) (optimal m (m-1)-d m 0) N := by
  have h : 0<m := by omega
  have a := Provide.shift_room hm
  have b := first_fits h
  exact ⟨_,witness (by omega) (by omega) (room1 h) (by omega)
    (Nat.le_refl _) (right1 _)⟩

theorem tier2 (hm : 12≤m) :
    ∃ N, Witness m (optimal m m+1) (optimal m m) (optimal m (m-1)-d m 0+c) N := by
  have h : 0<m := by omega
  have a := Provide.shift_room hm
  exact ⟨_,witness (by omega) (by omega) (room2 _) (by omega)
    (Nat.le_refl _) (right2 h)⟩

#print axioms tier0
#print axioms tier1
#print axioms tier2
end Fixed.Tri
