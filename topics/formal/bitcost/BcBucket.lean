import BcCharge
namespace WordBits
set_option maxHeartbeats 1600000
variable {i n w p:Nat} {l:Net} {x:Int} {c:Cell}

noncomputable def charge (n i:Nat) (c:Cell) : Int:=by
  classical
  exact if Pick i c.z then units n c else 0

theorem hit (h:Pick i c.z) (n:Nat) : charge n i c=units n c:=by
  simp [charge,h]
theorem miss (h:¬Pick i c.z) (n:Nat) : charge n i c=0:=by
  simp [charge,h]

theorem Fits.tail (b:Fits (c::l) w) : Fits l w:=
  fun _ u=>b _ (List.mem_cons_of_mem _ u)

theorem nonneg (hn:2≤n) (h:w≤n) (cl:Legal l) (b:Fits (c::l) w)
    (my:c.y∈1::labels l) (oc:c.ok) :
    0≤units n c :=unit_pos hn h (b c List.mem_cons_self).2.1 (cl.positive _ my) oc.2.1

theorem charge_nn (i:Nat) (h:0≤units n c) : 0≤charge n i c:=by
  unfold charge;split <;> omega

theorem total_nn (hn:2≤n) (h:w≤n) (cl:Legal l) (b:Fits l w) (i:Nat) :
    0≤total (charge n i) l := by
  induction cl with
  | base=>exact Int.le_refl _
  | step cl _ my oc ih=>
    have u:=charge_nn i (nonneg hn h cl b my oc)
    rw [total_cons]
    exact Int.add_nonneg u (ih b.tail)

/-- A previous helper in this class must itself have paid for its high bits. -/
theorem previous (hn:2≤n) (h:w≤n) (cl:Legal l) (b:Fits l w)
    (p2:2≤p) (hi:2^p≤x) (hx:x∈labels l) (same:Pick i x) :
    (n:Int)+p-w≤total (charge n i) l := by
  induction cl with
  | base=>exact (List.not_mem_nil hx).elim
  | @step d ls legal _ my oc ih=>
    rw [total_cons]
    rcases List.mem_cons.mp hx with e|u
    · change x=d.z at e
      subst x
      rw [hit same]
      have r:=unit_floor hn h (b d List.mem_cons_self).2.1 (legal.positive _ my)
      have lo:=monotone hn (x:=M p) (y:=d.z) (by have:=large p2;omega) (by unfold M;omega)
      rw [prod hn p2] at lo
      have:=total_nn hn h legal b.tail i
      have:=(b d List.mem_cons_self).2.1
      omega
    have:=ih b.tail u
    have:=charge_nn i (nonneg hn h legal b my oc)
    omega

theorem class_floor (hn:2≤n) (h:w≤n) (hi:2≤i) (cl:Legal l) (b:Fits l w)
    (target:M i∈labels l) : (n:Int)+1≤total (charge n i) l := by
  induction cl with
  | base=>exact (List.not_mem_nil target).elim
  | @step d ls legal mx my oc ih=>
    rw [total_cons]
    rcases List.mem_cons.mp target with e|u
    · change M i=d.z at e
      have tag:Pick i d.z:=e ▸ whole i
      rw [hit tag]
      by_cases high:(n:Int)+1≤units n d
      · have:=total_nn hn h legal b.tail i;omega
      have px:=legal.positive _ mx
      have py:=legal.positive _ my
      have cap:=(b d List.mem_cons_self).2.1
      obtain ⟨over,sub⟩:=cheap hn h hi px py oc cap e.symm (by omega)
      obtain ⟨same,gt,huge⟩:=related px oc sub e.symm over
      have member:d.y∈labels ls:=(List.mem_cons.mp my).resolve_left (by have:=large hi;omega)
      have aux:=previous hn h legal b.tail (by omega:2≤d.p) huge member same
      have low:=unit_floor hn h cap py
      rw [←e,prod hn hi] at low
      omega
    have:=ih b.tail u
    have:=charge_nn i (nonneg hn h legal b my oc)
    omega

#print axioms class_floor
end WordBits
