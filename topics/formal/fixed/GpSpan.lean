import GaPlan
import FuSize

namespace Fixed.Tri

/-- A common strict upper bound on bit positions, linear in the row count. -/
def linear (m : Nat) := 500000000000*(m+1)

variable {m i t j : Nat}

theorem B_pos (m : Nat) : 0<B m := by unfold B Q; omega
theorem B₀_lt (m : Nat) : B₀ m < B m := by unfold B₀ B Q; omega
theorem start_pos (m : Nat) : 0<start m := by unfold start B Q; omega
theorem start_le (m : Nat) : start m + B m + c + 10 < linear m := by
  unfold linear start B c Q
  omega

theorem seed_pos (m a : Nat) : 0<seed m a := by
  unfold seed
  split
  · decide
  split
  · decide
  split
  · exact start_pos _
  unfold h Q
  omega

theorem seed_le {a : Nat} (ha : a<2*m+3) : seed m a ≤ start m := by
  unfold seed
  split <;> first | split | skip
  all_goals try split
  all_goals simp only [start,B,h,g₁,g₂,Q] <;> omega

theorem d_pos (m j : Nat) : 0<d m j := by unfold d Q; omega
theorem h_pos (m j : Nat) : 0<h m j := by unfold h Q; omega
theorem s_pos (m j : Nat) : 0<s m j := by unfold s Q; omega
theorem e_pos (i : Nat) : 0<e i := by unfold e Q; omega

theorem d_small (hj : j<2*m) : d m j < B m := by unfold d B Q; omega
theorem sh_small (hj : j<2*m) : s m j+h m j < B m := by unfold s h B Q; omega

theorem ask_span (hj : j<2*m) : ∀ n∈ask m j, n<B m := by
  have := d_small hj
  have := sh_small hj
  simp only [ask,List.mem_cons,List.not_mem_nil,or_false]
  intro n hn
  rcases hn with rfl|rfl|rfl|rfl <;> omega

theorem link_span (hi : i<m) : ∀ n∈link i, n<B₀ m := by
  simp only [link,g₁,g₂,e,c,r,B₀,Q,List.mem_cons,List.not_mem_nil,or_false]
  intro n hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem op_range (ht : t<4*m+15) : owner t<2*m+3 := by
  unfold owner
  split <;> first | split | omega
  all_goals try split
  all_goals omega

theorem z_start (m t : Nat) : 0<z m t 0 := by
  simp only [z,Nat.pow_zero,Nat.one_mul,start,B,Q]
  omega

theorem z_step (m t k : Nat) : z m t k<z m t (k+1) := by
  have base : 0<3^k*(4*start m) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (by decide) (start_pos _))
  rw [z,z,Nat.pow_succ,Nat.mul_comm (3^k) 3,Nat.mul_assoc 3]
  have a := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right t
    (Nat.mul_le_mul_left 4 (Nat.le_succ (k+1))))
  exact Nat.add_lt_add_of_lt_of_le (by omega) a

theorem z_last (ht : t<4*m+15) : z m t 5<linear m := by
  simp only [z,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,start,B,Q,linear]
  omega

theorem cal_span (ht : t<4*m+15) : ∀ n∈cal m t, n<linear m := by
  have p0 : p m t≤start m := seed_le (op_range ht)
  have a := start_le m
  have b : z m t 0 < z m t 1 := z_step m t 0
  have c : z m t 1 < z m t 2 := z_step m t 1
  have d : z m t 2 < z m t 3 := z_step m t 2
  have e : z m t 3 < z m t 4 := z_step m t 3
  have f : z m t 4 < z m t 5 := z_step m t 4
  have g := z_last ht
  simp only [cal,List.mem_cons,List.not_mem_nil,or_false]
  intro n hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem gap_pair (m i : Nat) : d m (2*i)=2*c+d m (2*i+1) := by
  unfold d c Q
  omega

#print axioms cal_span
#print axioms link_span
#print axioms ask_span
end Fixed.Tri
