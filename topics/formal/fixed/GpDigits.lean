import GpSpan

namespace Fixed.Tri
open Build

def Targets (m w : Nat) : Prop :=
  (∀ t<4*m+15, Odd (C m t) ∧ 1<C m t ∧ Fits w (C m t)) ∧
  (∀ i<m, Odd (P i) ∧ 1<P i ∧ Fits w (P i)) ∧
  (∀ j<2*m, Odd (T m j) ∧ 1<T m j ∧ Fits w (T m j))

variable {m i j t : Nat}

theorem binary_range {l : List Nat} {w : Nat} (hs : ∀ n∈l, n<w) :
    Fits (w+l.length) (binary l) := by
  induction l with
  | nil =>
    unfold Fits
    rw [binary_nil,Int.natAbs_zero]
    exact Nat.two_pow_pos _
  | cons n l ih =>
    have a := hs n (by simp)
    have y := ih (fun k h => hs k (List.mem_cons_of_mem _ h))
    have x : Fits w ((2:Int)^n) := by
      unfold Fits
      rw [Int.natAbs_pow]
      exact Nat.pow_lt_pow_right (by decide) a
    rw [List.length_cons,←Nat.add_assoc,binary_cons]
    exact (x.widen (Nat.le_add_right _ _)).add y

theorem odd_list {l : List Nat} (len : l≠[]) (h : ∀ n∈l,0<n) :
    Odd (binary (0::l)) ∧ 1<binary (0::l) := by
  have hp := binary_pos (List.length_pos_iff.mpr len)
  have he := binary_even h
  rw [binary_cons,Int.pow_zero]
  exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem C_odd (m t : Nat) : Odd (C m t) ∧ 1<C m t := by
  have a := z_start m t
  have b : z m t 0 < z m t 1 := z_step m t 0
  have c : z m t 1 < z m t 2 := z_step m t 1
  have d : z m t 2 < z m t 3 := z_step m t 2
  have e : z m t 3 < z m t 4 := z_step m t 3
  have f : z m t 4 < z m t 5 := z_step m t 4
  have q : 0<p m t := seed_pos _ _
  apply odd_list (l:=[p m t,z m t 0,z m t 1,z m t 2,z m t 3,z m t 4,z m t 5]) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro n hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem P_odd (i : Nat) : Odd (P i) ∧ 1<P i := by
  have a := e_pos i
  apply odd_list (l:=[g₁,r,r+g₂,e i,e i+c]) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro n hn
  rcases hn with rfl|rfl|rfl|rfl|rfl <;> first | decide | omega

theorem T_odd (m j : Nat) : Odd (T m j) ∧ 1<T m j := by
  have a := s_pos m j
  have b := d_pos m j
  apply odd_list (l:=[d m j,s m j,s m j+h m j]) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro n hn
  rcases hn with rfl|rfl|rfl <;> omega

theorem C_fit (ht : t<4*m+15) : Fits (linear m+8) (C m t) :=
  binary_range (cal_span ht)
theorem P_fit (hi : i<m) : Fits (B₀ m+6) (P i) :=
  binary_range (link_span hi)
theorem T_fit (hj : j<2*m) : Fits (B m+4) (T m j) :=
  binary_range (ask_span hj)

theorem target_bound (m : Nat) : Targets m (500000000008*(m+1)) := by
  have p := start_le m
  have q := B₀_lt m
  unfold linear at p
  refine ⟨fun t h => ⟨(C_odd m t).1,(C_odd m t).2,?_⟩,
    fun i h => ⟨(P_odd i).1,(P_odd i).2,?_⟩,fun j h => ⟨(T_odd m j).1,(T_odd m j).2,?_⟩⟩
  · exact (C_fit h).widen (by unfold linear; omega)
  · exact (P_fit h).widen (by omega)
  exact (T_fit h).widen (by omega)

#print axioms target_bound
end Fixed.Tri
