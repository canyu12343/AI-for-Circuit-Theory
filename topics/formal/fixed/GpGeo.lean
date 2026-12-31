import GpGeoInject
import GpGeoAsk
import GpGeoLink

namespace Fixed.Tri
open Geo

variable {m t u x y n : Nat}

private theorem insert_sp {x y : Nat} {l : List Nat} (h : x+Q≤y)
    (p : Spaced (y::l)) : Spaced (x::y::l) := by
  refine List.pairwise_cons.mpr ⟨fun z hz => ?_,p⟩
  rcases List.mem_cons.mp hz with rfl|hz
  · exact h
  have q := (List.pairwise_cons.mp p).1 z hz
  omega

private theorem z_gap (m t k : Nat) : z m t k+Q≤z m t (k+1) := by
  have q : Q≤start m := by unfold start B Q; omega
  have base : Q≤3^k*(4*start m) :=
    Nat.le_trans (by omega : Q≤4*start m) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  rw [z,z,Nat.pow_succ,Nat.mul_comm (3^k) 3,Nat.mul_assoc 3, Nat.add_right_comm]
  have a := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right t
    (Nat.mul_le_mul_left 4 (Nat.le_succ (k+1))))
  exact Nat.add_le_add (by omega) a

theorem cal_sp (ht : t<4*m+15) : Spaced (cal m t) := by
  have seed : Q≤p m t := by
    unfold p Tri.seed
    split
    · exact Nat.le_refl _
    split
    · decide
    split
    · unfold start B Q; omega
    unfold h Q; omega
  have first : p m t+Q≤z m t 0 := by
    have hp : p m t≤start m := seed_le (op_range ht)
    simp only [z,Nat.pow_zero,Nat.one_mul]
    omega
  exact insert_sp (by rw [Nat.zero_add];exact seed) (insert_sp first
    (insert_sp (z_gap m t 0) (insert_sp (z_gap m t 1)
      (insert_sp (z_gap m t 2) (insert_sp (z_gap m t 3)
        (insert_sp (z_gap m t 4) (by simp [Spaced])))))))

private theorem classify (ht : t<4*m+15) (a : Inc (cal m t) x n) :
    (x=0 ∧ n=p m t) ∨
    ∃ i j, i<j ∧ Spot m t i x ∧ Spot m t j (x+n) := by
  obtain ⟨i,v⟩ := indexed a.1
  obtain ⟨j,q⟩ := indexed a.2.1
  have hn := a.2.2
  have h : i.val≤j.val := order ht v q hn
  by_cases u : i.val<j.val
  · exact .inr ⟨i,j,u,v,q⟩
  have e : i=j := Fin.ext (by omega)
  subst j
  by_cases z : i=0
  · subst i
    left
    unfold Spot at v q
    rw [coord_zero] at v q
    omega
  have := unique_site v z
  have := unique_site q z
  omega

theorem cal_small (ht : t<4*m+15) (a : Inc (cal m t) x n) (h : n≤start m) :
    n=p m t := by
  rcases classify ht a with a|⟨_,_,k,v,q⟩
  · exact a.2
  exact False.elim (Nat.not_lt_of_ge h (Geo.range ht v q k).2.2)

theorem cal_unique (ht : t<4*m+15) : Unique (cal m t) := by
  intro x y n a b
  have hp : p m t≤start m := seed_le (op_range ht)
  rcases classify ht a with ⟨rfl,rfl⟩|⟨i,j,k,v,q⟩
  · rcases classify ht b with ⟨rfl,_⟩|⟨_,_,k,v,q⟩
    · rfl
    exact False.elim (Nat.not_lt_of_ge hp (Geo.range ht v q k).2.2)
  rcases classify ht b with ⟨_,e⟩|⟨f,g,h,u,r⟩
  · have := (Geo.range ht v q k).2.2
    omega
  obtain ⟨rfl,rfl⟩ := indices ht ht v q k u r h
  have e : j≠0 := by
    intro z
    have l : i.val<j.val := k
    rw [z] at l
    exact Nat.not_lt_zero _ l
  have := unique_site q e
  have := unique_site r e
  omega

theorem cal_diff (ht : t<4*m+15) (hu : u<4*m+15) (ne : t≠u)
    (a : Inc (cal m t) x n) (b : Inc (cal m u) y n) :
    n=p m t ∧ n=p m u := by
  by_cases d : n≤start m
  · exact ⟨cal_small ht a d,cal_small hu b d⟩
  have pt : p m t≤start m := seed_le (op_range ht)
  have pu : p m u≤start m := seed_le (op_range hu)
  rcases classify ht a with ⟨_,e⟩|⟨i,j,k,v,q⟩
  · omega
  rcases classify hu b with ⟨_,e⟩|⟨f,g,h,w,r⟩
  · omega
  obtain ⟨rfl,rfl⟩ := indices ht hu v q k w r h
  have e : j≠0 := by
    intro z
    have l : i.val<j.val := k
    rw [z] at l
    exact Nat.not_lt_zero _ l
  have := unique_site q e
  have := unique_site r e
  exact False.elim (ne (Geo.inject ht hu v w k (by omega)))

#print axioms cal_sp
#print axioms cal_small
#print axioms cal_unique
#print axioms cal_diff
end Fixed.Tri
