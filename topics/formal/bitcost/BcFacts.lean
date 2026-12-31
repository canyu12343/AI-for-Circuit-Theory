import BcRoot

namespace WordBits
set_option maxHeartbeats 1500000
variable {a i j k p:Nat}

theorem sum_eq (hj:2≤j) (hk:2≤k) (hp:1≤p)
    (e:2^p*M i=M j+M k) : i=j ∧ i=k := by
  have step:p=1:=by
    by_cases h:p=1
    · exact h
    obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show 2≤p by omega)
    obtain ⟨s,hs⟩:=Nat.exists_eq_add_of_le hj
    obtain ⟨t,ht⟩:=Nat.exists_eq_add_of_le hk
    rw [hr,Int.pow_add,Int.mul_assoc,hs,ht,show M (2+s)=(2:Int)^2*2^s-1 by rw [M,Int.pow_add],show M (2+t)=(2:Int)^2*2^t-1 by rw [M,Int.pow_add]] at e
    omega
  subst p
  unfold M at e
  have bound {x y:Nat} (le:x≤y) (eq:2*(2:Int)^i=2^x+2^y) : i=x ∧ i=y := by
    have il:x≤i:=by
      by_cases lt:i<x
      · have h:=up lt
        rw [Int.pow_succ] at h
        have:=pos y
        omega
      omega
    have hv:=up il
    by_cases h:i<y
    · have ht:=up h
      rw [Int.pow_succ] at ht
      have:=pos x;omega
    have ht:=up (show y≤i by omega)
    exact ⟨inj (by omega),inj (by omega)⟩
  rcases Nat.le_total j k with h|h
  · exact bound h (by omega)
  exact (bound h (by omega)).symm

theorem diff_ne (hi:InBand a i) (hj:InBand a j) (hk:InBand a k) (ha:4≤a)
    (e:2^p*M i=M j-M k) : False := by
  have t:=hi.1
  have p0:=Int.mul_pos (pos p) (show 0<M i by have:=large (i:=i) (by omega);omega)
  have lt:k<j:=by
    by_cases h:j≤k
    · have:=up h
      have ne:M j≤M k:=by unfold M;omega
      omega
    omega
  obtain ⟨d,eq⟩:=Nat.exists_eq_add_of_le (show k≤j by omega)
  have z:d<i:=by have:=hj.2.1;have:=hk.1;omega
  have ea:M j-M k=2^k*M d:=by rw [eq,M,M,M,Int.pow_add,Int.mul_sub,Int.mul_one];omega
  have r:=odd_cancel (odd (i:=i) (by omega)) (odd (i:=d) (by omega)) (e.trans ea)
  have h:=r.2
  unfold M at h
  have:=inj (i:=i) (j:=d) (by omega)
  omega

def Relation (p:Nat) (x y z:Int) := 2^p*x=y+z ∨ 2^p*x=y-z ∨ 2^p*x=z-y

theorem all_large (ha:4≤a) (hp:1≤p) (hi:InBand a i) (hj:InBand a j) (hk:InBand a k)
    (h:Relation p (M i) (M j) (M k)) : i=j ∧ i=k := by
  rcases h with h|h|h
  · exact sum_eq (by have:=hj.1;omega) (by have:=hk.1;omega) hp h
  · exact (diff_ne hi hj hk ha h).elim
  exact (diff_ne hi hk hj ha h).elim

theorem two_roots (hi:4≤i) (h:Relation p 1 1 (M i)) : i=p := by
  have e:=large (show 2≤i by omega)
  have u:=pos p
  by_cases k:p≤1
  · have:=up k
    have:=up hi
    unfold M Relation at *
    omega
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show 2≤p by omega)
  obtain ⟨s,hs⟩:=Nat.exists_eq_add_of_le (show 2≤i by omega)
  apply inj
  unfold M Relation at *
  rw [hr,hs,Int.pow_add,Int.pow_add] at h ⊢
  omega

theorem single_root (hi:i%2=0) (hj:j%2=0) :
    ¬ Relation p 1 (M i) (M j) ∧ ¬ Relation p (M i) 1 (M j) ∧ ¬ Relation p (M i) (M j) 1 := by
  obtain ⟨u,hu⟩:=residue hi
  obtain ⟨v,hv⟩:=residue hj
  have np:=nonresidue p
  unfold Relation
  rw [hu,hv,Int.mul_left_comm (2^p) 3]
  omega

end WordBits
