import BxDebt
namespace WordBits.Many
set_option maxHeartbeats 1200000
variable {i j h p w:Nat} {x y z:Int}

def Cong (p:Nat) (x y:Int) := ∃q:Int,x=y+2^p*q
theorem Cong.flip (e:Cong p x y) : Cong p y x:=by
  obtain ⟨q,rfl⟩:=e
  exact ⟨-q,by rw [Int.mul_neg]; omega⟩

theorem Cong.step (e:Cong p x y) (t:Cong p y z) : Cong p x z:=by
  obtain ⟨q,rfl⟩:=e
  obtain ⟨s,rfl⟩:=t
  exact ⟨s+q,by rw [Int.mul_add];omega⟩

theorem Cong.cut (e:Cong p x y) (hp:h≤p) : Cong h x y:=by
  obtain ⟨q,rfl⟩:=e
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hp
  exact ⟨2^j*q,by rw [Int.pow_add,Int.mul_assoc]⟩

theorem Cong.same (e:Cong p x y) (px:0≤x) (py:0≤y) (sx:x<2^p) (sy:y<2^p) : x=y:=by
  obtain ⟨q,eq⟩:=e
  rcases Int.lt_trichotomy q 0 with l|z|r
  · have:=Int.mul_le_mul_of_nonneg_left (show q≤ -1 by omega) (Int.le_of_lt (pos p))
    omega
  · rw [z,Int.mul_zero,Int.add_zero] at eq;exact eq
  have:=Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) (Int.le_of_lt (pos p))
  omega

theorem Cong.mark (e:Cong p x (M j)) (hp:j<p) : Pick j x:=by
  obtain ⟨q,rfl⟩:=e.cut hp
  exact ⟨1+2*q,by omega,by rw [Int.pow_succ,Int.mul_assoc,Int.mul_add,M];omega⟩

theorem Cong.tall (e:Cong p x (M j)) (hp:j<p) (g:Good w x) (ne:x≠M j) : p<span x:=by
  have px:=g.1
  by_cases ge:span x≤p
  · have hi:x<2^p:=by
      by_cases low:x=1
      · have:=up (show 1≤p by omega);omega
      have:=(g.range (by omega)).2.1
      have:=up ge;omega
    have:=up (show j≤p by omega)
    have:=pos j
    exact (ne (e.same (by omega) (by unfold M;omega) hi (by unfold M;omega))).elim
  omega

theorem Cong.low (e:Cong h x (M i)) (g:Good w x) (nx:1<x) (hi:span x<h) : i<h ∧ x=M i:=by
  by_cases le:i<h
  · exact ⟨le,Classical.byContradiction fun ne=>by have:=e.tall le g ne;omega⟩
  obtain ⟨j,ej⟩:=Nat.exists_eq_add_of_le (show h≤i by omega)
  have u:Cong h (M i) (M h):=⟨2^j-1,by rw [ej,M,M,Int.pow_add,Int.mul_sub,Int.mul_one];omega⟩
  have:=up hi
  rw [Int.pow_succ] at this
  have:=(g.range nx).2.1
  have:=pos (span x)
  have v:=(e.step u).same (by omega) (by unfold M;omega) (by omega) (by unfold M;omega)
  unfold M at v
  omega

theorem Cong.pass {n:Nat} {c:Cell} (g:Proper n w c) (hp:0<gain n c) :
    Cong (gain n c) c.z c.y:=g.pass hp

#print axioms Cong.tall
#print axioms Cong.low
end WordBits.Many
