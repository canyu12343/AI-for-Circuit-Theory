import BcWide
namespace WordBits
set_option maxHeartbeats 2500000
variable {a n k R w:Nat}

/-- The fixed-input ratio for either MSB or word-length indexing. -/
theorem shifted (hn:2≤n) (R:Nat) :
    ∃k:Nat,3≤k ∧ Beats (4*k-2) k R (targets (2*k) k) (units n) ∧
      Beats (4*k-2) k R (targets (2*k) k) (indexCost n) := by
  let k:Nat:=(R+1)*(n+5)
  have ek:(k:Int)=(R+1:Int)*(n+5):=by simp [k]
  have hk:7≤k:=by
    have:=Int.mul_nonneg (show 0≤(R:Int) by omega) (show 0≤(n:Int)+5 by omega)
    rw [Int.add_mul,Int.one_mul] at ek
    omega
  have v:Valid (2*k) k:=⟨by omega,by omega,by omega⟩
  have b:2*k+2*k≤(4*k-2)+2:=by omega
  have d:(R:Int)*improved (2*k) k n < baseline (2*k) k n:=by
    have r:(R:Int)*(n+5)<k:=by rw [Int.add_mul,Int.one_mul] at ek;omega
    have up:improved (2*k) k n≤((k:Int)+1)*(n+5):=by unfold improved;grind
    have bound:=Int.mul_le_mul_of_nonneg_left up (show 0≤(R:Int) by omega)
    rw [Int.mul_left_comm (R:Int)] at bound
    have step:=Int.mul_lt_mul_of_pos_left r (show 0<(k:Int)+1 by omega)
    have rest:(k+1:Int)*k≤baseline (2*k) k n:=by
      have e:=Int.mul_nonneg (show 0≤(k:Int) by omega) (show 0≤(n:Int)+2*k-1 by omega)
      unfold baseline
      grind
    omega
  refine ⟨k,by omega,exact hn v (by omega) b d,?_⟩
  obtain ⟨s,g⟩:=both v.large b
  have l:total (units n) (long (2*k) k)=improved (2*k) k n:=by
    have cost:=long_cost hn v.large (k-1)
    rw [show k-1+1=k by omega] at cost
    exact cost
  refine ⟨nodup _ _,v.away,count _ _,shape v b,_,_,s.1,s.2.1,s.2.2,g.1,g.2.1,g.2.2,?_,?_⟩
  · rw [shift_origin,l,g.2.2,improved]
    have:=Int.mul_nonneg (show (0:Int)≤k+1 by omega) (show (0:Int)≤n by omega)
    omega
  intro q sol len
  have eq:=Nat.le_antisymm len (least v sol)
  refine ⟨eq,?_⟩
  rw [shift_origin,shift_origin,g.2.2,eq]
  by_cases hr:R=0
  · rw [hr]
    have:=Int.mul_nonneg (show (0:Int)≤k by omega)
      (show (0:Int)≤(n:Int)+↑(2*k)+k-2 by omega)
    rw [(bill hn v sol len).2,baseline]
    grind
  have :=Int.mul_le_mul_of_nonneg_right (show 1≤(R:Int) by omega) (show (0:Int)≤↑(k+1:Nat) by omega)
  rw [l,(bill hn v sol len).2,Int.mul_sub]
  omega

theorem ordinary_width (hk:6≤k) :
    width k<input k ∧
    ∀f:Cell→Int, flexible (input k) f → Beats (width k) k 1 (targets (start k) k) f := by
  obtain ⟨v,h,b,z⟩:=limits hk
  refine ⟨z,?_⟩
  intro g hg
  apply robust hg h v (by omega) b
  have p:=poly_bound hk
  have top:0≤improved (start k) k (input k)+1:=by
    have:=Int.mul_nonneg (show 0≤(k:Int)+1 by omega) (show 0≤(input k:Int) by omega)
    rw [improved]
    omega
  have l:=Int.mul_le_mul_of_nonneg_right (show (k:Int)≤2*k-5 by omega) top
  apply Classical.byContradiction;intro no
  have r:=Int.mul_le_mul_of_nonneg_left (show baseline (start k) k (input k)-k≤improved (start k) k (input k)+1 by omega) (show 0≤(k:Int) by omega)
  omega

#print axioms forced
#print axioms perm_short
#print axioms exact
#print axioms example16
#print axioms unbounded
#print axioms shifted
#print axioms nearly_two
#print axioms ordinary_width
end WordBits
