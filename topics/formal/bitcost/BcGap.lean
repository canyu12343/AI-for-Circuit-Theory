import BcChallenge

namespace WordBits
set_option maxHeartbeats 2000000
variable {a k n R w : Nat} {f:Cell→Int}

theorem low_estimate (h:flexible n f) (hn:2≤n) (ha:4≤a) (k:Nat) :
    baseline a k n-k≤total f (short a k) := by
  have g:(total (units n) (short a k):Int)-k≤total f (short a k):=by
    induction k with
    | zero=>simp [total,short]
    | succ k ih=>
      have t:2≤a+2*k:=by omega
      have lo:=(h (direct (a+2*k)) rfl).1
      rw [(direct_price hn t).1] at lo
      rw [short,total_cons,total_cons,(exact_prices hn t).1]
      omega
  rw [short_cost hn ha] at g
  exact g

theorem high_estimate (h:flexible n f) (hn:2≤n) (ha:4≤a) (k:Nat) :
    0<total f (long a (k+1)) ∧ total f (long a (k+1))≤improved a (k+1) n+1 := by
  have hi:0<total f (long a (k+1)) ∧ total f (long a (k+1))≤total (units n) (long a (k+1))+1:=by
    induction k with
    | zero=>
      have d:=h (direct a) rfl
      have v:=h helper rfl
      have t:2≤a:=by omega
      rw [(direct_price hn t).1] at d
      rw [(seed_price hn).1] at v
      have u:=exact_prices hn t
      simp only [long,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,u.1,u.2.1]
      omega
    | succ k ih=>
      have v:=h (extend (a+2*k)) rfl
      have t:2≤a+2*k:=by omega
      rw [(ext_price hn t).1] at v
      rw [long,total_cons,total_cons,(exact_prices hn t).2.2]
      omega
  rw [long_cost hn ha] at hi
  exact hi

theorem robust (h:flexible n f) (hn:2≤n) (v:Valid a k) (hk:1≤k) (b:a+2*k≤w+2)
    (d:(R:Int)*(improved a k n+1) < baseline a k n-k) :
    Beats w k R (targets a k) f := by
  obtain ⟨s,g⟩:=both v.large b
  have hi:0<total f (long a k) ∧ total f (long a k)≤improved a k n+1:=by
    obtain ⟨j,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
    exact high_estimate h hn v.large j
  refine ⟨nodup a k,v.away,count a k,shape v b,_,_,s.1,s.2.1,s.2.2,g.1,g.2.1,g.2.2,hi.1,?_⟩
  intro q t z
  have lo:=low_estimate h hn v.large k
  have le:=Int.mul_le_mul_of_nonneg_left hi.2 (show 0≤(R:Int) by omega)
  rw [total_perm (f:=f) (perm_short v t z)]
  exact ⟨Nat.le_antisymm z (least v t),by omega⟩

/-- For any fixed input parameter n ≥ 2 and any integer factor R,
    one extra adder beats *every* shortest graph by more than that factor.
    The same targets work even with adversarial carry decisions. -/
theorem unbounded (hn:2≤n) (R:Nat) :
    ∃k:Nat,3≤k ∧ ∀f:Cell→Int,flexible n f→Beats (4*k-2) k R (targets (2*k) k) f := by
  let k:Nat:=(R+1)*(n+5)
  have ek:(k:Int)=(R+1:Int)*(n+5):=by simp [k]
  have ge:7≤k:=by
    have:=Int.mul_nonneg (show 0≤(R:Int) by omega) (show 0≤(n:Int)+5 by omega)
    rw [Int.add_mul,Int.one_mul] at ek
    omega
  refine ⟨k,by omega,?_⟩
  intro g hg
  apply robust hg hn ⟨by omega,by omega,by omega⟩ (by omega) (by omega)
  have r:(R:Int)*(n+5)<k:=by rw [Int.add_mul,Int.one_mul] at ek;omega
  have up:improved (2*k) k n+1≤((k:Int)+1)*(n+5):=by unfold improved;grind
  have bound:=Int.mul_le_mul_of_nonneg_left up (show 0≤(R:Int) by omega)
  rw [Int.mul_left_comm (R:Int)] at bound
  have step:=Int.mul_lt_mul_of_pos_left r (show 0<(k:Int)+1 by omega)
  have rest:(k+1:Int)*k≤baseline (2*k) k n-k:=by
    have e:=Int.mul_nonneg (show 0≤(k:Int) by omega) (show 0≤(n:Int)+2*k-2 by omega)
    unfold baseline
    grind
  omega

#print axioms robust
#print axioms unbounded
end WordBits
