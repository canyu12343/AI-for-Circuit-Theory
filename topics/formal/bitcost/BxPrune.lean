import BxMany
namespace WordBits
set_option maxHeartbeats 1600000
variable {a k n w:Nat} {u c:Cell} {l G:Net} {b:Int} {T:List Int}

theorem Proper.tariff_nn (o:Proper n w c) (hb:(w:Int)≤b) : 0≤tariff n b c:=by
  have:=o.balance
  have:=o.low
  have:=o.gain_le
  have:=o.p
  unfold tariff
  by_cases e:c.z=1
  · have t:span c.z=0:=by rw [e,span_one]
    have x:=o.left.exact o.hn o.two
    have z:=o.out.exact o.hn o.two
    rcases o.ok.1 with h|h
    · have zero:carry n c=0:=by unfold carry;split <;> omega
      omega
    have hw:1≤w:=by
      by_cases f:w=0
      · have hi:=o.out.2.2;rw [f] at hi;omega
      omega
    omega
  have:=(o.out.range (by have:=o.out.1;omega)).2.2.1
  omega

theorem prune (two:2≤n) (hn:w≤n) (hb:(w:Int)≤b)
    (o:Legal G) (fit:Fits G w) :
    ∃l:Net, Legal l ∧ Fits l w ∧ (1::labels l).Nodup ∧ 1::labels G⊆1::labels l ∧
      total (tariff n b) l≤total (tariff n b) G:=by
  induction o with
  | base=>exact ⟨[],.base,fit,by simp [labels],fun _ h=>h,Int.le_refl _⟩
  | @step c g old x y ok ih=>
    obtain ⟨t,leg,feas,nd,sub,low⟩:=ih fit.tail
    rw [total_cons]
    by_cases found:c.z∈1::labels t
    · have h:=Legal.proper two hn (Legal.step old x y ok) fit (List.mem_cons_self (a:=c))
      refine ⟨t,leg,feas,nd,?_,by have:=h.tariff_nn hb;omega⟩
      intro u m
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      rcases List.mem_cons.mp m with rfl|m
      · exact found
      exact sub (List.mem_cons_of_mem _ m)
    refine ⟨c::t,.step leg (sub x) (sub y) ok,?_,?_,?_,?_⟩
    · intro d mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact fit _ List.mem_cons_self
      exact feas _ m
    · have h:=List.nodup_cons.mpr ⟨found,nd⟩
      exact (List.Perm.swap _ _ _).nodup h
    · intro u m
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      have:=sub (List.mem_cons_of_mem _ m)
      exact List.mem_cons.mpr ((List.mem_cons.mp this).imp_right (List.mem_cons_of_mem _))
    rw [total_cons]
    omega

theorem total_tariff (n:Nat) (b:Int) (l:Net) :
    total (tariff n b) l=total (units n) l+l.length*(b-n-1):=by
  induction l with
  | nil=>simp [total]
  | cons c t ih=>
    rw [total_cons,total_cons,ih,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,tariff,delta]
    omega

theorem as_index (n:Nat) : tariff n n=indexCost n:=by
  funext c;unfold tariff delta indexCost;omega

theorem as_units (n:Nat) : tariff n (n+1)=units n:=by
  funext c;unfold tariff delta;omega

#print axioms prune
#print axioms total_tariff
end WordBits
