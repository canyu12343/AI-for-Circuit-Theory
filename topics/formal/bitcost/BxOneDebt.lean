import BxOneCore
namespace WordBits.One
set_option maxHeartbeats 1850000
variable {a b i j k n p r w:Nat} {x y u z:Int} {l:Net} {c:Cell}

variable {d:Nat}

/-- A possible future discount of size d. If d is positive it is
    reserved for one specific, as yet unavailable, Mersenne label. -/
def Pending (a:Nat) (u:Int) (l:Net) (d:Nat) : Prop :=
  d=0 ∨ (u∈labels l ∧ ∃i p,InBand a i ∧ i<p ∧ d=p-i ∧ Pick i u ∧ 2^p≤u ∧ M i∉labels l)

/-- No negative increment is possible from a regular unshifted parent. -/
theorem helper_nonneg (g:Proper n w c) (big:1<c.z) (pool:InPool a c.y) :
    0≤delta n c:=by
  by_cases lt:delta n c<0
  · obtain ⟨_,_,hi,eq,_⟩:=g.negative big lt
    have lo:=Int.mul_le_mul_of_nonneg_left g.left.1 (Int.le_of_lt (pos c.p))
    have y0:=pos c.p
    rcases pool with y|⟨j,_,y⟩
    · omega
    have jp:c.p≤j:=by
      by_cases le:j≤c.p
      · have:=up le;unfold M at y;omega
      omega
    obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le jp
    have f:Trace c.z c.p:=by
      rw [hk,M,Int.pow_add] at y
      exact ⟨2^k-c.x,by rw [Int.mul_sub];omega⟩
    have:=(f.tall g.out big).1
    omega
  omega

/-- If a target receives a discount, its unshifted parent has to be u. -/
theorem discount (h:Clean a n w u (c::l)) (hz:c.z=M i) (hi:InBand a i)
    (neg:delta n c<0) : c.y=u ∧ Pick i u ∧ i<c.p ∧ 2^c.p≤u ∧ delta n c=(i:Int)-c.p:=by
  obtain ⟨g,_,hy,_⟩:=h.step
  have lg:2≤i:=by have:=hi.1;have:=h.high;omega
  have big:1<c.z:=by have:=large lg;omega
  have yu:c.y=u:=by
    by_cases ne:c.y≠u
    · have:=helper_nonneg g big (h.tail.node hy ne);omega
    exact Classical.byContradiction ne
  obtain ⟨s,_,lt,_,f⟩:=g.negative big neg
  rw [hz,span_M lg] at lt f
  obtain ⟨pick,_,le⟩:=related g.left.1 g.ok s hz lt
  rw [yu] at pick le
  exact ⟨yu,pick,lt,le,f⟩

/-- The effective price of a target (after using any newly available
    discount) is nonnegative, and the tail can supply the reserve. -/
theorem target_step (h:Clean a n w u (c::l)) (hz:c.z=M i) (hi:InBand a i)
    (ne:c.z≠u) (pd:Pending a u (c::l) d) : ∃d':Nat, Pending a u l d' ∧
    delta n c+d'-d=max (delta n c) 0:=by
  by_cases neg:delta n c<0
  · obtain ⟨yu,pick,lt,le,f⟩:=discount h hz hi neg
    have d0:d=0:=by
      rcases pd with pd|⟨_,j,p,_,_,_,pj,_,e⟩
      · exact pd
      have := exclusive pj pick
      subst j
      exact (e (List.mem_cons.mpr (.inl hz.symm))).elim
    have m:u∈labels l:=by
      have y:=h.step.2.2.1
      rw [yu] at y
      rcases List.mem_cons.mp y with rfl|m
      · have:=exclusive pick (show Pick 1 1 from whole 1)
        have:=h.high;have:=hi.1;omega
      exact m
    have e:M i∉labels l:=fun b=>h.step.2.2.2 (List.mem_cons_of_mem _ (hz.symm ▸ b))
    exact ⟨c.p-i,.inr ⟨m,i,c.p,hi,lt,rfl,pick,le,e⟩,by omega⟩
  refine ⟨d,?_,by omega⟩
  rcases pd with pd|⟨m,j,p,hj,e,t,pj,b,r⟩
  · exact .inl pd
  exact .inr ⟨(List.mem_cons.mp m).resolve_left (Ne.symm ne),j,p,hj,e,t,pj,b,
    fun x=>r (List.mem_cons_of_mem _ x)⟩

/-- Any positive reserve after producing u is fully funded by that
    gate. Its gain is limited by the as yet unavailable M_j. -/
theorem helper_step (h:Clean a n w u (c::l)) (hz:c.z=u)
    (pd:Pending a u (c::l) d) : (d:Int)≤delta n c ∧
    (d≠0→∀e,Trace c.z e→(e:Int)-gain n c≤delta n c-d):=by
  obtain ⟨g,_,hy,ne⟩:=h.step
  have big:1<c.z:=by have:=g.out.1;have:=h.notone (z:=c.z) List.mem_cons_self;omega
  have na:u∉labels l:=fun m=>ne (List.mem_cons_of_mem _ (hz.symm ▸ m))
  have pool:=h.tail.rooted na hy
  have ng:=helper_nonneg g big pool
  rcases pd with rfl|⟨_,j,p,bj,lt,eq,pj,lo,abs⟩
  · exact ⟨by omega,fun r=>(r rfl).elim⟩
  rw [←hz] at pj lo
  have gj:gain n c≤j:=by
    by_cases lt:j<gain n c
    · have py:=Pick_pass pj g lt
      rcases pool with y|⟨q,_,y⟩
      · rw [y] at py
        have:=exclusive py (show Pick 1 1 from whole 1)
        have:=bj.1;have:=h.high;omega
      rw [y] at py
      have:=exclusive py (whole q)
      subst q
      rcases List.mem_cons.mp hy with f|f
      · have:=M_eq1 (y.symm.trans f)
        have:=bj.1;have:=h.high;omega
      exact (abs (List.mem_cons_of_mem _ (y ▸ f))).elim
    omega
  have sz:p<span c.z:=by
    by_cases le:span c.z≤p
    · have:=up le
      have:=(g.out.range big).2.1
      omega
    omega
  have low:=g.low
  exact ⟨by omega,fun _ _ t=>by have:=t.bound pj;omega⟩

#print axioms helper_step
#print axioms target_step

end WordBits.One
