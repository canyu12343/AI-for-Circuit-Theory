import BySignal
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {C:Int}

theorem profile (cl:Clean a n w z l) (used:z∈labels l) (o:Other z)
    (cap:w+2≤2*a) : ∃p C,Mark a w p C z:=by
  obtain ⟨p,K⟩:=pick_exists (cl.legal.good cl.fit used).1
  obtain ⟨C,odd,e⟩:=K
  have h:1≤C:=by
    by_cases bad:C≤0
    · have:=Int.mul_le_mul_of_nonneg_left bad (Int.le_of_lt (pos p))
      have:=(cl.legal.good cl.fit used).1;omega
    omega
  have m:C≠1:=by
    intro v
    rw [v,Int.mul_one] at e
    exact o p (by unfold M;omega)
  exact ⟨p,C,cl.high,cap,odd,by omega,e⟩

theorem unshifted (cl:Clean a n w z (c::l)) (o:Other z)
    (hi:InBand a i) (out:c.z=M i) (pg:2≤gain n c) : c.y=z:=by
  by_cases ne:c.y≠z
  · obtain ⟨g,x,y,fresh⟩:=cl.step
    have:=cl.high;have:=hi.1
    have left:c.x=z:=by
      by_cases f:c.x≠z
      · have d:=forced (by omega) hi (cl.tail.node x f) (cl.tail.node y ne)
          (fun e=>fresh (e.symm ▸ x)) g.ok out
        have eq:gain n c=0:=by rw [d];rfl
        omega
      exact Classical.byContradiction f
    have tr:Trace c.z i:=by rw [out];exact Trace.full i
    have tag:=((tr.drop (show 2≤i by omega)).pass g (by decide) pg).mod4
    rcases cl.tail.node y ne with eq|⟨j,_,eq⟩
    · omega
    obtain ⟨_,_,rel⟩:=shift_form g (by omega)
    rcases rel with f|f
    · obtain ⟨b,_,e,_⟩:=diff_index g.left.2.1 g.left.1 (p:=c.p) (j:=i) (k:=j) (by omega)
      exact (o b (left.symm.trans e)).elim
    obtain ⟨b,_,e,_⟩:=diff_index g.left.2.1 g.left.1 (p:=c.p) (j:=j) (k:=i) (by omega)
    exact (o b (left.symm.trans e)).elim
  exact Classical.byContradiction ne

theorem classify (cl:Clean a n w z (c::l)) (o:Other z) (f:Mark a w p C z)
    (hi:InBand a i) (out:c.z=M i) (pg:2≤gain n c) : Signal a w p C z i:=by
  have y:=unshifted cl o hi out pg
  obtain ⟨g,x,_,_⟩:=cl.step
  obtain ⟨gp,_,rel⟩:=shift_form g (by omega)
  have tag:Pick p c.y:=by rw [y];exact ⟨C,f.odd,f.val⟩
  have t:=(show Pick i c.z by rw [out];exact whole i)
  have px:=Int.mul_pos (pos c.p) (show 0<c.x from g.left.1)
  refine ⟨hi,?_⟩
  rcases Nat.lt_trichotomy i c.p with lt|eq|lt
  · exact .inl (exclusive (Pick_pass t g (by omega)) tag)
  · have z0:=Int.mul_le_mul_of_nonneg_left g.left.1 (Int.le_of_lt (pos c.p))
    rcases rel with ⟨_,e⟩|⟨_,e⟩
    · rw [out,eq,M] at e
      have:=g.right.1;omega
    have nx:c.x≠z:=by
      have:=Int.mul_le_mul_of_nonneg_right (up (Nat.zero_le c.p)) (by have:=g.left.1;omega : 0≤c.x)
      have:=g.out.1;omega
    obtain ⟨j,ex⟩:=pool_coeff (cl.tail.node x nx)
    rw [out,eq,ex,join,y] at e
    exact (o _ e).elim
  have ltval:2^c.p*c.x<(2:Int)^w:=by
    have:=g.right.1;have:=g.right.2.2;have:=g.out.1;have:=g.out.2.2
    rcases rel with u|u <;> omega
  have typ:c.x=1 ∨ c.x=z ∨ ∃j,InBand a j ∧ c.x=M j:=by
    by_cases e:c.x=z
    · exact .inr (.inl e)
    exact (cl.tail.node x e).imp_right Or.inr
  have eq:(2:Int)^i=2^c.p*2^(i-c.p):=by rw [←Int.pow_add,show c.p+(i-c.p)=i by omega]
  have odd:(2:Int)^(i-c.p)%2=0:=by
    obtain ⟨v,e⟩:=Nat.exists_eq_add_of_le (show 1≤i-c.p by omega)
    rw [e,Int.pow_add];omega
  have ox:=g.left.2.1
  have val:z+1=2^p*C:=f.val
  have posp:=Int.ne_of_gt (pos c.p)
  unfold M at out
  rcases rel with u|u
  · have add:c.y+1=2^c.p*(2^(i-c.p)-c.x):=by rw [Int.mul_sub];omega
    have ep:=exclusive (show Pick c.p c.y from ⟨_,by omega,add⟩) tag
    subst p
    have r:=(Int.mul_eq_mul_left_iff posp).mp (show 2^c.p*C=2^c.p*(2^(i-c.p)-c.x) by omega)
    exact .inr ⟨by omega,lt,c.x,typ,ltval,.inl (by omega)⟩
  have add:c.y+1=2^c.p*(2^(i-c.p)+c.x):=by rw [Int.mul_add];omega
  have ep:=exclusive (show Pick c.p c.y from ⟨_,by omega,add⟩) tag
  subst p
  have r:=(Int.mul_eq_mul_left_iff posp).mp (show 2^c.p*C=2^c.p*(2^(i-c.p)+c.x) by omega)
  exact .inr ⟨by omega,lt,c.x,typ,ltval,.inr (by omega)⟩

theorem regular (cl:Clean a n w z (c::l)) (o:Other z)
    (hi:InBand a i) (out:c.z=M i) (low:gain n c<2) :
    (i:Int)-1≤delta n c:=by
  obtain ⟨g,_,y,_⟩:=cl.step
  have:=cl.high;have:=hi.1
  by_cases high:0<gain n c
  · have not_odd:¬OddAux c.y:=by
      by_cases e:c.y=z
      · rintro ⟨j,_,_,f⟩
        exact o j (e.symm.trans f)
      exact pool_regular (cl.tail.node y e)
    have:=regular_price g (by omega) hi.2.2 out high not_odd
    omega
  have q:=g.low
  rw [out,span_M (by omega)] at q;omega

theorem nonmersenne (cl:Clean a n w z l) (used:z∈labels l) (o:Other z)
    (cap:w+2≤2*a) : ∃j k,∀c∈l,c.z≠z→(span c.z:Int)-1≤delta n c ∨ c.z=M j ∨ c.z=M k:=by
  obtain ⟨p,C,f⟩:=profile cl used o cap
  obtain ⟨j,k,cover⟩:=f.limit
  refine ⟨j,k,?_⟩
  intro c m ne
  obtain ⟨t,g,_⟩:=cl.at_cell m
  obtain ⟨i,hi,out⟩:=g.pool List.mem_cons_self ne
  by_cases high:2≤gain n c
  · exact .inr ((cover i (classify g o f hi out high)).imp
      (fun e=>by rw [out,e]) (fun e=>by rw [out,e]))
  have:=cl.high;have:=hi.1
  left;rw [out,span_M (by omega)]
  exact regular g o hi out (by omega)

#print axioms nonmersenne
end WordBits.Frontier
