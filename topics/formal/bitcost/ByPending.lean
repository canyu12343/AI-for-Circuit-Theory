import ByShift
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}


/-- Any tight prefix of at least two cells covers some target. -/
theorem Tight.paid_target (q:Tight a n w u l d) (len:2≤l.length) :
    (a:Int)≤balance n l d:=by
  have m:∃x,x∈labels l ∧ x≠u:=by
    cases l with
    | nil=>simp at len
    | cons c l=>
      by_cases ne:c.z≠u
      · exact ⟨c.z,List.mem_cons_self,ne⟩
      have eq:c.z=u:=Classical.byContradiction ne
      have na:=(q.head_u eq).2.1
      cases l with
      | nil=>simp at len
      | cons f l=>
        exact ⟨f.z,List.mem_cons_of_mem _ List.mem_cons_self,fun e=>na (List.mem_cons.mpr (.inl e.symm))⟩
  obtain ⟨x,mx,ne⟩:=m
  obtain ⟨j,hj,eq⟩:=q.pool mx ne
  have:=q.high;have:=hj.1
  have:=q.extract (eq ▸ mx) (by omega)
  omega

theorem Tight.discharge (q:Tight a n w u (c::l) d) (ne:c.z≠u) (neg:delta n c<0) :
    d=0:=by
  obtain ⟨i,hi,z⟩:=q.pool List.mem_cons_self ne
  have pi:=(discount q.toClean z hi neg).2.1
  rcases q.pending with h|⟨_,j,_,_,_,_,pj,_,none⟩
  · exact h
  have:=exclusive pi pj
  subst j
  exact (none (List.mem_cons.mpr (.inl z.symm))).elim

theorem helper_after_target (q:Tight a n w u (c::l) d) (o:Other u) (eq:c.z=u) :
    ∃x,x∈labels l ∧ x≠3:=by
  obtain ⟨g,hx,hy,_⟩:=q.toClean.step
  obtain ⟨prev,na,_⟩:=q.head_u eq
  cases l with
  | nil=>
    have big:1<c.z:=by have:=g.out.1;have:=o.one;omega
    rcases roots_case g big (List.mem_singleton.mp hx) (List.mem_singleton.mp hy) with t|pl|⟨_,dir⟩
    · exact (o.three (eq.symm.trans t)).elim
    · exact (q.ordinary (eq ▸ pl)).elim
    exact (o c.p (eq.symm.trans (congrArg Cell.z dir))).elim
  | cons f l=>
    obtain ⟨j,hj,z⟩:=prev.pool (z:=f.z) List.mem_cons_self (fun e=>na (List.mem_cons.mpr (.inl e.symm)))
    exact ⟨f.z,List.mem_cons_self,fun e=>by have:=M_eq3 (z.symm.trans e);have:=q.high;have:=hj.1;omega⟩

/-- A future discount requires strictly more prefix funds than the
    valuation of a non-Mersenne auxiliary. Otherwise its parents concatenate
    two all-ones blocks, making the auxiliary itself Mersenne. -/
theorem seed_reserve (q:Tight a n w u (c::l) d) (o:Other u) (eq:c.z=u) (pd:0<d)
    (pu:Pick i u) : (i:Int)<balance n (c::l) d:=by
  by_cases high:(i:Int)<balance n (c::l) d
  · exact high
  obtain ⟨g,hx,hy,_⟩:=q.toClean.step
  obtain ⟨prev,na,_⟩:=q.head_u eq
  have some:=helper_after_target q o eq
  obtain ⟨x,mx,fx⟩:=some
  obtain ⟨j,hj,z⟩:=prev.pool mx (fun e=>na (e ▸ mx))
  have lg:=q.high;have:=hj.1
  have paid:=prev.extract (z ▸ mx) (by omega)
  have tr:Trace c.z i:=by
    obtain ⟨v,_,f⟩:=pu
    exact ⟨v,by rw [eq];exact f⟩
  have ng:=helper_step q.toClean eq q.pending
  have low:=ng.2 (by omega) i tr
  have pre:balance n (c::l) d=balance n l 0+delta n c-d:=by rw [balance,balance,total_cons];omega
  have pg:2≤gain n c:=by omega
  have par:=prev.toClean.rooted na hy
  have cap:gain n c≤i:=by
    by_cases gt:i<gain n c
    · have py:=Pick_pass (i:=i) (by rw [eq];exact pu) g gt
      rcases par with y|⟨k,_,y⟩
      · rw [y] at py
        have:=exclusive py (show Pick 1 1 from whole 1)
        omega
      rw [y] at py
      have:=exclusive py (whole k)
      subst k
      rcases q.pending with n0|⟨_,p,_,_,_,_,pp,_,f⟩
      · omega
      have:=exclusive pp pu
      subst p
      rcases List.mem_cons.mp hy with r|m
      · have:=M_eq1 (y.symm.trans r);omega
      exact (f (List.mem_cons_of_mem _ (y ▸ m))).elim
    omega
  have pass:Trace c.y (gain n c):=(tr.drop cap).pass g (by omega) (Nat.le_refl _)
  have align:c.y=M (gain n c):=by
    rcases par with r|⟨k,hk,y⟩
    · rw [r] at pass
      have:=pass.bound (show Pick 1 1 from whole 1);omega
    rw [y] at pass
    have:=pass.bound (whole k)
    rcases List.mem_cons.mp hy with r|m
    · have:=M_eq1 (y.symm.trans r);omega
    have:=prev.extract (y ▸ m) (by have:=hk.1;omega)
    rw [y,show k=gain n c by omega]
  obtain ⟨k,xk⟩:=pool_coeff (prev.toClean.rooted na hx)
  obtain ⟨gp,_,rule⟩:=shift_form g (by omega)
  rw [gp] at align
  rcases rule with ⟨_,r⟩|⟨_,r⟩
  · rw [eq,align,xk,join] at r
    exact (o _ r).elim
  have:=Int.mul_le_mul_of_nonneg_left g.left.1 (Int.le_of_lt (pos c.p))
  have:=g.out.1
  unfold M at align;omega

theorem reserve_high (q:Tight a n w u l d) (o:Other u) (pd:0<d) (pu:Pick i u) :
    (i:Int)<balance n l d:=by
  induction l generalizing d with
  | nil=>have:=q.nores (List.not_mem_nil);omega
  | cons c l ih=>
    by_cases hz:c.z=u
    · exact seed_reserve q o hz pd pu
    obtain ⟨e,t,chg,pay⟩:=q.head_t hz
    have ge:0≤delta n c:=by
      by_cases neg:delta n c<0
      · have:=q.discharge hz neg;omega
      omega
    have:=ih t (by omega)
    omega

theorem positive_cost (q:Tight a n w u (c::l) d) (o:Other u) (pu:Pick i u)
    (ne:c.z≠u) (pos:0<delta n c) (prev:Tight a n w u l e) (len:2≤l.length)
    (pay:balance n (c::l) d=balance n l e+max (delta n c) 0) :
    balance n l e≤i:=by
  obtain ⟨j,hj,z⟩:=q.pool List.mem_cons_self ne
  have lg:=q.high;have:=hj.1
  have low:=prev.paid_target len
  have cap:=q.price_cap ne z pos
  have g:=q.toClean.step.1
  have h:=g.low
  rw [z,span_M (by omega)] at h
  have pg:2≤gain n c:=by omega
  have y:=right_other q o hj z pg
  have price:=target_exact_price q hj z (by omega)
  have t:Trace c.z j:=by rw [z];exact Trace.full j
  have p:Trace c.y (gain n c):=(t.drop (by omega)).pass g (by omega) (Nat.le_refl _)
  rw [y] at p
  have:=p.bound pu
  omega

#print axioms reserve_high
#print axioms positive_cost

end WordBits.ByCase
