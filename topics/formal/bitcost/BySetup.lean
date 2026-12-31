import BxExact
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

/-- A normalized graph satisfying the hypotheses of the equality classification. -/
structure MatchNet (a k n w:Nat) (l:Net) : Prop where
  v:Valid a k
  ha:6≤a
  hk:3≤k
  hw:w+2=a+2*k
  hn:w≤n
  sol:Solves l (targets a k)
  fit:Fits l w
  nd:(1::labels l).Nodup
  len:l.length=k+1
  low:total (delta n) l≤w

def balance (n:Nat) (l:Net) (d:Nat) : Int:=total (delta n) l-d

/-- Tight prefixes must continue paying exactly for the largest available
    valuation. One whole unit of slack would propagate to every extension. -/
structure Tight (a n w:Nat) (u:Int) (l:Net) (d:Nat) : Prop extends Clean a n w u l where
  regular:¬OddAux u
  ordinary:¬PlusAux u
  pending:Pending a u l d
  exactness:¬Credit l (balance n l d-1)

theorem MatchNet.witness (q:MatchNet a k n w l) :
    ∃u,u∈labels l ∧ u∉targets a k ∧ Tight a n w u l 0:=by
  have extra:∃u,u∈labels l ∧ u∉targets a k:=by
    by_cases e:labels l⊆targets a k
    · have h:=(List.nodup_cons.mp q.nd).2.length_le_of_subset e
      rw [labels,List.length_map,count,q.len] at h
      omega
    exact Classical.byContradiction fun b=>e (fun x m=>Classical.byContradiction fun f=>b ⟨x,m,f⟩)
  obtain ⟨u,m,ext⟩:=extra
  have lg:=q.ha
  have hk:=q.hk
  have hw:=q.hw
  have hn:=q.hn
  have cl:Clean a n w u l:=by
    refine ⟨lg,hn,by omega,q.sol.1,q.fit,q.nd,?_⟩
    intro z mz ne
    apply q.v.band
    by_cases bz:z∈targets a k
    · exact bz
    have n2:(z::u::targets a k).Nodup:=by
      rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
      exact ⟨fun h=>h.elim ne bz,ext,nodup a k⟩
    have sub:z::u::targets a k⊆labels l:=by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|f
      · exact mz
      rcases List.mem_cons.mp f with rfl|f
      · exact m
      exact covered q.v q.sol f
    have h:=n2.length_le_of_subset sub
    rw [List.length_cons,List.length_cons,count,labels,List.length_map,q.len] at h
    omega
  obtain ⟨bw,mw⟩:=last_index q.v hk hw q.sol
  have low:=q.low
  refine ⟨u,m,ext,cl,?_,?_,.inl rfl,?_⟩
  · intro o
    have:=odd_bound cl o (initial_indices q.v hk q.sol)
    have:=q.v.even
    have:=bw.2.1
    omega
  · intro pl
    obtain ⟨ba,ma⟩:=initial_indices q.v hk q.sol (i:=a) (.inl rfl)
    have:=plus_bound cl pl ba bw (by omega) ma mw
    omega
  intro slack
  have ne:M w≠3:=by intro eq;have:=M_eq3 eq;omega
  have:=slack.2 mw ne w (Trace.full w)
  unfold balance at this
  omega

theorem Tight.credit (q:Tight a n w u l d) : Credit l (balance n l d):=
  regular_credit q.toClean q.regular q.ordinary q.pending

theorem Tight.extract (q:Tight a n w u l d) (mem:M i∈labels l) (hi:3≤i) :
    (i:Int)≤balance n l d:=
  q.credit.2 mem (fun eq=>by have:=M_eq3 eq;omega) i (Trace.full i)

theorem Tight.nores (q:Tight a n w u l d) (abs:u∉labels l) : d=0:=
  q.pending.resolve_right (fun t=>abs t.1)

theorem Tight.head_u (q:Tight a n w u (c::l) d) (out:c.z=u) :
    Tight a n w u l 0 ∧ u∉labels l ∧ (d:Int)≤delta n c:=by
  have h:=q.toClean
  have ng:=(helper_step h out q.pending).1
  refine ⟨⟨h.tail,q.regular,q.ordinary,.inl rfl,?_⟩,
    fun m=>h.step.2.2.2 (List.mem_cons_of_mem _ (out.symm ▸ m)),ng⟩
  intro s
  apply q.exactness
  have rise:balance n l 0-1≤balance n (c::l) d-1:=by
    rw [balance,balance,total_cons];omega
  apply s.add rise
  intro free i t
  have:=helper_grow h q.regular q.ordinary out q.pending s free t
  rw [balance,total_cons]
  unfold balance at this;omega

theorem Tight.head_t (q:Tight a n w u (c::l) d) (out:c.z≠u) :
    ∃e:Nat,Tight a n w u l e ∧ delta n c+e-d=max (delta n c) 0 ∧
    balance n (c::l) d=balance n l e+max (delta n c) 0:=by
  obtain ⟨i,hi,z⟩:=q.pool List.mem_cons_self out
  obtain ⟨e,pd,g⟩:=target_step q.toClean z hi out q.pending
  have pay:balance n (c::l) d=balance n l e+max (delta n c) 0:=by
    rw [balance,balance,total_cons];omega
  refine ⟨e,⟨q.toClean.tail,q.regular,q.ordinary,pd,?_⟩,g,pay⟩
  intro s
  apply q.exactness
  apply s.add (by omega)
  intro _ j t
  have rise:=target_grow q.toClean q.regular hi z s
  rw [z] at t
  have:=t.bound (whole i)
  omega

theorem Tight.price_cap (q:Tight a n w u (c::l) d) (out:c.z≠u) (z:c.z=M i)
    (pos:0<delta n c) : balance n (c::l) d≤i:=by
  by_cases le:balance n (c::l) d≤i
  · exact le
  obtain ⟨e,t,_,pay⟩:=q.head_t out
  apply False.elim
  apply q.exactness
  apply t.credit.add (by omega)
  intro _ j s
  rw [z] at s
  have:=s.bound (whole i)
  omega

theorem Tight.direct_price (q:Tight a n w u (c::l) d) (abs:u∉labels l)
    (hi:InBand a i) (z:c.z=M i) : c=direct i ∧ delta n c=i:=by
  obtain ⟨g,hx,hy,fresh⟩:=q.toClean.step
  have h:=q.toClean.tail
  have lg:=q.high
  have l:=hi.1
  have f:=forced (by omega) hi (h.rooted abs hx) (h.rooted abs hy)
    (fun e=>fresh (e.symm ▸ hx)) g.ok z
  exact ⟨f,by rw [f,direct_delta q.two (by omega)]⟩

theorem Tight.no_u (q:Tight a n w u l d) (abs:u∉labels l) :
    l.length≤1:=by
  cases l with
  | nil=>exact Nat.zero_le _
  | cons c l=>
    have ne:c.z≠u:=fun e=>abs (List.mem_cons.mpr (.inl e.symm))
    have na:u∉labels l:=fun m=>abs (List.mem_cons_of_mem _ m)
    obtain ⟨i,hi,z⟩:=q.pool List.mem_cons_self ne
    have lg:=q.high
    have:=hi.1
    have dp:=(q.direct_price na hi z).2
    obtain ⟨e,t,_,pay⟩:=q.head_t ne
    have cap:=q.price_cap ne z (by omega)
    cases l with
    | nil=>exact Nat.le_refl _
    | cons f l=>
      obtain ⟨j,hj,y⟩:=t.pool (z:=f.z) List.mem_cons_self (fun e=>na (List.mem_cons.mpr (.inl e.symm)))
      have:=hj.1
      have:=t.extract (List.mem_cons.mpr (.inl y.symm)) (by omega)
      omega

#print axioms MatchNet.witness
#print axioms Tight.no_u

end WordBits.ByCase
