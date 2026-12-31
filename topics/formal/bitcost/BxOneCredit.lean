import BxOneCarry
namespace WordBits.One
set_option maxHeartbeats 1850000
variable {a b i j k n p r w:Nat} {x y u z:Int} {l:Net} {c:Cell}

variable {d:Nat} {S:Int}

/-- A prefix has paid for each valuation. The free seed 3 is exempt. -/
def Credit (l:Net) (S:Int) : Prop :=
  0≤S ∧ ∀{z},z∈labels l → z≠3 → ∀e,Trace z e → (e:Int)≤S

theorem Credit.add (prev:Credit l S) {T:Int} (rise:S≤T)
    (new:c.z≠3 → ∀e,Trace c.z e → (e:Int)≤T) : Credit (c::l) T:=by
  refine ⟨Int.le_trans prev.1 rise,?_⟩
  intro z m hz e t
  rcases List.mem_cons.mp m with rfl|m
  · exact new hz e t
  exact Int.le_trans (prev.2 m hz e t) rise

theorem Credit.full (prev:Credit l S) (h:Clean a n w u l)
    (some:∃x,x∈labels l ∧ x≠3) (mem:y∈1::labels l) (t:Trace y i) : (i:Int)≤S:=by
  obtain ⟨x,m,f⟩:=some
  have s1:=prev.2 m f 1 (Trace.one (h.legal.good h.fit m).2.1)
  rcases List.mem_cons.mp mem with rfl|mem
  · have:=t.bound (show Pick 1 1 from whole 1);omega
  by_cases e:y=3
  · have eu:y=u:=by
      by_cases en:y≠u
      · obtain ⟨j,bj,ej⟩:=h.pool mem en
        have:=M_eq3 (ej.symm.trans e)
        have:=bj.1;have:=h.high;omega
      exact Classical.byContradiction en
    obtain ⟨j,bj,ej⟩:=h.pool m (by omega)
    have:=prev.2 m f j (ej.symm ▸ Trace.full j)
    rw [e] at t
    have:=t.bound (show Pick 2 3 from whole 2)
    have:=h.high;have:=bj.1;omega
  exact prev.2 mem e i t

theorem Credit.cap (prev:Credit l S) (h:Clean a n w u (c::l))
    (some:∃x,x∈labels l ∧ x≠3) (t:Trace c.z i) (big:S<i) : (gain n c:Int)≤S:=by
  by_cases gt:S<gain n c
  · have:=prev.1
    have hp:=t.drop (show min i (gain n c)≤i from Nat.min_le_left _ _)
    have pass:=hp.pass h.step.1 (by omega) (Nat.min_le_right _ _)
    have:=prev.full h.tail some h.step.2.2.1 pass
    omega
  omega

theorem target_grow (h:Clean a n w u (c::l)) (reg:¬OddAux u) (hi:InBand a i)
    (out:c.z=M i) (prev:Credit l S) : (i:Int)≤S+max (delta n c) 0:=by
  obtain ⟨g,hx,hy,_⟩:=h.step
  have lg:6≤i:=by have:=h.high;have:=hi.1;omega
  have ps:=prev.1
  by_cases some:∃x,x∈labels l ∧ x≠3
  · by_cases big:S<i
    · have t:Trace c.z i:=by rw [out];exact Trace.full i
      have gl:=prev.cap h some t big
      by_cases pg:0<gain n c
      · have par:¬OddAux c.y:=by
          by_cases ne:c.y≠u
          · exact pool_regular (h.tail.node hy ne)
          rw [Classical.byContradiction ne];exact reg
        have:=regular_price g (by omega) hi.2.2 out pg par
        omega
      obtain ⟨x,m,f⟩:=some
      have:=prev.2 m f 1 (Trace.one (h.tail.legal.good h.tail.fit m).2.1)
      have low:=g.low
      rw [out,span_M (by omega)] at low
      omega
    omega
  have tiny:∀{x},x∈1::labels l→x=1∨x=3:=by
    intro x m
    exact (List.mem_cons.mp m).imp_right (fun m=>Classical.byContradiction (fun ne=>some ⟨x,m,ne⟩))
  have price:delta n c=i:=by rw [tiny_direct g lg out (tiny hx) (tiny hy),direct_delta g.two (by omega)]
  omega

theorem helper_grow (h:Clean a n w u (c::l)) (reg:¬OddAux u) (np:¬PlusAux u)
    (hz:c.z=u) (pd:Pending a u (c::l) d) (prev:Credit l S)
    (free:c.z≠3) (t:Trace c.z i) : (i:Int)≤S+delta n c-d:=by
  obtain ⟨g,hx,hy,fresh⟩:=h.step
  have bigz:1<c.z:=by have:=g.out.1;have:=h.notone (z:=c.z) List.mem_cons_self;omega
  have na:u∉labels l:=fun m=>fresh (List.mem_cons_of_mem _ (hz.symm ▸ m))
  have ng:=helper_step h hz pd
  have ps:=prev.1
  by_cases big:S<i
  · by_cases used:∃x,x∈labels l
    · obtain ⟨x,m⟩:=used
      obtain ⟨j,bj,ej⟩:=h.tail.pool m (fun eq=>na (eq ▸ m))
      have lg:6≤j:=by have:=h.high;have:=bj.1;omega
      have f:x≠3:=by intro e;have:=M_eq3 (ej.symm.trans e);omega
      have cost:=prev.2 m f j (ej.symm ▸ Trace.full j)
      have gl:=prev.cap h ⟨x,m,f⟩ t big
      by_cases ne:d≠0
      · have:=ng.2 ne i t;omega
      have low:=g.low
      obtain ⟨le,eq⟩:=t.tall g.out bigz
      by_cases same:i=span c.z
      · have out:=eq same
        have even:i%2=0:=by
          by_cases odd:i%2=1
          · exact (reg ⟨i,by omega,odd,hz.symm.trans out⟩).elim
          omega
        by_cases pg:0<gain n c
        · have:=regular_price g (by omega) even out pg (pool_regular (h.tail.rooted na hy))
          omega
        omega
      omega
    have root:∀{x},x∈1::labels l→x=1:=fun {_} m=>
      (List.mem_cons.mp m).resolve_right (fun b=>used ⟨_,b⟩)
    rcases roots_case g bigz (root hx) (root hy) with e|e|⟨hp,eq⟩
    · exact (free e).elim
    · exact (np (hz ▸ e)).elim
    have out:c.z=M c.p:=congrArg Cell.z eq
    have price:delta n c=c.p:=(congrArg (delta n) eq).trans (direct_delta g.two hp)
    have d0:d=0:=by
      rcases pd with e|⟨_,j,p,_,lt,_,pj,lo,_⟩
      · exact e
      rw [←hz,out] at pj lo
      have:=exclusive pj (whole c.p)
      have:=up (show c.p≤p by omega)
      unfold M at lo;omega
    rw [out] at t
    have:=t.bound (whole c.p)
    omega
  omega

theorem regular_credit (h:Clean a n w u l) (reg:¬OddAux u) (np:¬PlusAux u)
    (pd:Pending a u l d) : Credit l (total (delta n) l-d):=by
  induction l generalizing d with
  | nil=>
    have d0:d=0:=pd.resolve_right (fun m=>List.not_mem_nil m.1)
    exact ⟨by rw [d0];exact Int.le_refl _,fun {_} m=>(List.not_mem_nil m).elim⟩
  | cons c l ih=>
    rw [total_cons]
    by_cases hz:c.z=u
    · have prev:Credit l (total (delta n) l):=by
        simpa using (ih h.tail (d:=0) (.inl rfl))
      have ng:=(helper_step h hz pd).1
      apply prev.add (by omega)
      intro free i t
      have:=helper_grow h reg np hz pd prev free t
      omega
    obtain ⟨i,hi,out⟩:=h.pool List.mem_cons_self hz
    obtain ⟨d',pd',gain⟩:=target_step h out hi hz pd
    have prev:=ih h.tail pd'
    apply prev.add (by omega)
    intro _ j t
    have rise:=target_grow h reg hi out prev
    rw [out] at t
    have:=t.bound (whole i)
    omega

#print axioms regular_credit

end WordBits.One
