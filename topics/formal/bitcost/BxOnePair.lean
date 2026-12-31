import BxOneArith
namespace WordBits.One
set_option maxHeartbeats 1850000
variable {a b i j k n p r w:Nat} {x y u z:Int} {l:Net} {c:Cell}

variable {d q:Int} {t:Net}

theorem Clean.at_cell (h:Clean a n w u l) (mem:c∈l) :
    ∃t:Net, Clean a n w u (c::t) ∧ c::t⊆l:=by
  induction l with
  | nil=>exact (List.not_mem_nil mem).elim
  | cons d l ih=>
    rcases List.mem_cons.mp mem with rfl|e
    · exact ⟨l,h,fun _ m=>m⟩
    obtain ⟨t,g,sub⟩:=ih h.tail e
    exact ⟨t,g,fun _ m=>List.mem_cons_of_mem _ (sub m)⟩

theorem Clean.at_label (h:Clean a n w u l) (mem:z∈labels l) :
    ∃c t,Clean a n w u (c::t) ∧ c::t⊆l ∧ c.z=z:=by
  obtain ⟨c,m,e⟩:=List.mem_map.mp mem
  obtain ⟨t,g,sub⟩:=h.at_cell m
  exact ⟨c,t,g,sub,e⟩

theorem Clean.nonneg (h:Clean a n w u l) (no:∀{i},InBand a i→¬Pick i u) :
    ∀c∈l,0≤delta n c:=by
  intro c m
  obtain ⟨t,g,_⟩:=h.at_cell m
  by_cases e:c.z=u
  · have:= (helper_step g e (d:=0) (.inl rfl)).1
    omega
  obtain ⟨i,hi,hz⟩:=g.pool List.mem_cons_self e
  by_cases lt:delta n c<0
  · exact (no hi (discount g hz hi lt).2.1).elim
  omega

def Paid (n:Nat) (l:Net) (z d:Int) : Prop := ∃c∈l,c.z=z ∧ d≤delta n c

theorem Paid.weaken (p:Paid n t z d) (sub:t⊆l) (le:q≤d) : Paid n l z q:=by
  obtain ⟨c,m,e,f⟩:=p
  exact ⟨c,sub m,e,Int.le_trans le f⟩

theorem sum_nonneg (ng:∀c∈l,0≤delta n c) : 0≤total (delta n) l:=by
  induction l with
  | nil=>exact Int.le_refl _
  | cons c l ih=>
    have p:=ng c List.mem_cons_self
    have:=ih (fun _ m=>ng _ (List.mem_cons_of_mem _ m))
    rw [total_cons];omega

theorem Paid.single (p:Paid n l z d) (ng:∀c∈l,0≤delta n c) : d≤total (delta n) l:=by
  induction l with
  | nil=>obtain ⟨_,m,_⟩:=p;exact (List.not_mem_nil m).elim
  | cons c l ih=>
    have nc:=ng c List.mem_cons_self
    have nq:∀c∈l,0≤delta n c:=fun _ m=>ng _ (List.mem_cons_of_mem _ m)
    rw [total_cons]
    obtain ⟨e,m,f,t⟩:=p
    rcases List.mem_cons.mp m with rfl|m
    · have:=sum_nonneg nq;omega
    have:=ih ⟨e,m,f,t⟩ nq;omega

theorem Paid.pair (p:Paid n l x d) (r:Paid n l y q) (ne:x≠y)
    (ng:∀c∈l,0≤delta n c) : d+q≤total (delta n) l:=by
  induction l with
  | nil=>obtain ⟨_,m,_⟩:=p;exact (List.not_mem_nil m).elim
  | cons c l ih=>
    have nc:=ng c List.mem_cons_self
    have nq:∀c∈l,0≤delta n c:=fun _ m=>ng _ (List.mem_cons_of_mem _ m)
    rw [total_cons]
    obtain ⟨e,m,f,t⟩:=p
    obtain ⟨v,b,g,s⟩:=r
    rcases List.mem_cons.mp m with rfl|ml <;> rcases List.mem_cons.mp b with rfl|bl
    · omega
    · have:=Paid.single (l:=l) (z:=y) ⟨v,bl,g,s⟩ nq;omega
    · have:=Paid.single (l:=l) (z:=x) ⟨e,ml,f,t⟩ nq;omega
    have:=ih ⟨e,ml,f,t⟩ ⟨v,bl,g,s⟩ nq;omega

theorem plus_bound (h:Clean a n w u l) (pl:PlusAux u) (hi:InBand a i)
    (hj:InBand a j) (ne:i≠j) (mi:M i∈labels l) (mj:M j∈labels l) :
    (i:Int)+j-2≤total (delta n) l:=by
  have ng:=h.nonneg (by
    intro e he p
    obtain ⟨v,_,hv⟩:=p
    have gt:2≤e:=by have:=h.high;have:=he.1;omega
    have := ((Trace.drop (show Trace u e from ⟨v,hv⟩) gt)).mod4
    have:=pl.mod4
    omega)
  have paid:∀{b},InBand a b→M b∈labels l→Paid n l (M b) (b-1:Int):=by
    intro b hb m
    obtain ⟨c,t,g,sub,eq⟩:=h.at_label m
    exact ⟨c,sub List.mem_cons_self,eq,plus_price g pl hb eq⟩
  have:=(paid hi mi).pair (paid hj mj) (fun e=>ne (M_inj e)) ng
  omega

#print axioms plus_bound

end WordBits.One
