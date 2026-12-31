import BySetup
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

/-- If both input indices are divisible by b, a non-root output of a
    nontrivial three-Mersenne relation also has index divisible by b. -/
theorem div_rule (pi:2≤i) (pj:2≤j) (pk:2≤k) (di:b∣i) (dj:b∣j)
    (rule:Rule i j k ∨ Rule k i j) : b∣k:=by
  have e:k=i ∨ k=i+j ∨ i=k+j ∨ j=k+i:=by unfold Rule at rule;omega
  rcases e with e|e|e|e
  · exact e.symm ▸ di
  · exact e.symm ▸ Nat.dvd_add di dj
  · rw [show k=i-j by omega];exact Nat.dvd_sub di dj
  rw [show k=j-i by omega];exact Nat.dvd_sub dj di

theorem Tight.smaller (q:Tight a n w (M b) l d) (low:b<a) : d=0:=by
  rcases q.pending with e|⟨_,i,_,hi,_,_,pi,_⟩
  · exact e
  have:=exclusive pi (whole b)
  have:=hi.1;omega

theorem Tight.seed_first (q:Tight a n w (M b) (c::l) d)
    (hb:4≤b) (eb:b%2=0) (low:b<a) (z:c.z=M b) : l=[]:=by
  obtain ⟨prev,na,_⟩:=q.head_u z
  have solo:=prev.no_u na
  cases l with
  | nil=>rfl
  | cons f l=>
    have eq:l=[]:=List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at solo;omega)
    subst l
    have nf:f.z≠M b:=fun r=>na (List.mem_cons.mpr (.inl r.symm))
    obtain ⟨j,hj,out⟩:=prev.pool List.mem_cons_self nf
    have lg:=hj.1
    have even:=hj.2.2
    have havej:=prev.extract (List.mem_cons.mpr (.inl out.symm)) (by omega)
    obtain ⟨pc,hx,hy,_⟩:=q.toClean.step
    have par:∀{v},v∈1::labels [f]→∃i,1≤i ∧ v=M i ∧ (i=1 ∨ i=j):=by
      intro v m
      rcases List.mem_cons.mp m with e|m
      · exact ⟨1,by decide,e,.inl rfl⟩
      have ev:v=f.z:=List.mem_singleton.mp m
      exact ⟨j,by omega,ev.trans out,.inr rfl⟩
    obtain ⟨i,pi,xi,ti⟩:=par hx
    obtain ⟨k,pk,yk,tk⟩:=par hy
    have rule:=gate_rule pc.ok pi pk (by omega) xi yk z
    have roots:i=1 ∧ k=1:=by unfold Rule at rule;omega
    rw [roots.1] at xi
    rw [roots.2] at yk
    have ne:c.z≠3:=fun e=>by have:=M_eq3 (z.symm.trans e);omega
    have big:1<c.z:=by have:=large (show 2≤b by omega);omega
    obtain e|pl|⟨_,dir⟩:=roots_case pc big xi yk
    · exact (ne e).elim
    · exact (q.ordinary (z ▸ pl)).elim
    have p:c.p=b:=M_inj ((congrArg Cell.z dir).symm.trans z)
    have fdir:c=direct b:=dir.trans (congrArg direct p)
    have price:delta n c=b:=by rw [fdir,direct_delta pc.two (by omega)]
    have step:balance n (c::[f]) d=balance n [f] 0+b:=by
      have:=q.smaller low
      rw [balance,balance,total_cons];omega
    apply False.elim
    apply q.exactness
    apply prev.credit.add (by omega)
    intro _ l tr
    rw [z] at tr
    have:=tr.bound (whole b)
    omega

theorem Tight.every_divides (q:Tight a n w (M b) l d)
    (hb:4≤b) (eb:b%2=0) (low:b<a) (used:M b∈labels l) :
    ∀z,z∈labels l→∃i,2≤i ∧ i%2=0 ∧ z=M i ∧ b∣i:=by
  induction l generalizing d with
  | nil=>exact (List.not_mem_nil used).elim
  | cons c l ih=>
    by_cases seed:c.z=M b
    · have z:=q.seed_first hb eb low seed
      subst l
      intro v m
      have e:v=c.z:=List.mem_singleton.mp m
      exact ⟨b,by omega,eb,e.trans seed,Nat.dvd_refl _⟩
    have um: M b∈labels l:=(List.mem_cons.mp used).resolve_left (Ne.symm seed)
    obtain ⟨e,t,_,pay⟩:=q.head_t seed
    have prev:=ih t um
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨i,hi,z⟩:=q.pool List.mem_cons_self seed
      have lg:=hi.1
      have ei:=hi.2.2
      refine ⟨i,by omega,ei,z,?_⟩
      obtain ⟨g,hx,hy,fresh⟩:=q.toClean.step
      have par:∀{v},v∈1::labels l→∃j,1≤j ∧ v=M j ∧ (j=1 ∨ (2≤j ∧ j%2=0 ∧ b∣j)):=by
        intro v m
        rcases List.mem_cons.mp m with r|m
        · exact ⟨1,by decide,r,.inl rfl⟩
        obtain ⟨j,hj,ej,y,dj⟩:=prev _ m
        exact ⟨j,by omega,y,.inr ⟨hj,ej,dj⟩⟩
      obtain ⟨j,pj,xj,tj⟩:=par hx
      obtain ⟨k,pk,yk,tk⟩:=par hy
      have rule:=gate_rule g.ok pj pk (by omega) xj yk z
      by_cases root:j=1 ∧ k=1
      · have xi:c.x=1:=by rw [xj,root.1];rfl
        have yi:c.y=1:=by rw [yk,root.2];rfl
        have dir:=forced (by omega) hi (.inl xi) (.inl yi) (fun f=>fresh (f.symm ▸ hx)) g.ok z
        have price:delta n c=i:=by rw [dir,direct_delta g.two (by omega)]
        have:=t.extract um (by omega)
        have:=q.price_cap seed z (by omega)
        omega
      have pair:2≤j ∧ 2≤k:=by unfold Rule at rule;omega
      exact div_rule pair.1 pair.2 (by omega) (tj.resolve_left (by omega)).2.2
        (tk.resolve_left (by omega)).2.2 rule
    exact prev _ m

theorem MatchNet.mersenne (s:MatchNet a k n w l)
    (q:Tight a n w (M b) l 0) (used:M b∈labels l) (away:M b∉targets a k) :
    M b=3:=by
  have nz: M b≠1:=q.toClean.notone used
  have pos:1≤M b:=(q.legal.good q.fit used).1
  have hb:2≤b:=by
    by_cases h:b=0
    · rw [h] at pos;change 1≤(0:Int) at pos;omega
    have ne:b≠1:=fun e=>nz (by rw [e];rfl)
    omega
  by_cases two:b=2
  · rw [two];rfl
  have even:b%2=0:=by
    by_cases e:b%2=1
    · exact (q.regular ⟨b,by omega,e,rfl⟩).elim
    omega
  have small:b<a:=by
    have bw:=((q.legal.good q.fit used).range (by omega)).2.2.2
    rw [span_M hb] at bw
    have hw:=s.hw
    have ea:=s.v.even
    by_cases ge:a≤b
    · have eq:b=a+2*((b-a)/2):=by omega
      exact (away (by rw [eq];exact index_mem (by omega))).elim
    omega
  have divs:=q.every_divides (by omega) even small used
  obtain ⟨i,_,_,e1,di⟩:=divs _ (initial_indices s.v s.hk s.sol (i:=a) (.inl rfl)).2
  obtain ⟨j,_,_,e2,dj⟩:=divs _ (initial_indices s.v s.hk s.sol (i:=a+2) (.inr (.inl rfl))).2
  have:=M_inj e1
  have:=M_inj e2
  have sub:=Nat.dvd_sub dj di
  rw [show j-i=2 by omega] at sub
  have:=Nat.le_of_dvd (by decide) sub;omega

#print axioms MatchNet.mersenne

end WordBits.ByCase
