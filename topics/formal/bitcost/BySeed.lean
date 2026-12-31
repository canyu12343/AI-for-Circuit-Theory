import ByUnique
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

/-- Descending step of a centered implementation. -/
def down (i:Nat):Cell:=⟨3,M (i+2),i,0,.minusL,M i⟩

theorem Tight.three_zero (q:Tight a n w 3 l d) : d=0:=
  Tight.smaller (b:=2) q (by have:=q.high;omega)

theorem Tight.free (q:Tight a n w 3 (c::l) d) (z:c.z=3) : c=helper:=by
  obtain ⟨g,hx,hy,_⟩:=q.toClean.step
  obtain ⟨prev,na,ng⟩:=q.head_u z
  have lg:=q.high
  have solo:=prev.no_u na
  have zero:delta n c=0:=by
    have d0:=q.three_zero
    by_cases nz:delta n c≠0
    · apply False.elim
      apply q.exactness
      exact prev.credit.add (by rw [balance,balance,total_cons];omega) (fun r=>(r z).elim)
    omega
  have roots:c.x=1 ∧ c.y=1:=by
    cases l with
    | nil=>exact ⟨List.mem_singleton.mp hx,List.mem_singleton.mp hy⟩
    | cons f l=>
      have eq:l=[]:=List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at solo;omega)
      subst l
      have nf:f.z≠3:=fun r=>na (List.mem_cons.mpr (.inl r.symm))
      obtain ⟨j,hj,out⟩:=prev.pool List.mem_cons_self nf
      have:=hj.1
      have:=hj.2.2
      have par:∀{v},v∈1::labels [f]→∃i,1≤i ∧ v=M i ∧ (i=1 ∨ i=j):=by
        intro v m
        rcases List.mem_cons.mp m with e|m
        · exact ⟨1,by decide,e,.inl rfl⟩
        have ev:v=f.z:=List.mem_singleton.mp m
        exact ⟨j,by omega,ev.trans out,.inr rfl⟩
      obtain ⟨i,pi,xi,ti⟩:=par hx
      obtain ⟨k,pk,yk,tk⟩:=par hy
      have rule:=gate_rule (k:=2) g.ok pi pk (by decide) xi yk z
      have s:i=1 ∧ k=1:=by unfold Rule at rule;omega
      rw [s.1] at xi
      rw [s.2] at yk
      exact ⟨xi,yk⟩
  have p:=g.low
  rw [z,show span 3=2 from span_M (i:=2) (by decide)] at p
  obtain ⟨_,r,rule⟩:=shift_form g (by omega)
  obtain ⟨x,y⟩:=roots
  rcases rule with ⟨op,f⟩|⟨_,f⟩
  · rw [x,y,z,Int.mul_one] at f
    have hp:c.p=1:=inj (by omega)
    cases c
    simp only at x y z hp r op
    simp only [helper,x,y,z,hp,r,op]
  rw [x,y,z,Int.mul_one] at f
  have:=pos c.p;omega

theorem gap_two (eq:2^p*(3:Int)=M i-M j) : i=j+2 ∧ p=j:=by
  obtain ⟨b,_,f,e⟩:=diff_index (by decide) (by decide) eq
  have t:=M_eq3 f.symm
  subst b
  have f':2^p*(3:Int)=2^j*3:=by
    have:=join j 2
    rw [←e,show M 2=3 by rfl] at this
    omega
  exact ⟨e,(odd_cancel (by decide) (by decide) f').1⟩

theorem Tight.form (q:Tight a n w 3 (c::l) d) (hi:InBand a i) (z:c.z=M i) :
    c=direct i ∨ (∃j,InBand a j ∧ M j∈labels l ∧
      ((i=j+2 ∧ c=extend j) ∨ (j=i+2 ∧ c=down i))):=by
  have lg:=q.high
  have:=hi.1
  have ne:c.z≠3:=fun e=>by have:=M_eq3 (z.symm.trans e);omega
  obtain ⟨prev,t,_,pay⟩:=q.head_t ne
  obtain ⟨g,hx,hy,_⟩:=q.toClean.step
  by_cases some:∃x,x∈labels l ∧ x≠3
  · obtain ⟨v,mv,nv⟩:=some
    obtain ⟨s,hs,ev⟩:=t.pool mv nv
    have:=hs.1
    have cost:=t.extract (ev ▸ mv) (by omega)
    have low:=g.low
    rw [z,span_M (by omega)] at low
    have high:3≤gain n c:=by
      by_cases pp:0<delta n c
      · have:=q.price_cap ne z pp;omega
      omega
    have trace:Trace c.z i:=by rw [z];exact Trace.full i
    have uy:Trace c.y 3:=(trace.drop (by omega)).pass g (by decide) high
    have nuy:c.y≠3:=by
      intro e
      rw [e] at uy
      have:=uy.bound (show Pick 2 3 from whole 2);omega
    obtain ⟨x,j,hj,y,_⟩:=expensive_or_anchor q hi z (by omega) nuy
    have:=hj.1
    have m:M j∈labels l:=by
      rcases List.mem_cons.mp hy with r|f
      · have:=M_eq1 (y.symm.trans r);omega
      exact y ▸ f
    refine .inr ⟨j,hj,m,?_⟩
    obtain ⟨_,r,rule⟩:=shift_form g (by omega)
    rcases rule with ⟨op,f⟩|⟨op,f⟩
    · rw [x,y,z] at f
      obtain ⟨eq,p⟩:=gap_two (p:=c.p) (i:=i) (j:=j) (by omega)
      refine .inl ⟨eq,?_⟩
      rw [eq] at z
      cases c
      simp only at x y z p r op
      simp only [extend,x,y,z,p,r,op]
    rw [x,y,z] at f
    obtain ⟨eq,p⟩:=gap_two (p:=c.p) (i:=j) (j:=i) (by omega)
    refine .inr ⟨eq,?_⟩
    rw [eq] at y
    cases c
    simp only at x y z p r op
    simp only [down,x,y,z,p,r,op]
  have tiny:∀{x},x∈1::labels l→x=1∨x=3:=by
    intro x m
    exact (List.mem_cons.mp m).imp_right (fun m=>Classical.byContradiction (fun ne=>some ⟨x,m,ne⟩))
  exact .inl (tiny_direct g (by omega) z (tiny hx) (tiny hy))

#print axioms Tight.free
#print axioms Tight.form

end WordBits.ByCase
