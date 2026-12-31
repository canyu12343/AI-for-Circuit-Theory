import ByTenMove
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b d e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

variable {F:Frame a k n w l s}

namespace Slots
variable (P:Slots F u v)
include P

theorem any_step (small:Under n w l) : u%2=0 ∨ v%2=0:=by
  by_cases yes:u%2=0 ∨ v%2=0
  · exact yes
  have len:=F.need_eight small
    (xs:=((solo a u++solo a v)++[u+v,max (u-v) (v-u)])) (by
    intro i h
    rcases P.routes h with ⟨j,m,_,p,e,_⟩|⟨j,m,p,q,_,r⟩
    · omega
    exact cross_pair h.1 F.range.2.2.1 r.edge p q)
  simp [solo] at len

theorem not_mixed (small:Under n w l) (left:u%2=0) (right:v%2=1) : False:=by
  obtain ⟨r,t,heavy⟩:=F.few small
  have len:=F.need_eight small (xs:=(adj r u++adj t u)++(2*u::solo a v)) (by
    intro i h
    simp only [List.mem_append,List.mem_cons]
    rcases P.routes h with ⟨j,m,hub,p,e,f⟩|⟨j,m,p,q,o,f⟩
    · have sel:=heavy j (F.heavy_hub hub).1
      have eq:m=u:=by omega
      subst m
      exact .inl (List.mem_append.mp (step_pair f.edge sel))
    right
    rcases p with rfl|rfl
    · have e:m=j:=by omega
      have:=F.range;have:=h.1.lo
      have t:=f.edge
      unfold Edge at t
      exact .inl (by omega)
    exact .inr (f.edge.solo h.1 F.range.2.2.1 (by omega)))
  simp [solo,adj] at len

theorem even (small:Under n w l) : u%2=0 ∧ v%2=0:=by
  rcases P.any_step small with f|f
  · exact ⟨f,by
      by_cases e:v%2=1
      · exact (P.not_mixed small f e).elim
      omega⟩
  exact ⟨by
    by_cases e:u%2=1
    · exact (P.swap.not_mixed small f e).elim
    omega,f⟩

theorem last_three (small:Under n w l) (light:Light F i) (f:Ray F i j m)
    (y:j=u ∨ j=v) (z:m=1 ∨ m=u ∨ m=v) (o:j%2=m%2) :
    i∈[2*u,2*v,u+v]:=by
  obtain ⟨eu,ev⟩:=P.even small
  have:=P.low eu;have:=P.high ev;have:=light.1.lo
  have eq:=f.edge
  unfold Edge at eq
  have e:i=j+m:=by omega
  have t:m=u ∨ m=v:=by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem two_centers (small:Under n w l) : ∃p q,Hub F p ∧ Hub F q ∧ p≠q:=by
  by_cases find:∃p q,Hub F p ∧ Hub F q ∧ p≠q
  · exact find
  have one:Thin (Hub F):=by
    intro p q x y
    exact Classical.byContradiction fun ne=>find ⟨p,q,x,y,ne⟩
  obtain ⟨p,only⟩:=one.spot
  have len:=F.need_eight small (xs:=(adj p u++adj p v)++[2*u,2*v,u+v]) (by
    intro i h
    rw [List.mem_append,List.mem_append]
    rcases P.routes h with ⟨j,m,hub,y,_,f⟩|⟨j,m,y,z,o,r⟩
    · have sel:=only j hub
      subst j
      left
      rcases y with rfl|rfl
      · exact .inl f.edge.adjacent
      exact .inr f.edge.adjacent
    exact .inr (P.last_three small h r y z o))
  simp [adj] at len

end Slots
#print axioms Slots.even
#print axioms Slots.two_centers
end WordBits.Two
