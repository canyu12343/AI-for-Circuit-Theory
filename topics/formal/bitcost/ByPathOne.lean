import ByPathFour
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {u₀:Int}

theorem genuine (v:Valid a k) (ha:6≤a) (hn:w≤n) (two:2≤n)
    (ok:Solves l (targets a k)) (fit:Fits l w) (nd:(1::labels l).Nodup)
    (len:l.length=k+1) : ∃z,z∈labels l ∧ z∉targets a k ∧ Clean a n w z l:=by
  have extra:∃z,z∈labels l ∧ z∉targets a k:=by
    by_cases e:labels l⊆targets a k
    · have h:=(List.nodup_cons.mp nd).2.length_le_of_subset e
      rw [labels,List.length_map,count] at h
      omega
    exact Classical.byContradiction fun b=>e (fun x m=>Classical.byContradiction fun f=>b ⟨x,m,f⟩)
  obtain ⟨z,m,away⟩:=extra
  have full:=extra_perm v ok m away len
  refine ⟨z,m,away,ha,hn,two,ok.1,fit,nd,?_⟩
  intro x mx ne
  exact v.band ((List.mem_cons.mp (full.subset mx)).resolve_left ne)

theorem small_seed (v:Valid a k) (hw:w+2=a+2*k) (cl:Clean a n w (M b) l)
    (hb:2≤b) (eb:b%2=0) (used:M b∈labels l) (away:M b∉targets a k) : b<a:=by
  have:=cl.legal.good cl.fit used
  have:=WordBits.large hb
  have lim:=((cl.legal.good cl.fit used).range (by omega)).2.2.2
  rw [span_M hb] at lim
  have:=v.even
  by_cases ge:a≤b
  · have eq:b=a+2*((b-a)/2):=by omega
    exact (away (by rw [eq];exact index_mem (by omega))).elim
  omega

theorem charges (cl:Clean a n w u₀ l) (used:u₀∈labels l)
    (no:∀j,2≤j→j%2=0→u₀≠M j) (cap:w+2≤2*a) :
    ∃x y,Ordinary n 1 u₀ x y l:=by
  by_cases other:Other u₀
  · obtain ⟨j,k,t⟩:=nonmersenne cl used other cap
    exact ⟨M j,M k,t⟩
  obtain ⟨b,eq⟩:∃b,u₀=M b:=Classical.byContradiction
    (fun h=>other (fun b e=>h ⟨b,e⟩))
  have hb:2≤b:=by
    have nz:=cl.notone used
    have lo:=(cl.legal.good cl.fit used).1
    by_cases e:b=0
    · rw [e] at eq;change u₀=(0:Int) at eq;omega
    have ne:b≠1:=fun e=>nz (by rw [eq,e];rfl)
    omega
  have ob:b%2=1:=by
    by_cases e:b%2=0
    · exact (no b hb e eq).elim
    omega
  subst u₀
  exact odd_pair cl (by omega) ob (by decide)

/-- Every duplicate-free graph with one non-target label has the
    block lower bound, independently of how the graph is ordered. -/
theorem one (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (ok:Solves l (targets a k)) (fit:Fits l w) (nd:(1::labels l).Nodup)
    (len:l.length=k+1) (h:Size k D H L) (stage:Staged l D) :
    need w H L≤total (delta n) l:=by
  obtain ⟨u,used,away,cl⟩:=genuine v ha hn (by omega) ok fit nd len
  by_cases hh:2≤H
  · obtain ⟨s,_,lv⟩:=stage
    by_cases yes:∃b,2≤b ∧ b%2=0 ∧ u=M b
    · obtain ⟨b,hb,eb,rfl⟩:=yes
      exact even_bound v hw ok cl hb eb (small_seed v hw cl hb eb used away) lv h hh
    have no:∀j,2≤j→j%2=0→u≠M j:=fun j b e f=>yes ⟨j,b,e,f⟩
    by_cases five:5≤k
    · obtain ⟨x,y,ord⟩:=charges cl used no
        (by have:=v.span;have:=v.even;omega)
      exact pair_fee v ok used away len cl hw h five ord
    have:=h.short hh
    have eq:k=4:=by omega
    have he:H=2:=by omega
    subst k H
    have last:=h.last
    rw [show 2-1=(1:Nat) by decide,Nat.mul_one] at last
    have lg:=h.step;have ll:=h.length
    have eL:L=3:=by omega
    have eD:D=2:=by omega
    subst L D
    have:=four v ok used away len cl (by omega) lv no
    unfold need;omega
  have:=(net_bound v hk hw ok cl)
  have e:H=1:=by have:=h.count;omega
  rw [e]
  simp [need]
  exact this

#print axioms one
end WordBits.Frontier
