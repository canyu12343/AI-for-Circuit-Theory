import ByClean
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

variable {m:Nat} {B:Int} {f:Cell→Int}

/-- Generic version of the finite tight-coverage argument in BcFamily. -/
theorem exact_cover {α:Type} {l r:List α} (nd:r.Nodup) (sub:r⊆l) (len:l.length≤r.length) :
    l.Perm r:=by
  induction r generalizing l with
  | nil=>
    have e:l=[]:=List.eq_nil_of_length_eq_zero (by simpa using len)
    rw [e]
  | cons x xs ih=>
    obtain ⟨a,b,rfl⟩:=List.append_of_mem (sub List.mem_cons_self)
    obtain ⟨fresh,nd⟩:=List.nodup_cons.mp nd
    have small:xs⊆a++b:=by
      intro t ht
      have found:=List.perm_middle.subset (sub (List.mem_cons_of_mem _ ht))
      exact (List.mem_cons.mp found).resolve_left (fun e=>fresh (e ▸ ht))
    have le:(a++b).length≤xs.length:=by
      simp only [List.length_append,List.length_cons] at len ⊢
      omega
    exact List.perm_middle.trans ((ih nd small le).cons _)

theorem nd_cells (nd:(labels l).Nodup) : l.Nodup:=by
  induction l with
  | nil=>exact .nil
  | cons c l ih=>
    obtain ⟨nm,t⟩:=List.nodup_cons.mp nd
    exact List.nodup_cons.mpr ⟨fun m=>nm (List.mem_map.mpr ⟨c,m,rfl⟩),ih t⟩

theorem MatchNet.labels_perm (s:MatchNet a k n w l) :
    (labels l).Perm (3::targets a k):=by
  have ne:3∉targets a k:=by
    intro m
    obtain ⟨i,h,e⟩:=s.v.band m
    have:=M_eq3 e.symm;have:=h.1;have:=s.ha;omega
  refine exact_cover (List.nodup_cons.mpr ⟨ne,nodup a k⟩) ?_ ?_
  · intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact s.only_seed.1
    exact covered s.v s.sol m
  rw [labels,List.length_map,s.len,List.length_cons,count];omega

theorem MatchNet.seed_mem (s:MatchNet a k n w l) : helper∈l:=by
  obtain ⟨b,h⟩:=s.center
  obtain ⟨c,m,e⟩:=List.mem_map.mp s.only_seed.1
  rcases h.all c m with eq|⟨i,hi,r⟩
  · exact eq ▸ m
  have:=s.ha;have:=hi.1
  rw [r,route_out _ (by omega)] at e
  have:=M_eq3 e;omega

theorem MatchNet.origin (s:MatchNet a k n w l) (h:Center a b l) :
    ∃m,m<k ∧ b=a+2*m:=by
  have m:M b∈labels l:=List.mem_map.mpr ⟨_,h.root,rfl⟩
  rcases List.mem_cons.mp (s.labels_perm.subset m) with e|m
  · have:=M_eq3 e;have:=h.band.1;have:=s.ha;omega
  obtain ⟨t,lt,eq⟩:=member m
  exact ⟨t,lt,M_inj eq⟩

theorem MatchNet.same (s:MatchNet a k n w l) (s':MatchNet a k n w t)
    (h:Center a b l) (h':Center a b t) : l.Perm t:=by
  have nd:=nd_cells (List.nodup_cons.mp s'.nd).2
  refine exact_cover nd ?_ (by rw [s.len,s'.len];omega)
  intro c m
  rcases h'.all c m with e|⟨i,hi,e⟩
  · exact e.symm ▸ s.seed_mem
  have lg:=s.ha;have:=hi.1
  have mt:M i∈labels t:=List.mem_map.mpr ⟨c,m,by rw [e,route_out _ (by omega)]⟩
  rw [e]
  exact h.member (by omega) lg ((s'.labels_perm.trans s.labels_perm.symm).subset mt)

/-- The parameter m is the zero-based position of the direct target. -/
def centered (a k m:Nat):Net:=bank a m (k-1-m)

theorem centered_built (ha:6≤a) (hw:w+2=a+2*k) (hn:w≤n) (hm:m<k) :
    Built a k n w (a+2*m) (centered a k m):=by
  have h:=build (m:=m) (h:=k-1-m) ha (n:=n) (by omega) (w:=w) (by omega)
  rw [show m+(k-1-m)+1=k by omega] at h
  exact h

theorem centered_match (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hm:m<k) : MatchNet a k n w (centered a k m) ∧ Center a (a+2*m) (centered a k m):=by
  have h:=centered_built ha hw hn hm
  have s:=normalize v ha hk hw hn h.solves h.fit h.len (by have:=h.charge;omega)
  obtain ⟨b,r⟩:=s.center
  have:=r.direct h.center
  subst b
  exact ⟨s,r⟩

theorem centered_cost (ha:6≤a) (hw:w+2=a+2*k) (hn:w≤n) (hm:m<k) (p:AddRight n B f) :
    total f (centered a k m)=priceS w k B:=by
  have h:=centered_built ha hw hn hm
  rw [equal_tariff p h.left,h.len,Int.natCast_succ,h.charge,priceS]
  omega

theorem MatchNet.shape (s:MatchNet a k n w l) :
    ∃m,m<k ∧ l.Perm (centered a k m):=by
  obtain ⟨b,h⟩:=s.center
  obtain ⟨m,hm,rfl⟩:=s.origin h
  obtain ⟨q,r⟩:=centered_match s.v s.ha s.hk s.hw s.hn hm
  exact ⟨m,hm,s.same q h r⟩

#print axioms MatchNet.shape
#print axioms centered_cost

end WordBits.ByCase
