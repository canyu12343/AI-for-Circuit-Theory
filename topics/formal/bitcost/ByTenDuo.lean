import ByTenCover
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

variable {F:Frame a k n w l s}

structure Duo (F:Frame a k n w l s) (p q:Nat) : Prop where
  first:Hub F p
  second:Hub F q
  apart:p≠q

namespace Duo
variable (d:Duo F p q)
include d

theorem hubs (small:Under n w l) (h:Heavy F i) : i=p ∨ i=q:=by
  obtain ⟨r,t,all⟩:=F.few small
  have:=all p (F.heavy_hub d.first).1
  have:=all q (F.heavy_hub d.second).1
  have:=all i h
  have:=d.apart
  omega

theorem rest (small:Under n w l) (b:Band a w i) (np:i≠p) (nq:i≠q) : Light F i:=by
  by_cases low:rate n l i<(a:Int)-1
  · exact ⟨b,low⟩
  have:=d.hubs small (i:=i) ⟨b,by omega⟩
  omega

theorem clear (h:Light F i) : i≠p ∧ i≠q:=by
  have:=(F.heavy_hub d.first).1.2
  have:=(F.heavy_hub d.second).1.2
  have:=h.2
  constructor <;> intro e <;> subst i <;> omega

/-- A cheap output using only auxiliaries must be disjoint from
    the highest output and both first-layer centers. -/
theorem off_top (small:Under n w l) (h:Light F i) (f:Ray F i j m) (aux:j<a) :
    i≠w ∧ w≠p ∧ w≠q:=by
  have hp:=d.first.1;have hq:=d.second.1
  have np:=hp.lo;have nq:=hq.lo;have:=d.apart
  have:=h.1.lo;have:=d.clear h
  have fee:=F.paid h.1 f (by omega)
  have nd:([i,j,p,q]:List Nat).Nodup:=by simp;omega
  have x:=F.on_board hp;have y:=F.on_board hq
  have z:=F.on_board h.1;have t:=(F.membership f.right f.big).1
  have cost:=F.sum nd (by simp [x,y,z,t])
  simp only [bill,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at cost
  have:=(F.heavy_hub d.first).2;have:=(F.heavy_hub d.second).2
  have:=F.range
  unfold Under at small
  omega

theorem peak (P:Slots F u v) (small:Under n w l) (np:w≠p) (nq:w≠q) :
    (w:Int)+a≤rate n l p+rate n l q+rate n l w:=by
  have hot:=d.rest small F.top np nq
  obtain ⟨e,g⟩:=P.even small
  rcases P.routes hot with ⟨j,m,hub,pick,_,r⟩|⟨j,m,y,_,_,r⟩
  · have lo:=P.lo;have hi:=P.hi
    have high:=hub.1.hi;have pos:=r.pos;have form:=r.form
    have earlier:j<w:=by omega
    obtain ⟨eq,_,_,pay⟩:=F.rays_up r F.top earlier
    have:=pay (by omega)
    have:=(F.heavy_hub d.first).2;have:=(F.heavy_hub d.second).2
    have:=d.first.1.lo;have:=d.second.1.lo
    have:=d.hubs small (F.heavy_hub hub).1
    omega
  have:=P.low e;have:=P.high g
  exact ((d.off_top small hot r (by omega)).1 rfl).elim

theorem impossible (P:Slots F u v) (small:Under n w l)
    (h:Light F i) (f:Ray F i j m) (aux:j<a) : False:=by
  obtain ⟨nw,np,nq⟩:=d.off_top small h f aux
  have top:=d.peak P small np nq
  have hp:=d.first.1;have hq:=d.second.1
  have:=hp.lo;have:=hq.lo;have:=d.apart
  have:=h.1.lo;have:=d.clear h
  have:=F.range
  have fee:=F.paid h.1 f (by omega)
  have nd:([i,j,p,q,w]:List Nat).Nodup:=by simp;omega
  have x:=F.on_board hp;have y:=F.on_board hq
  have z:=F.on_board h.1;have t:=(F.membership f.right f.big).1
  have b:=F.on_board F.top
  have cost:=F.sum nd (by simp [x,y,z,t,b])
  simp only [bill,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at cost
  unfold Under at small
  omega

theorem routes (P:Slots F u v) (small:Under n w l) (h:Light F i) :
    ∃j m,(j=p ∨ j=q) ∧ (m=u ∨ m=v) ∧ Ray F i j m:=by
  rcases P.routes h with ⟨j,m,hub,x,_,r⟩|⟨j,m,y,_,_,r⟩
  · exact ⟨j,m,d.hubs small (F.heavy_hub hub).1,x,r⟩
  obtain ⟨e,g⟩:=P.even small
  have:=P.low e;have:=P.high g
  exact (d.impossible P small h r (by omega)).elim

end Duo

#print axioms Duo.routes
end WordBits.Two
