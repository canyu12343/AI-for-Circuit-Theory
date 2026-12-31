import ByTenRates
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b d e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

def Under (n w:Nat) (l:Net) : Prop := total (delta n) l<2*(w:Int)-2

namespace Frame
variable (F:Frame a k n w l s)
include F

theorem first_min (p:Early l s (M j)) (hj:2≤j) :
    (j:Int)-2≤rate n l j:=by
  by_cases b:3≤j
  · rw [F.first_rate p b];omega
  have:=F.nn (F.membership p hj).1
  omega

theorem rays_up (r:Ray F i j m) (b:Band a w i) (e:j<i) :
    i=j+m ∧ (m:Int)-1≤rate n l i ∧ rate n l i≤m ∧
      (m≠1→rate n l i=m):=by
  have:=F.nn (F.on_board b)
  rcases r.form with h|h
  · exact ⟨h.1,by omega,h.2.1,fun no=>h.2.2.resolve_left no⟩
  omega

theorem paid (h:Band a w i) (r:Ray F i j m) (up:j<i) :
    (i:Int)-2≤rate n l i+rate n l j:=by
  obtain ⟨sum,lo,_,cost⟩:=F.rays_up r h up
  by_cases small:j=2
  · have:=F.range;have:=h.lo
    have:=cost (by omega)
    have:=F.first_min r.right r.big
    omega
  have:=r.big
  have:=F.first_rate r.right (by omega)
  omega

theorem rate_le (h:Band a w i) : rate n l i≤total (delta n) l:=by
  have r:=F.sum (xs:=[i]) (by simp) (by simpa using F.on_board h)
  simpa [bill] using r

theorem pair_cost (x:M i∈labels l) (y:M j∈labels l) (ne:i≠j) :
    rate n l i+rate n l j≤total (delta n) l:=by
  have r:=F.sum (xs:=[i,j]) (by simp [ne]) (by simp [x,y])
  simpa [bill] using r

/-- Any depth-two graph already pays w-1 for the top output and
    at most one of its first-stage parents. -/
theorem minimum : (w:Int)-1≤total (delta n) l:=by
  have wm:=F.on_board F.top
  rcases F.signal F.top with price|⟨j,m,r⟩
  · exact Int.le_trans price (F.rate_le F.top)
  obtain ⟨ym,hj⟩:=F.membership r.right r.big
  have rise:j<w:=by have:=r.form;have:=r.pos;omega
  obtain ⟨eq,lo,_,pay⟩:=F.rays_up r F.top rise
  by_cases three:3≤j
  · have:=F.first_rate r.right three
    have:=F.pair_cost wm ym (by omega)
    omega
  have:=F.range;have:=r.big
  have ex:=F.first_rate r.left (by omega)
  have:=F.pair_cost wm (F.membership r.left (by omega)).1 (by omega)
  omega

theorem spare {xs:List Nat} (small:Under n w l)
    (nd:xs.Nodup) (sub:∀i∈xs,M i∈labels l)
    (bill0:(w:Int)-2≤bill n l xs)
    (unique:∀i∈xs,Heavy F i→i=r) :
    Thin (fun i=>Heavy F i ∧ i≠r):=by
  rintro i j ⟨p,ni⟩ ⟨q,nj⟩
  by_cases ne:i≠j
  · have ix:i∉xs:=fun x=>ni (unique i x p)
    have jx:j∉xs:=fun x=>nj (unique j x q)
    have d:(i::j::xs).Nodup:=by simp [ne,ix,jx,nd]
    have pay:=F.sum d (by
      intro t mt
      rcases List.mem_cons.mp mt with rfl|mt
      · exact F.on_board p.1
      rcases List.mem_cons.mp mt with rfl|mt
      · exact F.on_board q.1
      exact sub _ mt)
    unfold Under at small
    simp only [bill,List.map_cons,List.sum_cons] at bill0 pay
    have:=p.2;have:=q.2;have:=F.range
    omega
  exact Classical.byContradiction ne

theorem few (small:Under n w l) : Twin (Heavy F):=by
  have top:=F.on_board F.top
  have claim:∃r,Thin (fun i=>Heavy F i ∧ i≠r):=by
    rcases F.signal F.top with price|⟨j,m,r⟩
    · refine ⟨w,F.spare small (xs:=[w]) (by simp) (by simp [top]) ?_ ?_⟩
      · simp [bill];omega
      intro i h _;exact List.mem_singleton.mp h
    obtain ⟨ym,hj⟩:=F.membership r.right r.big
    have rise:j<w:=by have:=r.form;have:=r.pos;omega
    have x:=F.paid F.top r rise
    have nd:([w,j]:List Nat).Nodup:=by simp;omega
    have s:∀i∈[w,j],M i∈labels l:=by simp [top,ym]
    have t:(w:Int)-2≤bill n l [w,j]:=by simpa [bill] using x
    by_cases b:Band a w j
    · have lo:=b.lo;have:=F.range
      obtain ⟨sum,_,le,_⟩:=F.rays_up r F.top rise
      refine ⟨j,F.spare small nd s t ?_⟩
      intro i h heavy
      rcases List.mem_cons.mp h with rfl|h
      · have:=heavy.2;omega
      exact List.mem_singleton.mp h
    refine ⟨w,F.spare small nd s t ?_⟩
    intro i h heavy
    rcases List.mem_cons.mp h with rfl|h
    · rfl
    exact (b ((List.mem_singleton.mp h) ▸ heavy.1)).elim
  obtain ⟨r,t⟩:=claim
  obtain ⟨j,u⟩:=t.spot
  exact ⟨r,j,fun i m=>Classical.or_iff_not_imp_left.mpr (fun e=>u i ⟨m,e⟩)⟩

end Frame
#print axioms Frame.minimum
#print axioms Frame.few
end WordBits.Two
