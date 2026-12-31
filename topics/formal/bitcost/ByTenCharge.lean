import ByTenTile
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

variable {F:Frame a k n w l s}

namespace Duo
variable (d:Duo F p q)
include d

theorem swap : Duo F q p:=⟨d.second,d.first,Ne.symm d.apart⟩

theorem upward (P:Slots F u v) (small:Under n w l) (pick:m=u ∨ m=v) :
    Early l s (M m) ∧ rate n l (p+m)=m:=by
  have h:=d.tile P small
  have right:p+m∈row p u v:=row_mem (.inl rfl) pick
  have mem:p+m∈row p u v++row q u v:=List.mem_append_left _ right
  have b:=h.tag _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  have y:=(List.nodup_cons.mp (List.nodup_cons.mp h.clean).2).1
  have neq:p+m≠q:=fun e=>y (e ▸ mem)
  have:=P.lo;have:=P.hi
  have posm:2≤m:=by omega
  obtain ⟨j,t,who,tag,r⟩:=d.routes P small (d.rest small b (by omega) neq)
  rcases who with rfl|eq
  · have z:=r.edge
    unfold Edge at z
    have same:t=m:=by omega
    subst t
    exact ⟨r.left,(F.rays_up r b (by omega)).2.2.2 (by omega)⟩
  subst j
  exact (h.separate _ right (row_mem r.edge tag)).elim

theorem row_floor (P:Slots F u v) (small:Under n w l) :
    (u:Int)+v≤bill n l (row p u v):=by
  have tag:∀i∈row p u v,0≤rate n l i:=by
    intro i m
    exact F.nn (F.on_board ((d.tile P small).tag i
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)))))
  have:=tag (p-u) (by simp [row,adj])
  have:=tag (p-v) (by simp [row,adj])
  have:=(d.upward P small (.inl rfl)).2
  have:=(d.upward P small (.inr rfl)).2
  simp only [bill,row,adj,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  omega

theorem tile_floor (P:Slots F u v) (small:Under n w l) :
    (p:Int)+q+2*((u:Int)+v)≤bill n l (ten p q u v):=by
  have p1:=d.row_floor P small
  have q1:=d.swap.row_floor P small
  have:=(F.heavy_hub d.first).2
  have:=(F.heavy_hub d.second).2
  simp only [bill,ten,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at *
  omega

theorem contradiction (P:Slots F u v) (small:Under n w l) : False:=by
  have t:=d.tile P small
  have mass:=t.mass;have diff:=t.diff
  have eu:=(d.upward P small (.inl rfl)).1
  have ev:=(d.upward P small (.inr rfl)).1
  obtain ⟨pu,pv⟩:=P.even small
  have um:=(F.membership eu P.lo).1
  have vm:=(F.membership ev P.hi).1
  have low:=P.low pu;have high:=P.high pv
  have outside:∀r∈ten p q u v,a≤r:=fun r m=>(t.tag r m).lo
  have nd:(u::v::ten p q u v).Nodup:=by
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    exact ⟨fun h=>h.elim diff (fun m=>by have:=outside _ m;omega),
      fun m=>by have:=outside _ m;omega,t.clean⟩
  have pay:=F.sum nd (by
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact um
    rcases List.mem_cons.mp m with rfl|m
    · exact vm
    exact F.on_board (t.tag _ m))
  have lo:=P.lo;have hi:=P.hi
  have aux:(4:Int)≤rate n l u+rate n l v:=by
    have:=F.nn um;have:=F.nn vm
    by_cases ge:4≤u
    · have:=F.first_rate eu (by omega);omega
    have:=F.first_rate ev (by omega);omega
  have tile:=d.tile_floor P small
  have:=(d.complete P small).1;have:=F.hw
  simp only [bill,List.map_cons,List.sum_cons] at pay tile
  unfold Under at small
  omega

end Duo

theorem two_helpers (F:Frame a k n w l s) (len:l.length=k+2) :
    2*(w:Int)-2≤total (delta n) l:=by
  by_cases small:Under n w l
  · obtain ⟨u,v,P⟩:=F.slots len
    obtain ⟨p,q,left,right,ne⟩:=P.two_centers small
    exact ((show Duo F p q from ⟨left,right,ne⟩).contradiction P small).elim
  unfold Under at small;omega

variable {B:Int} {f:Cell→Int}

def price2 (k w:Nat) (B:Int):Int:=((k:Int)+2)*B+2*w-2

theorem two_price (F:Frame a k n w l s) (len:l.length=k+2) (p:AddRight n B f) :
    price2 k w B≤total f l:=by
  have:=two_helpers F len
  have t:=Column.sum_fee (f:=f) (l:=l) (n:=n) (B:=B) (fun c _=>p.1 c)
  rw [len,Int.natCast_add,show ((2:Nat):Int)=2 by rfl] at t
  unfold price2;omega

theorem extra_price (F:Frame a k n w l s) (len:k+3≤l.length) (hb:(w:Int)≤B)
    (p:AddRight n B f) : price2 k w B<total f l:=by
  have:=F.minimum;have:=F.range
  have:=Column.sum_fee (f:=f) (l:=l) (n:=n) (B:=B) (fun c _=>p.1 c)
  have t:=Int.mul_le_mul_of_nonneg_right (show (k:Int)+3≤l.length by omega)
    (show 0≤B by omega)
  rw [Int.add_mul] at t
  rw [price2,Int.add_mul]
  omega

#print axioms two_helpers
#print axioms two_price
#print axioms extra_price
end WordBits.Two
