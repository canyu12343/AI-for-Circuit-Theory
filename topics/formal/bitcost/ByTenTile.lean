import ByTenDuo
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

def row (p u v:Nat) := adj p u++adj p v
def ten (p q u v:Nat) := p::q::(row p u v++row q u v)

variable {F:Frame a k n w l s}

theorem unique_indices {xs:List Nat} (nd:(xs.map M).Nodup) : xs.Nodup:=by
  induction xs with
  | nil=>exact .nil
  | cons i xs ih=>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    exact List.nodup_cons.mpr ⟨fun h=>fresh (List.mem_map.mpr ⟨i,h,rfl⟩),ih rest⟩

theorem row_mem (e:Edge i j m) (h:m=u ∨ m=v) : i∈row j u v:=by
  rw [row,List.mem_append]
  rcases h with rfl|rfl
  · exact .inl e.adjacent
  exact .inr e.adjacent

structure Tile (a w p q u v:Nat) : Prop where
  clean:(ten p q u v).Nodup
  tag:∀i∈ten p q u v,Band a w i
  separate:∀i∈row p u v,i∉row q u v
  diff:u≠v
  mass:p+q=2*a+18

namespace Duo
variable (d:Duo F p q)
include d

theorem cover (P:Slots F u v) (small:Under n w l) (h:Band a w i) : i∈ten p q u v:=by
  simp only [ten,List.mem_cons,List.mem_append]
  by_cases hot:Heavy F i
  · exact (d.hubs small hot).imp_right Or.inl
  have light:Light F i:=⟨h,by
    by_cases high:(a:Int)-1≤rate n l i
    · exact (hot ⟨h,high⟩).elim
    omega⟩
  obtain ⟨j,m,hj,hm,r⟩:=d.routes P small light
  right;right
  rcases hj with rfl|rfl
  · exact .inl (row_mem r.edge hm)
  exact .inr (row_mem r.edge hm)

theorem complete (P:Slots F u v) (small:Under n w l) :
    k=10 ∧ ((ten p q u v).map M).Perm (targets a k):=by
  have all:∀i,Band a w i→i∈ten p q u v:=fun _ h=>d.cover P small h
  have need:=F.required all
  have len:(ten p q u v).length=10:=rfl
  have:=F.many
  exact ⟨by omega,exact_cover (nodup _ _) (F.list_required all) (by
    rw [List.length_map,count,len];omega)⟩

theorem tile (P:Slots F u v) (small:Under n w l) : Tile a w p q u v:=by
  obtain ⟨size,perm⟩:=d.complete P small
  have nd:=unique_indices (perm.symm.nodup (nodup _ _))
  have qtail:=(List.nodup_cons.mp nd).2
  have both:=(List.nodup_cons.mp qtail).2
  obtain ⟨r1,_,sep⟩:=List.nodup_append.mp both
  have tag:∀i∈ten p q u v,Band a w i:=by
    intro i hi
    exact F.as_band (perm.subset (List.mem_map.mpr ⟨i,hi,rfl⟩))
  refine ⟨nd,tag,fun i hi hq=>sep i hi i hq rfl,?_,?_⟩
  · have unique:=(List.nodup_append.mp r1).2.2
    intro e;subst v
    exact unique (p+u) (by simp [adj]) (p+u) (by simp [adj]) rfl
  have e:=reorder (fun z=>(span z:Int)-0) perm
  have hi:=F.range
  have cast:((ten p q u v).map M).map (fun z=>(span z:Int)-0)=
      (ten p q u v).map (fun i:Nat=>(i:Int)):=by
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro i m
    have:=(tag i m).lo
    simp only [Function.comp_apply,Int.sub_zero,span_M (show 2≤i by omega)]
  have sum:=(full F.par 0)
  simp only [Int.natCast_zero] at sum
  rw [cast,sum,size] at e
  have u0:=P.low (P.even small).1
  have v0:=P.high (P.even small).2
  have pc:=d.first.1.lo;have qc:=d.second.1.lo
  simp only [ten,row,adj,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil] at e
  omega

end Duo

#print axioms Duo.complete
#print axioms Duo.tile
end WordBits.Two
