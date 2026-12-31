import BxJoint
namespace WordBits.Many
set_option maxHeartbeats 1200000
variable {a k n w i:Nat} {x y b:Int} {u v d c:Cell} {G l:Net} {S:List Int}

def expense (a k n:Nat) (c:Cell) : Int:=
  if c.z∈targets a k ∧ delta n c<0 then -delta n c else 0

def extras (a k:Nat) (l:Net) := l.filter (fun c=>decide (c.z∉targets a k))
def desired (a k:Nat) (l:Net) := l.filter (fun c=>decide (c.z∈targets a k))

theorem extra (a k:Nat) (l:Net) (h:c.z∉targets a k):
    extras a k (c::l)=c::extras a k l:=by simp [extras,h]
theorem target (a k:Nat) (l:Net) (h:c.z∈targets a k):
    extras a k (c::l)=extras a k l:=by simp [extras,h]

theorem balanced (a k:Nat) (l:Net) :
    (extras a k l).length+(desired a k l).length=l.length:=by
  induction l with
  | nil=>rfl
  | cons c l ih=>
    by_cases t:c.z∈targets a k
    · rw [target _ _ _ t,show desired a k (c::l)=c::desired a k l by simp [desired,t]]
      simp only [List.length_cons]; omega
    rw [extra _ _ _ t,show desired a k (c::l)=desired a k l by simp [desired,t]]
    simp only [List.length_cons]; omega

theorem number (v:Valid a k) (o:Solves l (targets a k)) (nd:(labels l).Nodup) :
    (desired a k l).length=k:=by
  have all:labels (desired a k l)⊆targets a k:=by
    intro x hx
    obtain ⟨u,m,rfl⟩:= List.mem_map.mp hx
    exact of_decide_eq_true (List.mem_filter.mp m).2
  have cover:targets a k⊆labels (desired a k l):=by
    intro x hx
    obtain ⟨u,m,e⟩:= List.mem_map.mp (covered v o hx)
    exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨m,decide_eq_true (by rwa [e])⟩,e⟩
  have nod:(labels (desired a k l)).Nodup:=
    List.Nodup.sublist (List.Sublist.map Cell.z (show (desired a k l).Sublist l from List.filter_sublist)) nd
  have:=nod.length_le_of_subset all
  have:=(nodup a k).length_le_of_subset cover
  simp only [count,labels,List.length_map] at *
  omega

namespace Context
variable (ctx:Context a k n w G)
include ctx

theorem books_nn (S:List Int) : 0≤(S.map (book a k n G)).sum:=by
  induction S with
  | nil=>simp
  | cons x t ih=>rw [List.map_cons,List.sum_cons]; exact Int.add_nonneg (booked_nn ctx x) ih

theorem allocation (sub:l⊆G) (nd:(labels l).Nodup)
    (all:∀c∈l,∀y,Flag a k n G y c→y∈S) :
    total (expense a k n) l ≤ (S.map (book a k n G)).sum:=by
  induction l generalizing S with
  | nil=>exact ctx.books_nn _
  | cons c l ih=>
    obtain ⟨fresh,nd⟩:=List.nodup_cons.mp nd
    have st:l⊆G:=fun _ m=>sub (List.mem_cons_of_mem _ m)
    rw [total_cons,expense]
    split
    · rename_i h
      have f:Flag a k n G c.y c:=⟨sub List.mem_cons_self,h.1,rfl,h.2⟩
      obtain ⟨p,q,rfl⟩:=List.append_of_mem (all c List.mem_cons_self c.y f)
      have tail:∀d∈l,∀y,Flag a k n G y d→y∈p++q:=by
        intro d md y r
        have m:=all d (List.mem_cons_of_mem _ md) y r
        have ne:y≠c.y:=by
          intro e
          rw [e] at r
          exact fresh (List.mem_map.mpr ⟨d,md,congrArg Cell.z (ctx.solo r f)⟩)
        simpa only [List.mem_append,List.mem_cons,ne,false_or] using m
      have low:=ih st nd tail
      rw [List.map_append,List.sum_append] at low
      rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,recorded ctx f]
      omega
    have low:=ih st nd (S:=S) fun z m=>all z (List.mem_cons_of_mem _ m)
    omega

theorem covered_all :
    total (expense a k n) G ≤ ((labels G).map (book a k n G)).sum :=
  ctx.allocation (fun _ h=>h) ctx.distinct (fun _ _ _ f=>(ctx.hidden f).2.1)
end Context

#print axioms number
#print axioms Context.covered_all
end WordBits.Many
