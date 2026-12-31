import BxMarker
namespace WordBits.Many
set_option maxHeartbeats 1400000
variable {a k n w i j p:Nat} {x y:Int} {u v d c:Cell} {G:Net}
theorem root (ctx:Context a k n w G) (m:x∈1::targets a k) : ∃i,x=M i:=by
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨1,by decide⟩
  obtain ⟨i,_,e⟩:=ctx.par.band m
  exact ⟨i,e⟩

theorem negative_parent (ctx:Context a k n w G) (m:c∈G)
    (big:1<c.z) (neg:delta n c<0) : c.y∉1::targets a k:=by
  intro mem
  obtain ⟨i,hi⟩:=root ctx mem
  have g:=ctx.good m
  obtain ⟨_,_,over,e,_⟩:=g.negative big neg
  have z:Cong c.p c.y c.z:=⟨c.x,by omega⟩
  rw [hi] at z
  have:=(z.flip.low g.out big over).2
  have:=Int.mul_pos (pos c.p) (show 0<c.x from g.left.1)
  omega

theorem tag (ctx:Context a k n w G) (h:x∈1::targets a k) (p:Pick i x) : x=M i:=by
  obtain ⟨j,e⟩:=root ctx h
  rw [e] at p
  rw [e,exclusive p (whole j)]

theorem marked (p:Pick i x) (e:Cong j x y) (hi:i<j) : Pick i y:=by
  obtain ⟨t,odd,eq⟩:=p
  obtain ⟨q,eq'⟩:=e.flip.cut hi
  rw [Int.pow_succ,Int.mul_assoc] at eq'
  exact ⟨t+2*q,by omega,by rw [Int.mul_add];omega⟩

structure Auxiliary (a k:Nat) (G:Net) (u:Cell) : Prop where
  mem:u∈G
  free:u.z∉1::targets a k

structure First (a k n:Nat) (G:Net) (u:Cell) : Prop extends Auxiliary a k G u where
  anchor:u.y∈1::targets a k
  avoid:∀d,Flag a k n G u.z d→d.z≠u.y

structure Next (a k n:Nat) (G:Net) (u v:Cell) : Prop extends Auxiliary a k G v where
  before:v.y∈1::targets a k ∨ v.y=u.z
  avoid:∀d,Flag a k n G v.z d→d.z≠u.y ∧ d.z≠v.y
  apart:u.z≠v.z

namespace Context
variable (ctx:Context a k n w G)
include ctx

theorem big (m:u∈G) : 1<u.z:=by
  have:= (ctx.good m).out.1
  have ne:u.z≠1:=fun eq=>(List.nodup_cons.mp ctx.nd).1 (List.mem_map.mpr ⟨u,m,eq⟩)
  omega

theorem small_shift (f:First a k n G u) (p:Pick i u.z) (no:u.y≠M i) :
    gain n u≤i:=by
  rcases Nat.lt_or_ge i (gain n u) with h|h
  · exact (no (tag ctx f.anchor (marked p (Cong.pass (ctx.good f.mem) (by omega)) h))).elim
  exact h

theorem first_free (f:First a k n G u) : book a k n G u.z≤delta n u:=by
  rcases status a k n G u.z with z|⟨v,r⟩
  · have:=Int.not_lt.mp (fun h=>negative_parent ctx f.mem (ctx.big f.mem) h f.anchor)
    omega
  obtain ⟨i,_,e,hp,cost,eq,lt,p⟩:=ctx.price r
  have s:=ctx.small_shift f p (by have:=f.avoid v r;omega)
  have o:=ctx.good f.mem
  have:=eq.tall hp o.out (by omega)
  have:=o.low
  rw [recorded ctx r]
  omega

theorem helper_nn (m:u∈G) {b:Int} (hb:(w:Int)≤b) :
    0≤b+delta n u-book a k n G u.z:=by
  have o:=ctx.good m
  have:=o.low
  have:=o.p
  have:=o.gain_le
  rcases status a k n G u.z with z|⟨v,r⟩
  · have:=(o.out.range (ctx.big m)).2.2.1;omega
  obtain ⟨i,_,_,hp,cost,eq,lt,_⟩:=ctx.price r
  have:=eq.tall hp o.out (by omega)
  rw [recorded ctx r]
  omega

end Context
#print axioms Context.first_free
#print axioms Context.helper_nn
end WordBits.Many
