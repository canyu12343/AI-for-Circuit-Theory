import ByTenSlots
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b d e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

def side (a j:Nat):Nat := if j<a then 2*j else j-1

def Edge (i j m:Nat) := i=j+m ∨ j=i+m

variable {F:Frame a k n w l s}

theorem Ray.edge (r:Ray F i j m) : Edge i j m:=
  r.form.imp_left And.left

namespace Slots
variable (P:Slots F u v)
include P

theorem routes (light:Light F i) :
    (∃j m,Hub F j ∧ (m=u ∨ m=v) ∧ m%2=0 ∧ Ray F i j m) ∨
    (∃j m,(j=u ∨ j=v) ∧ (m=1 ∨ m=u ∨ m=v) ∧ j%2=m%2 ∧ Ray F i j m):=by
  obtain ⟨j,m,r,small⟩:=F.ray light
  have pair:j%2=m%2:=by
    have:=light.1.even
    have e:=r.edge
    unfold Edge at e
    omega
  have pick:m=1 ∨ m=u ∨ m=v:=by
    by_cases root:m=1
    · exact .inl root
    exact .inr (P.all _ (by have:=r.pos;omega) r.left (fun b=>by have:=b.lo;omega))
  by_cases band:Band a w j
  · have:=band.even
    exact .inl ⟨j,m,⟨band,r.right⟩,by omega,by omega,r⟩
  exact .inr ⟨j,m,P.all j r.big r.right band,pick,pair,r⟩


end Slots

def adj (j m:Nat):List Nat:=[j-m,j+m]
def solo (a j:Nat):List Nat:=[j+1,side a j]

theorem Edge.adjacent (f:Edge i j m) : i∈adj j m:=by
  simp only [adj,List.mem_cons,List.not_mem_nil,or_false]
  unfold Edge at f;omega

theorem Edge.solo (b:Band a w i) (cap:w+2≤2*a) (f:Edge i j m) (only:m=1 ∨ m=j) :
    i∈Two.solo a j:=by
  have:=b.lo;have:=b.hi
  unfold Edge at f
  simp only [Two.solo,List.mem_cons,List.not_mem_nil,or_false,side]
  split <;> omega

theorem Edge.cross (f:Edge i j m) :
    i∈[j+m,max (j-m) (m-j)]:=by
  unfold Edge at f
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem cross_pair (b:Band a w i) (cap:w+2≤2*a)
    (f:Edge i j m) (y:j=u ∨ j=v) (z:m=1 ∨ m=u ∨ m=v) :
    i∈((solo a u++solo a v)++[u+v,max (u-v) (v-u)]):=by
  simp only [List.mem_append]
  rcases y with rfl|rfl
  · rcases z with h|h|h
    · exact .inl (.inl (f.solo b cap (.inl h)))
    · exact .inl (.inl (f.solo b cap (.inr h)))
    subst m;exact .inr f.cross
  rcases z with h|h|h
  · exact .inl (.inr (f.solo b cap (.inl h)))
  · subst m
    right
    rw [Nat.add_comm,Nat.max_comm]
    exact f.cross
  exact .inl (.inr (f.solo b cap (.inr h)))

theorem step_pair (f:Edge i j m) (pick:j=p ∨ j=q) :
    i∈(adj p m++adj q m):=by
  rw [List.mem_append]
  rcases pick with rfl|rfl
  · exact .inl f.adjacent
  exact .inr f.adjacent

#print axioms Slots.routes
#print axioms cross_pair
end WordBits.Two
