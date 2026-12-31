import BxCong
namespace WordBits.Many
set_option maxHeartbeats 1400000
variable {a k n w i:Nat} {x y:Int} {u v c:Cell} {l G:Net}

theorem uniform (nd:(labels G).Nodup) (mu:u∈G) (mv:v∈G) (e:u.z=v.z) : u=v:=by
  induction G with
  | nil=>simp at mu
  | cons d t ih=>
    obtain ⟨ne,nd⟩:=List.nodup_cons.mp nd
    rcases List.mem_cons.mp mu with rfl|mu₁ <;> rcases List.mem_cons.mp mv with rfl|mvt
    · rfl
    · exact (ne (List.mem_map.mpr ⟨v,mvt,e.symm⟩)).elim
    · exact (ne (List.mem_map.mpr ⟨u,mu₁,e⟩)).elim
    exact ih nd mu₁ mvt

theorem prev (o:Legal l) (mem:c∈l) : c.y∈1::labels l:=by
  induction o with
  | base=>simp at mem
  | @step d t _ _ p _ ih=>
    have m:c.y∈1::labels t:=by
      rcases List.mem_cons.mp mem with rfl|m
      · exact p
      exact ih m
    exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right (List.mem_cons_of_mem _))

theorem spread (ok:Legal l) (nd:(labels G).Nodup) (sub:l⊆G)
    (m:c∈G) (pr:c.z∈labels l) : c.y∈1::labels l:=by
  obtain ⟨v,mv,ev⟩:=List.mem_map.mp pr
  rw [←uniform nd (sub mv) m ev]
  exact prev ok mv

/-- Nontrivial helpers are the only ones charged for future negative targets. -/
structure Flag (a k n:Nat) (G:Net) (y:Int) (v:Cell) : Prop where
  mem:v∈G
  label:v.z∈targets a k
  parent:v.y=y
  cheap:delta n v<0

structure Context (a k n w:Nat) (G:Net) : Prop where
  par:Valid a k
  hn:w≤n
  two:2≤n
  nd:(1::labels G).Nodup
  leg:Legal G
  fit:Fits G w

namespace Context
variable (ctx:Context a k n w G)
include ctx

theorem distinct : (labels G).Nodup := (List.nodup_cons.mp ctx.nd).2

theorem good (m:u∈G) : Proper n w u:= ctx.leg.proper ctx.two ctx.hn ctx.fit m

theorem price (f:Flag a k n G y v) :
    ∃j,2≤j ∧ v.z=M j ∧ j<v.p ∧ delta n v=(j:Int)-v.p ∧
       Cong v.p y (M j) ∧ M j<y ∧ Pick j y:=by
  obtain ⟨j,h,e⟩:=ctx.par.band f.label
  have j2:2≤j:=by have:=ctx.par.large;have:=h.1;omega
  have big:=large j2
  have o:=ctx.good f.mem
  obtain ⟨op,_,gt,eq,pay⟩:=o.negative (by omega) f.cheap
  rw [e,span_M j2] at gt pay
  have r:=related o.left.1 o.ok op e gt
  rw [←f.parent]
  exact ⟨j,j2,e,gt,pay,⟨v.x,by omega⟩,r.2.1,r.1⟩

theorem solo (f:Flag a k n G y u) (g:Flag a k n G y v) : u=v:=by
  obtain ⟨i,_,e,_,_,_,_,p⟩:=ctx.price f
  obtain ⟨j,_,d,_,_,_,_,q⟩:=ctx.price g
  exact uniform ctx.distinct f.mem g.mem (by rw [e,d,exclusive p q])

theorem hidden (f:Flag a k n G y v) : y≠1 ∧ y∈labels G ∧ y∉targets a k:=by
  obtain ⟨i,hi,e,_,_,_,lt,p⟩:=ctx.price f
  have:=large hi
  have h:y≠1:=by omega
  have z:=prev ctx.leg f.mem
  rw [f.parent] at z
  refine ⟨h,(List.mem_cons.mp z).resolve_left h,?_⟩
  intro m
  obtain ⟨j,_,rfl⟩:=ctx.par.band m
  have:=exclusive p (whole j)
  grind

theorem later (f:Flag a k n G y v) (ok:Legal l) (sub:l⊆G) (before:y∉1::labels l) :
    v.z∉1::labels l:=by
  intro h
  rcases List.mem_cons.mp h with e|m
  · exact ctx.par.away (e ▸ f.label)
  exact before (f.parent ▸ spread ok ctx.distinct sub f.mem m)

end Context
noncomputable def book (a k n:Nat) (G:Net) (y:Int) : Int:=by
  classical
  exact if h:∃v,Flag a k n G y v then -delta n h.choose else 0

theorem recorded (ctx:Context a k n w G) (f:Flag a k n G y v) :
   book a k n G y= -delta n v:=by
  unfold book
  rw [dite_eq_left (show ∃v,Flag a k n G y v from ⟨v,f⟩)]
  congr 2
  exact ctx.solo (Exists.choose_spec _) f

theorem status (a k n:Nat) (G:Net) (y:Int) :
   book a k n G y=0 ∨ ∃v,Flag a k n G y v:=by
  classical
  unfold book
  split
  · exact .inr ‹_›
  exact .inl rfl

theorem booked_nn (ctx:Context a k n w G) (y:Int) : 0≤book a k n G y:=by
  rcases status a k n G y with h|⟨v,f⟩
  · omega
  rw [recorded ctx f]
  have:=f.cheap;omega

#print axioms recorded
#print axioms Context.later
end WordBits.Many
