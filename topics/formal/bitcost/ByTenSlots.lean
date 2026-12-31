import ByTenTop
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b d e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

/-- Two possible auxiliary Mersenne exponents. A non-Mersenne
    coefficient can be represented by an unused odd placeholder. -/
structure Slots (_F:Frame a k n w l s) (u v:Nat) : Prop where
  lo:2≤u
  hi:2≤v
  low:u%2=0→u<a
  high:v%2=0→v<a
  all:∀j,2≤j→Early l s (M j)→¬Band a w j→j=u ∨ j=v

theorem Slots.swap {F:Frame a k n w l s} (p:Slots F u v) : Slots F v u:=
  ⟨p.hi,p.lo,p.high,p.low,fun _ h g b=>(p.all _ h g b).symm⟩

namespace Frame
variable (F:Frame a k n w l s)
include F

theorem list_required {xs:List Nat} (all:∀i,Band a w i→i∈xs) :
    targets a k⊆xs.map M:=by
  intro z m
  obtain ⟨i,_,rfl⟩:=member m
  exact List.mem_map.mpr ⟨_,all _ (F.as_band m),rfl⟩

theorem required {xs:List Nat} (all:∀i,Band a w i→i∈xs) : k≤xs.length:=by
  have:=(nodup _ _).length_le_of_subset (F.list_required all)
  simpa only [count,List.length_map] using this

theorem need_eight (small:Under n w l) {xs:List Nat} (all:∀i,Light F i→i∈xs) :
    8≤xs.length:=by
  obtain ⟨p,q,h⟩:=F.few small
  have len:=F.required (xs:=p::q::xs) (by
    intro i b
    by_cases e:(a:Int)-1≤rate n l i
    · simp only [List.mem_cons]
      exact (h i ⟨b,e⟩).imp_right Or.inl
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (all i ⟨b,by omega⟩)))
  rw [List.length_cons,List.length_cons] at len
  have:=F.many;omega

theorem helper_index (m:x∈labels l) (away:x∉targets a k) :
    ∃u:Nat,2≤u ∧ (u%2=0→u<a) ∧ ∀j,2≤j→M j=x→j=u:=by
  by_cases e:∃j,2≤j ∧ M j=x
  · obtain ⟨j,hj,rfl⟩:=e
    have:=WordBits.large hj
    have up:=((F.ok.1.good F.fit m).range (by omega)).2.2.2
    rw [span_M hj] at up
    refine ⟨j,hj,?_,fun _ _ h=>M_inj h⟩
    intro even
    by_cases ge:a≤j
    · exact (away (F.of_band ⟨ge,up,even⟩)).elim
    omega
  exact ⟨3,by decide,by intro h;omega,fun j h t=>(e ⟨j,h,t⟩).elim⟩

theorem slots (len:l.length=k+2) : ∃u v,Slots F u v:=by
  have n:=Many.number F.par F.ok (List.nodup_cons.mp F.nd).2
  have:=Many.balanced a k l
  have le:(Many.extras a k l).length=2:=by omega
  obtain ⟨c,d,eq⟩:∃c d:Cell,Many.extras a k l=[c,d]:=by
    cases e:Many.extras a k l with
    | nil=>rw [e] at le;contradiction
    | cons c xs=>
      rw [e,List.length_cons] at le
      cases xs with
      | nil=>contradiction
      | cons d t=>
        rw [List.length_cons] at le
        have:=List.eq_nil_of_length_eq_zero (show t.length=0 by omega)
        subst t;exact ⟨c,d,rfl⟩
  have left:c∈Many.extras a k l:=by rw [eq];simp
  have right:d∈Many.extras a k l:=by rw [eq];simp
  obtain ⟨mc,tc⟩:=List.mem_filter.mp left
  obtain ⟨md,td⟩:=List.mem_filter.mp right
  obtain ⟨u,p,h,f⟩:=F.helper_index (x:=c.z) (List.mem_map.mpr ⟨c,mc,rfl⟩) (of_decide_eq_true tc)
  obtain ⟨v,q,g,r⟩:=F.helper_index (x:=d.z) (List.mem_map.mpr ⟨d,md,rfl⟩) (of_decide_eq_true td)
  refine ⟨u,v,p,q,h,g,?_⟩
  intro j hj early miss
  obtain ⟨z,mz,out⟩:=List.mem_map.mp (F.membership early hj).1
  have away:z.z∉targets a k:=fun e=>miss (F.as_band (out ▸ e))
  have s:z∈Many.extras a k l:=List.mem_filter.mpr ⟨mz,decide_eq_true away⟩
  rw [eq] at s
  rcases List.mem_cons.mp s with rfl|s
  · exact .inl (f j hj out.symm)
  have e:=List.mem_singleton.mp s
  subst z
  exact .inr (r j hj out.symm)

end Frame
#print axioms Frame.slots
#print axioms Frame.need_eight
end WordBits.Two
