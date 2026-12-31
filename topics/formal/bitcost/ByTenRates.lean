import ByTenBase
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b d e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

def Hub (_F:Frame a k n w l s) (i:Nat) := Band a w i ∧ Early l s (M i)
def Heavy (_F:Frame a k n w l s) (i:Nat) := Band a w i ∧ (a:Int)-1≤rate n l i
def Light (_F:Frame a k n w l s) (i:Nat) := Band a w i ∧ rate n l i<(a:Int)-1

structure Ray (_F:Frame a k n w l s) (i j m:Nat) : Prop where
  left:Early l s (M m)
  right:Early l s (M j)
  big:2≤j
  pos:1≤m
  form:(i=j+m ∧ rate n l i≤m ∧ (m=1 ∨ rate n l i=m)) ∨ j=i+m

theorem frame_nn {f:Nat→Int} {xs:List Nat} (h:∀i∈xs,0≤f i) :
    0≤(xs.map f).sum:=by
  induction xs with
  | nil=>simp
  | cons i xs ih=>
    simp only [List.map_cons,List.sum_cons]
    exact Int.add_nonneg (h _ List.mem_cons_self)
      (ih (fun _ m=>h _ (List.mem_cons_of_mem _ m)))

theorem ledger_le {f:Int→Int} {xs ys:List Int} (nn:∀x∈ys,0≤f x) (sub:xs⊆ys) (nd:xs.Nodup) :
    (xs.map f).sum≤(ys.map f).sum:=by
  induction xs generalizing ys with
  | nil=>
    simp only [List.map_nil,List.sum_nil]
    clear sub nd
    induction ys with
    | nil=>simp
    | cons z ys ih=>
      simp only [List.map_cons,List.sum_cons]
      exact Int.add_nonneg (nn _ List.mem_cons_self)
        (ih (fun _ m=>nn _ (List.mem_cons_of_mem _ m)))
  | cons x xs ih=>
    obtain ⟨a,b,rfl⟩:=List.append_of_mem (sub List.mem_cons_self)
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    have incl:xs⊆a++b:=by
      intro z m
      have mem:=List.perm_middle.subset (sub (List.mem_cons_of_mem _ m))
      exact (List.mem_cons.mp mem).resolve_left (fun e=>fresh (e ▸ m))
    have pos:∀z∈a++b,0≤f z:=by
      intro z m
      apply nn z
      rcases List.mem_append.mp m with m|m
      · exact List.mem_append_left _ m
      exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
    have r:=ih pos incl rest
    simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append] at r ⊢
    omega

theorem distinct {xs:List Nat} (nd:xs.Nodup) : (xs.map M).Nodup:=by
  induction xs with
  | nil=>exact .nil
  | cons i xs ih=>
    obtain ⟨fresh,n⟩:=List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih n⟩
    intro m
    obtain ⟨j,t,e⟩:=List.mem_map.mp m
    exact fresh ((M_inj e) ▸ t)

namespace Frame
variable (F:Frame a k n w l s)
include F

theorem membership (p:Early l s (M i)) (hi:2≤i) :
    M i∈labels l ∧ i≤w:=by
  have m:=(List.mem_cons.mp p.1).resolve_left (fun e=>by have:=M_eq1 e;omega)
  have:=WordBits.large hi
  have up:=((F.ok.1.good F.fit m).range (by omega)).2.2.2
  rw [span_M hi] at up
  exact ⟨m,up⟩

theorem sum {xs:List Nat} (nd:xs.Nodup) (mem:∀i∈xs,M i∈labels l) :
    bill n l xs≤total (delta n) l:=by
  let f:=fun z=>charge n z l
  have e:total (delta n) l=((labels l).map f).sum:=by
    rw [total,labels,List.map_map]
    congr 1
    apply List.map_inj_left.mpr
    intro d m
    exact (recorded (n:=n) (List.nodup_cons.mp F.nd).2 m).symm
  rw [e]
  have sub:xs.map M⊆labels l:=by
    intro z mz
    obtain ⟨i,h,rfl⟩:=List.mem_map.mp mz
    exact mem _ h
  have nn:∀z∈labels l,0≤f z:=by
    intro z mz
    obtain ⟨d,h,rfl⟩:=List.mem_map.mp mz
    unfold f
    rw [recorded (List.nodup_cons.mp F.nd).2 h]
    exact F.nonnegative h
  have t:=ledger_le nn sub (distinct nd)
  rw [List.map_map] at t
  exact t

theorem heavy_hub (h:Hub F i) : Heavy F i ∧ rate n l i=i:=by
  have:=h.1.lo;have:=F.range
  have e:=F.first_rate h.2 (by omega)
  exact ⟨⟨h.1,by omega⟩,e⟩

theorem signal (hi:Band a w i) :
    (i:Int)-1≤rate n l i ∨ ∃j m,Ray F i j m:=by
  obtain ⟨c,mc,z⟩:=List.mem_map.mp (F.on_board hi)
  have pay:=F.quote mc z
  have g:=F.gate mc
  obtain ⟨x,y⟩:=F.parents_early mc
  have:=hi.lo;have:=F.range
  have ledger:=g.balance
  rw [z,span_M (by omega)] at ledger
  by_cases full:(i:Int)-1≤rate n l i
  · exact .inl full
  have carry_range:0≤carry n c ∧ carry n c≤1:=by unfold carry;split <;> omega
  have pg:0<gain n c:=by omega
  have right:∃j,2≤j ∧ c.y=M j:=by
    by_cases high:2≤gain n c
    · have tr:Trace c.z i:=by rw [z];exact Trace.full i
      have m:=((tr.drop (show 2≤i by omega)).pass g (by decide) high).mod4
      rcases F.first_shape y with e|u|e
      · omega
      · have:=u.mod4;omega
      exact e
    exact ⟨i-1,by omega,carry_case g (by omega) z pg (by omega)⟩
  obtain ⟨j,hj,ye⟩:=right
  have y':Early l s (M j):=ye ▸ y
  obtain ⟨gp,_,rel⟩:=shift_form g pg
  right
  rcases rel with ⟨_,eq⟩|⟨_,eq⟩
  · obtain ⟨m,hm,xe,sum⟩:=diff_index g.left.2.1 g.left.1
      (p:=c.p) (j:=i) (k:=j) (by omega)
    have join':=join j m
    rw [←sum,←xe,←ye] at join'
    have pp:=(odd_cancel (i:=c.p) (j:=j) g.left.2.1 g.left.2.1 (by omega)).1
    refine ⟨j,m,⟨xe ▸ x,y',hj,hm,.inl ⟨sum,by omega,?_⟩⟩⟩
    by_cases cc:carry n c≠0
    · have:=M_inj (ye.symm.trans (carry_case g (by omega) z pg cc))
      exact .inl (by omega)
    exact .inr (by omega)
  obtain ⟨m,hm,xe,sum⟩:=diff_index g.left.2.1 g.left.1
    (p:=c.p) (j:=j) (k:=i) (by omega)
  exact ⟨j,m,⟨xe ▸ x,y',hj,hm,.inr sum⟩⟩

theorem ray (light:Light F i) : ∃j m,Ray F i j m ∧ m<a:=by
  obtain ⟨b,p⟩:=light
  have:=b.lo
  rcases F.signal b with full|⟨j,m,r⟩
  · omega
  have:=(F.membership r.right r.big).2
  have:=F.range
  exact ⟨j,m,r,by have:=r.form;omega⟩

end Frame
#print axioms Frame.signal
#print axioms Frame.ray
end WordBits.Two
