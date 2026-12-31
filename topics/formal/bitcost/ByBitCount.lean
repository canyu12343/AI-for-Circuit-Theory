import ByBitBalance
namespace WordBits.Column
open WordBits.One
set_option maxHeartbeats 1800000
variable {a b h i j k n p u w:Nat} {x y z r:Int} {l t:Net} {c:Cell}

theorem right_mem (cl:Legal l) (m:c∈l) : c.y∈1::labels l:=by
  induction cl with
  | base=>exact (List.not_mem_nil m).elim
  | @step d q _ _ y _ ih=>
    have sub:1::labels q⊆1::labels (d::q):=by
      intro z h
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp m with rfl|m
    · exact sub y
    exact sub (ih m)

theorem predecessor (v:Valid a k) (g:Proper n w c)
    (pick:exception n c=true) (tg:c.z∈targets a k) :
    c.y≠1 ∧ c.y∉targets a k ∧ c.z=2*c.y+1:=by
  obtain ⟨i,hi,ei⟩:=v.band tg
  obtain ⟨_,gp,cc⟩:=of_decide_eq_true pick
  have lo:=v.large;have:=hi.1;have:=hi.2.2
  have ey:=carry_case g (by omega) ei gp cc
  rw [ey,ei]
  refine ⟨fun e=>by have:=M_eq1 e;omega,?_,?_⟩
  · intro bad
    obtain ⟨j,hj,ej⟩:=v.band bad
    have:=M_inj ej;have:=hj.2.2
    omega
  unfold M
  rw [show i=i-1+1 by omega] at *
  rw [Int.pow_succ]
  have t:i-1+1-1=i-1:=by omega
  rw [t];omega

theorem inject_y (nd:(labels l).Nodup) (r:∀c∈l,c.z=2*c.y+1) :
    (l.map Cell.y).Nodup:=by
  induction l with
  | nil=>exact .nil
  | cons f q ih=>
    obtain ⟨z,rest⟩:=List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih rest (fun d m=>r d (List.mem_cons_of_mem _ m))⟩
    intro u
    obtain ⟨d,m,e⟩:=List.mem_map.mp u
    have:=r f List.mem_cons_self
    have:=r d (List.mem_cons_of_mem _ m)
    exact z (List.mem_map.mpr ⟨d,m,by omega⟩)

theorem quota {xs:List Int} (v:Valid a k) (ok:Solves l (targets a k))
    (nd:xs.Nodup) (sub:∀x∈xs,x∈labels l ∧ x∉targets a k) : xs.length+k≤l.length:=by
  have un:(xs++targets a k).Nodup:=List.nodup_append.mpr
    ⟨nd,nodup _ _,fun x m y t e=>(sub x m).2 (e ▸ t)⟩
  have incl:xs++targets a k ⊆ labels l:=by
    intro x h
    exact (List.mem_append.mp h).elim (fun m=>(sub x m).1) (fun t=>covered v ok t)
  simpa only [List.length_append,count,labels,List.length_map] using un.length_le_of_subset incl

theorem split_count (a k:Nat) (l:Net) :
    (l.filter (fun c=>decide (c.z∈targets a k))).length+
    (l.filter (fun c=>decide (c.z∉targets a k))).length=l.length:=by
  induction l with
  | nil=>rfl
  | cons c q ih=>
    by_cases e:c.z∈targets a k <;> simp only [List.filter_cons,decide_eq_true_eq,e,
      not_true_eq_false,not_false_eq_true,ite_true,ite_false,List.length_cons] <;> omega

theorem exceptions (v:Valid a k) (two:2≤n) (hn:w≤n)
    (ok:Solves l (targets a k)) (fit:Fits l w) (nd:(labels l).Nodup) :
    (l.filter (exception n)).length+2*k≤2*l.length:=by
  let ex:=l.filter (exception n)
  let aux:=ex.filter (fun c=>decide (c.z∉targets a k))
  let req:=ex.filter (fun c=>decide (c.z∈targets a k))
  have exsub:ex.Sublist l:=List.filter_sublist
  have asub:aux.Sublist ex:=List.filter_sublist
  have rsub:req.Sublist ex:=List.filter_sublist
  have aa:aux.length+k≤l.length:=by
    have clean:(labels aux).Nodup:=nd.sublist ((asub.trans exsub).map Cell.z)
    rw [←List.length_map (f:=Cell.z)]
    refine quota v ok clean ?_
    intro x h
    obtain ⟨d,m,rfl⟩:=List.mem_map.mp h
    exact ⟨List.mem_map.mpr ⟨d,(asub.trans exsub).subset m,rfl⟩,
      of_decide_eq_true (List.mem_filter.mp m).2⟩
  have info:∀c∈req,c.y∈labels l ∧ c.y∉targets a k ∧ c.z=2*c.y+1:=by
    intro d m
    obtain ⟨u,tg⟩:=List.mem_filter.mp m
    obtain ⟨mem,pick⟩:=List.mem_filter.mp u
    obtain ⟨ne,rest⟩:=predecessor v (ok.1.proper two hn fit mem) pick (of_decide_eq_true tg)
    exact ⟨(List.mem_cons.mp (right_mem ok.1 mem)).resolve_left ne,rest⟩
  have rr:req.length+k≤l.length:=by
    have clean:(labels req).Nodup:=nd.sublist ((rsub.trans exsub).map Cell.z)
    rw [←List.length_map (f:=Cell.y)]
    refine quota v ok (inject_y clean (fun d m=>(info d m).2.2)) ?_
    intro x h
    obtain ⟨d,m,rfl⟩:=List.mem_map.mp h
    exact ⟨(info d m).1,(info d m).2.1⟩
  have e:req.length+aux.length=ex.length:=split_count a k ex
  change ex.length+2*k≤2*l.length
  omega

/-- A lower bound on the aggregate signed incremental costs. -/
theorem residues (v:Valid a k) (hk:1≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (ok:Solves l (targets a k)) (fit:Fits l w) (nd:(1::labels l).Nodup) :
    (w:Int)-1-2*((l.length:Int)-k)≤total (delta n) l:=by
  have top:M w∈labels l:=by
    apply covered v ok
    cases k with
    | zero=>omega
    | succ k=>
      rw [show w=a+2*k by omega,targets]
      exact List.mem_cons_self
  have:=v.large
  have:=aggregate (by omega) hn ok.1 fit nd top
  have:=exceptions v (by omega) hn ok fit (List.nodup_cons.mp nd).2
  omega

theorem sum_fee {f:Cell→Int} {B:Int} (s:∀c∈l,B+delta n c≤f c) :
    (l.length:Int)*B+total (delta n) l≤total f l:=by
  induction l with
  | nil=>simp [total]
  | cons c q ih=>
    have:=s c List.mem_cons_self
    have:=ih (fun _ m=>s _ (List.mem_cons_of_mem _ m))
    rw [total_cons,total_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

/-- With two or more auxiliaries this sharpens the elementary
    bound (k+2)B by w-5, with a further B-2 per extra auxiliary. -/
theorem multiple {f:Cell→Int} {B:Int} (v:Valid a k) (hk:1≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (ok:Solves l (targets a k)) (fit:Fits l w) (nd:(1::labels l).Nodup)
    (hb:2≤B) (s:∀c∈l,B+delta n c≤f c) (more:k+2≤l.length) :
    ((k:Int)+2)*B+w-5≤total f l:=by
  have:=residues v hk hw hn ok fit nd
  have:=sum_fee s
  have mul:=Int.mul_le_mul_of_nonneg_right
    (show (k:Int)+2≤l.length by omega) (show 0≤B-2 by omega)
  rw [Int.mul_sub,Int.mul_sub] at mul
  omega

#print axioms residues
#print axioms multiple
end WordBits.Column
