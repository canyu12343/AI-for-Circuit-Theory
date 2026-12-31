import BgErase

namespace LP
open WordBits WordBits.Lowpass

set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

variable {b u:Int} {f:Cell→Int} {c:Cell} {l:Net} {q:Bool} {H:List Nat} {L:Path}

theorem required_part (s:Solves l filter15) : T⊆outputs (keep q l):=by
  intro x m
  have a:(x:Int)∈filter15:=by
    have eq:filter15=T.map Int.ofNat:=by decide +kernel
    rw [eq]; exact List.mem_map.mpr ⟨x,m,rfl⟩
  have ne:(x:Int)≠1:=by have:=(disjoint_T _ m).2.2;omega
  exact kept_outside ((List.mem_cons.mp (s.2 a)).resolve_left ne) (disjoint m)

theorem split_outputs (s:Solves l filter15) (fit:Fits l 11) (nd:Distinct l) (q:Bool) :
    ∃H:List Nat,Eligible H ∧ H.Nodup ∧ (outputs (keep q l)).Perm (required H):=by
  let X:=outputs (keep q l)
  let H:=X.filter fun x=> !decide (x∈T)
  let Y:=X.filter fun x=>decide (x∈T)
  have n:(1::X).Nodup:=domain_nodup s.1 fit nd
  obtain ⟨r,ndx⟩:=List.nodup_cons.mp n
  have split:(Y++H).Perm X:=List.filter_append_perm (fun x=>decide (x∈T)) X
  have lo:T⊆Y:=by
    intro x m
    exact List.mem_filter.mpr ⟨required_part s m,decide_eq_true m⟩
  have hi:Y⊆T:=fun _ m=>of_decide_eq_true (List.mem_filter.mp m).2
  have ny:Y.Nodup:=List.filter_sublist.nodup ndx
  have p:Y.Perm T:=ByCase.exact_cover (by decide +kernel) lo (ny.length_le_of_subset hi)
  refine ⟨H,?_,List.filter_sublist.nodup ndx,split.symm.trans (p.append_right H)⟩
  intro h m
  obtain ⟨a,g⟩:=List.mem_filter.mp m
  have t:=(keep_label s.1 fit a).2
  exact ⟨t,fun e=>r (e ▸ a),by simpa using g⟩

structure Frame (q:Bool) (l:Net) (H:List Nat) : Prop where
  original:Solves l filter15
  fit:Fits l 11
  distinct:Distinct l
  elig:Eligible H
  nd:H.Nodup
  perm:(outputs (keep q l)).Perm (required H)
  ready:Ready q H (keep q l)
  pref:Prefix (keep q l)

theorem project (s:Solves l filter15) (fit:Fits l 11) (nd:Distinct l) (q:Bool) :
    ∃H:List Nat,Frame q l H:=by
  obtain ⟨H,v,h,pa⟩:=split_outputs s fit nd q
  have ne:1∉H:=fun a=>(v 1 a).2.1 rfl
  exact ⟨H,s,fit,nd,v,h,pa,carry_ready s.1 fit nd ne pa.subset
    (separated s.1 fit nd pa),carry_prefix s.1 fit nd⟩

theorem Frame.wide (h:Frame q l H) : Ready false H (keep q l):=by
  cases q
  · exact h.ready
  exact h.ready.eight

theorem Frame.length (h:Frame q l H) : (keep q l).length=25+H.length:=by
  have t:=h.perm.length_eq
  rw [outputs,List.length_map,required,List.length_append,base_len] at t
  exact t

theorem Frame.output (h:Frame q l H) {x:Nat} (m:x∈H) : (x:Int)∈labels l:=
  (keep_label h.original.1 h.fit (h.perm.symm.subset (List.mem_append.mpr (.inr m)))).1

theorem Frame.three (h:Frame q l H) (m:3∈H) : Solves l augmented:=by
  refine ⟨h.original.1,?_⟩
  intro x t
  change x∈3::filter15 at t
  rcases List.mem_cons.mp t with rfl|a
  · exact List.mem_cons_of_mem _ (h.output m)
  exact h.original.2 a

theorem Frame.pair (h:Frame q l H) (m:H.Perm [3,9]) : Solves l paired:=by
  have a:=h.three (m.symm.subset (by decide))
  refine ⟨a.1,?_⟩
  intro x t
  change x∈9::augmented at t
  rcases List.mem_cons.mp t with rfl|w
  · exact List.mem_cons_of_mem _ (h.output (m.symm.subset (by decide : 9∈[3,9])))
  exact a.2 w

def floorCost (b:Int) (c:Cell) : Int :=
  b+(width (reduced c).z:Int)-(debit (reduced c):Int)

/-- The three numerical bounds do not assume a particular implementation of
    trailing/leading-bit logic. A discount on 1027 is allowed only after 3.
    A uniform lower bound u on removed gates is enough. -/
structure Policy (q:Bool) (b u:Int) (f:Cell→Int) : Prop where
  lo:8≤b
  nonneg:0≤u
  expensive:11≤b→b-3≤u
  extra:q=false→b=8 ∧ 1≤u
  dropped_cost:∀c:Cell,Clean c→dropped q c=true→u≤f c
  ordinary:∀c:Cell,Clean c→dropped q c=false→floorCost b c≤f c

theorem shortened (q:Bool) (l:Net) : (keep q l).length≤l.length:=by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons c t ih=>rw [keep,List.length_cons];split <;> (try rw [List.length_cons]) <;>omega

def raw (b:Int) (L:Path) : Int :=
  (L.length:Int)*b+(((outputs L).map width).sum:Int)-((L.map debit).sum:Int)

theorem raw_step (b:Int) (L:Path) (c:Cell) :
    raw b (reduced c::L)=floorCost b c+raw b L:=by
  unfold raw floorCost
  rw [show outputs (reduced c::L)=(reduced c).z::outputs L from rfl,
    List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
  simp only [List.map_cons,List.sum_cons,Int.natCast_add]
  omega

theorem Policy.cost (s:Policy q b u f) (h:∀c∈l,Clean c) :
    raw b (keep q l)+(if (keep q l).length<l.length then u else 0) ≤ total f l:=by
  induction l with
  | nil=>simp [keep,raw,total,outputs]
  | cons c t ih=>
    have tail:=ih fun d m=>h d (List.mem_cons_of_mem _ m)
    have r:=h c List.mem_cons_self
    have nn:=s.nonneg
    have len:=shortened q t
    rw [keep,total_cons,List.length_cons]
    cases d:dropped q c
    · rw [ite_eq_right (by decide : ¬false=true),raw_step,List.length_cons]
      have:=s.ordinary c r d
      split <;> split at tail <;> omega
    rw [ite_eq_left rfl]
    have:=s.dropped_cost c r d
    split <;> split at tail <;> omega

theorem Frame.price (p:Frame q l H) (s:Policy q b u f) :
    raw b (keep q l)+(if 25+H.length<l.length then u else 0) ≤ total f l:=by
  have hh:=s.cost (all_clean p.original.1 p.fit p.distinct)
  rw [p.length] at hh
  exact hh

theorem Gap.cost {v:Nat} (g:Gap L v) (b:Int) :
    (L.length:Int)*b+(v:Int)≤raw b L:=by
  rw [Gap] at g
  unfold raw
  omega

end LP
