import BhPorts
namespace LP.Loose
open WordBits WordBits.Lowpass WordBits.ByCase
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

variable {q:Bool} {c:Cell} {l t:Net} {H:List Nat} {x:Int} {f:Cell→Int}

def trim (q:Bool) (l:Net) := l.filter fun c=> !dropped q c

theorem trim_iff : c∈trim q l ↔ c∈l ∧ dropped q c=false:=by
  simp [trim]

theorem trim_cons :
    trim q (c::l)=if dropped q c then trim q l else c::trim q l:=by
  rw [trim,List.filter_cons];cases dropped q c <;> rfl

theorem trim_labels (s:Legal l) :
    labels (trim q l)=(outputs (keep q l)).map Int.ofNat:=by
  induction s with
  | base=>rfl
  | @step c t _ _ _ ok ih=>
    rw [trim_cons,keep];split
    · exact ih
    change c.z::labels (trim q t)=(c.z.toNat:Int)::(outputs (keep q t)).map Int.ofNat
    rw [ih,Int.toNat_of_nonneg (by have:=ok.2.1;omega)]

theorem trim_perm (p:Frame q l H) :
    (labels (trim q l)).Perm ((required H).map Int.ofNat):=by
  rw [trim_labels p.original.1];exact p.perm.map _

theorem trim_ne (p:Frame q l H) {a:Cell} (m:a∈l) (dr:dropped q a=true) :
    a.z∉labels (trim q l):=by
  intro h
  obtain ⟨c,t,v⟩:=List.mem_map.mp h
  obtain ⟨e,r⟩:=trim_iff.mp t
  have eq:=unique_source (List.nodup_cons.mp p.distinct).2 e m v
  rw [eq,dr] at r;contradiction

theorem preserve_distinct (nd:Distinct l) : Distinct (trim q l):=by
  have sub:List.Sublist (labels (trim q l)) (labels l):=List.filter_sublist.map _
  exact (sub.cons_cons 1).nodup nd

theorem preserve_fit (fit:Fits l 11) : Fits (trim q l) 11:=
  fun a m=>fit a (trim_iff.mp m).1

theorem preserve_stages {d:Nat} (s:Staged l d) : Staged (trim q l) d:=by
  obtain ⟨a,z,p⟩:=s
  exact ⟨a,z,fun _ m=>p _ (trim_iff.mp m).1⟩

def Dead (q:Bool) (f:Cell→Int) (l:Net) :=
  ∀c∈l,dropped q c=true→f c=0

theorem Dead.equal (h:Dead q f l) : total f (trim q l)=total f l:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have old:=ih (fun c m=>h c (List.mem_cons_of_mem _ m))
    rw [trim_cons,total_cons];split
    · next g=>rw [old,h _ List.mem_cons_self g,Int.zero_add]
    rw [total_cons,old]

theorem trim_source (m:x∈1::labels t) (h:∀a∈t,dropped q a=true→a.z≠x) :
    x∈1::labels (trim q t):=by
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  obtain ⟨a,f,rfl⟩:=List.mem_map.mp m
  have p:dropped q a=false:=by
    cases e:dropped q a
    · rfl
    exact (h a f e rfl).elim
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,trim_iff.mpr ⟨f,p⟩,rfl⟩)

def Untouched (q:Bool) (l:Net) :=
  ∀c∈trim q l,∀a∈l,dropped q a=true→a.z≠c.x ∧ a.z≠c.y

theorem legal_trim (s:Legal l) (e:Untouched q l) : Legal (trim q l):=by
  induction s with
  | base=>exact .base
  | @step c t _ x y ok ih=>
    have old:Untouched q t:=by
      intro d a b m h
      have n:=trim_iff.mp a
      exact e d (trim_iff.mpr ⟨List.mem_cons_of_mem _ n.1,n.2⟩) b
        (List.mem_cons_of_mem _ m) h
    have tail:=ih old
    rw [trim_cons];split
    · exact tail
    next k=>
      have m:c∈trim q (c::t):=trim_iff.mpr ⟨List.mem_cons_self,by simp at k;exact k⟩
      have f:=e c m
      exact .step tail (trim_source x fun a n h=>(f a (List.mem_cons_of_mem _ n) h).1)
        (trim_source y fun a n h=>(f a (List.mem_cons_of_mem _ n) h).2) ok

theorem closed_trim (p:Frame q l H) (e:Untouched q l) : Feasible (trim q l):=by
  refine ⟨⟨legal_trim p.original.1 e,?_⟩,preserve_fit p.fit,preserve_distinct p.distinct⟩
  rw [trim_labels p.original.1,show filter15=T.map Int.ofNat by decide +kernel]
  intro x m
  obtain ⟨u,v,rfl⟩:=List.mem_map.mp m
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,required_part p.original v,rfl⟩)

end LP.Loose
