import RefCore

/- Actual gate semantics. Input shifts always put the shifted operand first.
   For an output shift the two parents are interchangeable. All lists use the
   reverse of execution order, as in Gap.Circuit. No uniqueness is assumed. -/
namespace RightRef.Graph
open Acceptance.Ref Gap Safe

abbrev Val := List Int
abbrev Code := List Instr
def labels (c:Code) : Val := c.map Instr.z

def operation (i:Instr) : Prop :=
  1≤i.q ∧
  if i.right then
    2^i.q*i.z=i.a+i.b ∨ 2^i.q*i.z=i.a-i.b ∨ 2^i.q*i.z=i.b-i.a
  else
    2^i.q*i.a=i.b+i.z ∨ 2^i.q*i.a=i.b-i.z ∨ 2^i.q*i.a=i.z-i.b

/-- All three differences are interpreted with their actual integer sign. -/
inductive Legal : Code → Prop
  | nil : Legal []
  | cons {i:Instr} {c:Code} (prev:Legal c)
      (ha:i.a∈1::labels c) (hb:i.b∈1::labels c)
      (pos:0<i.z) (odd:IsOdd i.z) (op:operation i) : Legal (i::c)

def plus (i:Instr) : Bool := decide (2^i.q*i.z=i.a+i.b)
def Right (P:Bool→Nat→Prop) (c:Code) : Prop :=
  ∀ i∈c, i.right=true → P (plus i) i.q
def Left (s:Nat) (c:Code) : Prop := ∀ i∈c, i.right=false → i.q≤s

def Hit (e:Step) (i:Instr) : Prop := Matches e i.right i.z i.a i.b i.q

/-- Strict dependency order. Other gates are allowed between the marked
   instructions, and either order of the right-shift parents is accepted. -/
def Chain (c:Code) (u v t:Step) : Prop :=
  ∃ (p q r s:Code) (i j k:Instr),
    c=p++k::(q++j::(r++i::s)) ∧ Hit u i ∧ Hit v j ∧ Hit t k

variable {c:Code} {l V S B T:Val} {i:Instr} {e:Step} {s:Nat} {R:Nat→Prop}

theorem op_gate (o:operation i) : Gate i.a i.b i.z := by
  rcases o with ⟨q,h⟩
  split at h
  · exact .inr (.inr ⟨i.q,q,h⟩)
  exact .inl ⟨i.q,q,h⟩

theorem project (ok:Legal c) : Circuit (labels c) := by
  induction ok with
  | nil => exact .root
  | cons _ ha hb pos odd op ih => exact .push ih ha hb (op_gate op) pos odd

theorem realize (cap:Capped s R l) :
    ∃ c:Code, Legal c ∧ labels c=l ∧ Left s c ∧ Right (fun _=>R) c := by
  induction cap with
  | root => exact ⟨[],.nil,rfl,by simp [Left],by simp [Right]⟩
  | @push a b z l _ ma mb op pos odd ih =>
    obtain ⟨c,legal,rfl,left,right⟩:=ih
    rcases op with ⟨q,hq,hc,eq⟩|⟨q,hq,hc,eq⟩|⟨q,hq,hc,eq⟩
    · refine ⟨⟨z,a,b,q,false⟩::c,.cons legal ma mb pos odd ⟨hq,eq⟩,rfl,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨fun _=>hc,left⟩
      exact List.forall_mem_cons.mpr ⟨by simp,right⟩
    · refine ⟨⟨z,b,a,q,false⟩::c,.cons legal mb ma pos odd ⟨hq,eq⟩,rfl,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨fun _=>hc,left⟩
      exact List.forall_mem_cons.mpr ⟨by simp,right⟩
    refine ⟨⟨z,a,b,q,true⟩::c,.cons legal ma mb pos odd ⟨hq,eq⟩,rfl,?_,?_⟩
    · exact List.forall_mem_cons.mpr ⟨by simp,left⟩
    exact List.forall_mem_cons.mpr ⟨fun _=>hc,right⟩

theorem realize_all (cl:Circuit l) : ∃ c:Code,Legal c ∧ labels c=l := by
  obtain ⟨s,h⟩:=any_circuit cl
  obtain ⟨c,v,e,_⟩:=realize h
  exact ⟨c,v,e⟩

theorem first (ok:Legal c) (one:1∈S) (miss:¬labels c⊆S) :
    ∃ (p r:Code) (g:Instr), c=p++g::r ∧ Legal r ∧
      g.z∉S ∧ g.a∈1::labels r ∧ g.b∈1::labels r ∧
      g.a∈S ∧ g.b∈S ∧ operation g := by
  induction ok with
  | nil => exact (miss (by simp [labels])).elim
  | @cons i c prev ha hb _ _ op ih =>
    by_cases cover:labels c⊆S
    · have sub:1::labels c⊆S := List.cons_subset.mpr ⟨one,cover⟩
      exact ⟨[],c,i,rfl,prev,fun h=>miss (List.cons_subset.mpr ⟨h,cover⟩),
        ha,hb,sub ha,sub hb,op⟩
    obtain ⟨p,r,g,e,tail⟩:=ih cover
    exact ⟨i::p,r,g,by simp [e],tail⟩

theorem match_op (cert:testGate e i.a i.b i.z=true) (ok:operation i) : Hit e i := by
  simp only [testGate,Bool.and_eq_true] at cert
  obtain ⟨hq,h⟩:=ok
  unfold Hit
  cases flag:i.right
  · rw [flag] at h
    exact match_left cert.1.1 hq h
  rw [flag] at h
  exact match_right cert.2 hq h

theorem exit (ok:Legal c) (cert:cut V S B e=true)
    (sub:labels c⊆V) (miss:¬labels c⊆S) :
    ∃ (p r:Code) (g:Instr), c=p++g::r ∧ Legal r ∧ labels r⊆V ∧
      g.a∈1::labels r ∧ g.b∈1::labels r ∧ Hit e g := by
  simp only [cut,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true] at cert
  obtain ⟨p,r,g,rfl,lr,ng,ha,hb,sa,sb,op⟩:=first ok cert.1.1.1 miss
  have tail:g.z::labels r⊆V := (List.subset_append_right (labels p) _).trans
    (by simpa only [labels,List.map_append,List.map_cons] using sub)
  have memB: g.z∈B:=(cert.1.2 g.z (tail List.mem_cons_self)).resolve_left ng
  have test:=cert.2
  simp only [exits,List.all_eq_true] at test
  exact ⟨p,r,g,rfl,lr,(List.cons_subset.mp tail).2,ha,hb,match_op (test _ memB _ sa _ sb) op⟩

theorem parentA (h:Hit e i) (ha:i.a∈l) (hb:i.b∈l) : e.a∈l := by
  have q:=h.2.2.2
  split at q
  · rcases q.1 with ⟨e,_⟩|⟨_,e⟩
    · exact e ▸ ha
    exact e ▸ hb
  exact q.1 ▸ ha

theorem parentB (h:Hit e i) (ha:i.a∈l) (hb:i.b∈l) : e.b∈l := by
  have q:=h.2.2.2
  split at q
  · rcases q.1 with ⟨_,e⟩|⟨e,_⟩
    · exact e ▸ hb
    exact e ▸ ha
  exact q.2.1 ▸ hb

theorem chain {u v t:Step} {Su Bu Sv Bv St Bt:Val} (ok:Legal c) (sub:labels c⊆V)
    (target:(13:Int)∈labels c)
    (cu:cut V Su Bu u=true) (cv:cut V Sv Bv v=true) (ct:cut V St Bt t=true)
    (nv:t.b∉Sv) (nu:v.a∉Su) : Chain c u v t := by
  have no:(13:Int)∉St :=
    by simp only [cut,Bool.and_eq_true,decide_eq_true_eq] at ct;exact ct.1.1.2
  obtain ⟨p,a,k,rfl,la,sa,ka,kb,hk⟩:=exit ok ct sub (fun h=>no (h target))
  have mv:=parentB hk ka kb
  have onev:1∈Sv:=by simp only [cut,Bool.and_eq_true,decide_eq_true_eq] at cv;exact cv.1.1.1
  obtain ⟨q,b,j,rfl,lb,sb,ja,jb,hj⟩:=exit la cv sa
    (fun h=>nv (List.cons_subset.mpr ⟨onev,h⟩ mv))
  have mu:=parentA hj ja jb
  have oneu:1∈Su:=by simp only [cut,Bool.and_eq_true,decide_eq_true_eq] at cu;exact cu.1.1.1
  obtain ⟨r,d,i,rfl,_,_,_,_,hi⟩:=exit lb cu sb
    (fun h=>nu (List.cons_subset.mpr ⟨oneu,h⟩ mu))
  exact ⟨p,q,r,d,i,j,k,rfl,hi,hj,hk⟩

theorem perm_of_cover (nd:V.Nodup) (sub:V⊆l) (le:l.length≤V.length) :
    V.Perm l := by
  induction V generalizing l with
  | nil => have z:l=[]:=by simpa using le
           rw [z]
  | cons x xs ih =>
    obtain ⟨nx,nn⟩:=List.nodup_cons.mp nd
    obtain ⟨m,s⟩:=List.cons_subset.mp sub
    have pm:=List.perm_cons_erase m
    have incl:xs⊆l.erase x:=by
      intro z hz
      have hm:=pm.subset (s hz)
      exact (List.mem_cons.mp hm).resolve_left (fun e=>nx (e ▸ hz))
    have small:(l.erase x).length≤xs.length:=by
      have eq:=pm.length_eq
      simp only [List.length_cons] at eq le
      omega
    exact ((ih nn incl small).cons x).trans pm.symm

theorem parent_pos (ok:Legal c) : ∀ g∈c,0<g.a ∧ 0<g.b:=by
  induction ok with
  | nil => simp
  | @cons g c prev ha hb _ _ _ ih =>
    have take:∀z∈1::labels c,0<z:= List.forall_mem_cons.mpr ⟨by decide,
      fun _ m=>((project prev).good _ m).1⟩
    exact List.forall_mem_cons.mpr ⟨⟨take _ ha,take _ hb⟩,ih⟩

theorem right_must {u v t:Step} (ok:Legal c) (h:Chain c u v t)
    (r:t.right=true) {P:Bool→Nat→Prop} (b:Right P c) : P t.plus t.q := by
  obtain ⟨p,q,r',s,i,j,k,rfl,_,_,hk⟩:=h
  have mem:k∈p++k::(q++j::(r'++i::s)):=by simp
  have rt:k.right=true:=hk.2.1.trans r
  obtain ⟨pa,pb⟩:=parent_pos ok k mem
  have hs:=hk.2.2.2
  rw [rt] at hs
  have pl:plus k=t.plus:=by
    cases sign:t.plus <;> simp [sign,plus] at hs ⊢
    · rcases hs.2 with e|e <;> omega
    exact hs.2
  rw [←pl,←hk.2.2.1]
  exact b _ mem rt

#print axioms chain
#print axioms perm_of_cover
#print axioms right_must
end RightRef.Graph
