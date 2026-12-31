import BhLoosePay
namespace LP.Loose
open WordBits WordBits.Lowpass WordBits.ByCase
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

variable {q:Bool} {b:Int} {l t:Net} {f:Cell→Int} {H:List Nat}

def Reduction (b:Int) (f:Cell→Int) (l:Net) :=
  ∃t:Net,t⊆l ∧ Feasible t ∧ total f t=optimum b ∧ Profile b f t

def Outcome (b:Int) (f:Cell→Int) (l:Net) :=
  optimum b≤total f l ∧
  (l.length=26→26*b+42≤total f l ∧ (total f l=26*b+42→Solves l augmented ∧ AtDepth l 6)) ∧
  (total f l=optimum b→Reduction b f l)

theorem none26 (v:26*b+42<total f l) : Outcome b f l:=by
  unfold Outcome optimum
  exact ⟨by omega,fun _=>⟨by omega,fun _=>by omega⟩,fun _=>by omega⟩

theorem none27 (a:27≤l.length) (v:27*b+33<total f l) : Outcome b f l:=by
  unfold Outcome optimum
  exact ⟨by omega,fun _=>by omega,fun _=>by omega⟩

theorem size25 (r:Rule q b f l) (p:Frame q l []) : Outcome b f l:=by
  have len:=p.ge
  rw [List.length_nil] at len
  by_cases small:l.length=25
  · have c:=r.c25 p.original small
    have low:=c.1
    refine ⟨by unfold optimum;omega,fun _=>by omega,?_⟩
    intro e
    have v:total f l=25*b+59:=by unfold optimum at e;omega
    exact ⟨l,fun _ a=>a,⟨p.original,p.fit,p.distinct⟩,e,Or.inl ⟨small,v,c.2 v⟩⟩
  have w:=r.payment p (special0.lower p.wide p.perm)
  simp only [List.length_nil,Int.natCast_zero,Int.add_zero] at w
  have cash:=nonneg_pay r.nonneg
  have nn:=cash.1
  apply none26
  by_cases hi:11≤b
  · have e:=p.length
    rw [List.length_nil] at e
    obtain ⟨c,m,d⟩:=removed (q:=q) (l:=l) (by omega)
    have:=r.extra hi c m d
    have:=cash.2.2 _ m d
    omega
  omega

theorem all_three (p:Frame q l [3]) : (labels (trim q l)).Perm augmented:=by
  have e:=trim_perm p
  rw [required,List.map_append] at e
  exact e.trans List.perm_append_comm

theorem all_pair (p:Frame q l H) (a:H.Perm [3,9]) : (labels (trim q l)).Perm paired:=by
  have e:=trim_perm p
  rw [required,List.map_append] at e
  have b:(H.map Int.ofNat).Perm ([9,3]:List Int):=
    (a.map Int.ofNat).trans (.swap _ _ _)
  exact e.trans (List.perm_append_comm.trans (b.append_right _))

theorem trim_sub (q:Bool) (l:Net) : trim q l⊆l:=fun _ m=>(trim_iff.mp m).1

theorem one_three (r:Rule q b f l) (p:Frame q l [3]) : Outcome b f l:=by
  have len:=p.ge
  simp only [List.length_cons,List.length_nil] at len
  have ok:=p.three (List.mem_cons_self)
  have one:l.length=26→26*b+42≤total f l ∧
      (total f l=26*b+42→Solves l augmented ∧ AtDepth l 6):=by
    intro h
    have u:=r.c26 (fun _ m=>m) ok h
    exact ⟨u.1,fun e=>⟨ok,u.2 e⟩⟩
  have pay:=nonneg_pay r.nonneg
  by_cases zero:paid q f l=0
  · have dead:=pay.2.1 zero
    have pa:=all_three p
    have proof:=(evidence26 q).sum p pa (by decide) (r.zero _ p (by decide) dead)
    rw [dead.equal,lower26,show augmented.length=26 by rfl] at proof
    have fee:26*b+42≤total f l:=proof.1
    refine ⟨by unfold optimum;omega,one,?_⟩
    intro eq
    have cost:total f l=26*b+42:=by unfold optimum at eq;omega
    have yes:q=true:=by
      cases q
      · have:=r.nine rfl;unfold optimum at eq;omega
      rfl
    have no:=proof.2 yes cost
    have op:=closed_trim p no
    have x:Solves (trim q l) augmented:=
      ⟨op.1.1,fun _ m=>List.mem_cons_of_mem _ (pa.symm.subset m)⟩
    have sz:(trim q l).length=26:=by
      have:=pa.length_eq
      rw [labels,List.length_map] at this
      exact this
    have c:=r.c26 (trim_sub q l) x sz
    have v:total f (trim q l)=26*b+42:=dead.equal.trans cost
    exact ⟨trim q l,trim_sub _ _,op,dead.equal.trans eq,
      .inr (.inl ⟨sz,x,v,c.2 v⟩)⟩
  have nn:=pay.1
  cases q
  · have a:Gap (keep false l) 41:=(single_hit 3 (p.elig 3 List.mem_cons_self)).lower p.ready p.perm
    have lb:=r.payment p a
    simp only [List.length_cons,List.length_nil] at lb
    have:=r.nine rfl
    exact ⟨by unfold optimum;omega,one,fun _=>by unfold optimum at *;omega⟩
  have lb:=r.payment p (special1.lower p.ready p.perm)
  simp only [List.length_cons,List.length_nil] at lb
  exact none26 (by omega)

theorem size26 {x:Nat} (r:Rule q b f l) (p:Frame q l [x]) : Outcome b f l:=by
  by_cases a:x=3
  · subst x;exact one_three r p
  have tag:=p.elig _ List.mem_cons_self
  have g:=(single_hit x tag).lower p.wide p.perm
  rw [ite_eq_right a] at g
  have lb:=r.payment p g
  simp only [List.length_cons,List.length_nil] at lb
  have:= (nonneg_pay r.nonneg).1
  exact none26 (by omega)

theorem size27 (r:Rule q b f l) (p:Frame q l H) (m:2≤H.length) : Outcome b f l:=by
  have lower:=p.ge
  have bound:27≤l.length:=by omega
  rcases escape m p.elig p.nd p.wide p.pref p.perm with high|⟨a,low⟩
  · have:=r.high p m high
    exact none27 bound (by omega)
  have len:H.length=2:=a.length_eq
  have g:=r.payment p low
  rw [len] at g
  have info:=nonneg_pay r.nonneg
  have nn:=info.1
  refine ⟨by unfold optimum;omega,by intro;omega,?_⟩
  intro eq
  have h:total f l=27*b+33 ∧ paid q f l=0:=by unfold optimum at eq;omega
  have dead:=info.2.1 h.2
  have pa:=all_pair p a
  have ni:1027∉H:=fun hit=>(by decide : 1027∉[3,9]) (a.subset hit)
  have proof:=(evidence27 q).sum p pa ni (r.zero _ p ni dead)
  rw [dead.equal,lower27,show paired.length=27 by rfl] at proof
  have no:=proof.2 rfl h.1
  have op:=closed_trim p no
  have x:Solves (trim q l) paired:=
    ⟨op.1.1,fun _ m=>List.mem_cons_of_mem _ (pa.symm.subset m)⟩
  have sz:(trim q l).length=27:=by
    have:=pa.length_eq
    rw [labels,List.length_map] at this
    exact this
  have c:=r.c27 (trim_sub q l) x sz
  have v:total f (trim q l)=27*b+33:=dead.equal.trans h.1
  exact ⟨trim q l,trim_sub _ _,op,dead.equal.trans eq,
    .inr (.inr ⟨sz,x,v,c.2 v⟩)⟩

theorem relaxed (s:Feasible l) (r:Rule q b f l) : Outcome b f l:=by
  obtain ⟨H,p⟩:=project s.1 s.2.1 s.2.2 q
  match H with
  | []=>exact size25 r p
  | [_]=>exact size26 r p
  | _::_::_=>exact size27 r p (by simp)

theorem Outcome.depth (a:Outcome b f l) (e:total f l=optimum b) {d:Nat} (h:Staged l d) :
    leastDepth b≤d:=by
  obtain ⟨t,sub,_,eq,prof⟩:=a.2.2 e
  obtain ⟨v,root,eqs⟩:=h
  have w:Staged t d:=⟨v,root,fun _ m=>eqs _ (sub m)⟩
  unfold optimum at eq
  rcases prof with ⟨_,_,z,low⟩|⟨_,_,v,x⟩|⟨_,_,v,x⟩
  · have:=low d w;unfold leastDepth;split <;>omega
  · have:=x.2 d w;unfold leastDepth;split <;>omega
  have:=x.2 d w;unfold leastDepth;split <;>omega

#print axioms relaxed
#print axioms Outcome.depth
end LP.Loose
