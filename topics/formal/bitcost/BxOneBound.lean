import BxOneOdd
namespace WordBits.One
set_option maxHeartbeats 1850000
variable {a b i j k n p r w:Nat} {x y u z:Int} {l:Net} {c:Cell}

def First3 (a i:Nat):Prop:=i=a ∨ i=a+2 ∨ i=a+4

theorem first_detached (ha:6≤a) (b:Nat) : ∃i,First3 a i ∧ ¬Near b i:=by
  by_cases t:Near b a
  · by_cases t':Near b (a+2)
    · exact ⟨a+4,.inr (.inr rfl),by unfold Near at *;omega⟩
    exact ⟨a+2,.inr (.inl rfl),t'⟩
  exact ⟨a,.inl rfl,t⟩

theorem two_detached (less:b+1<a) :
    ∃i j, First3 a i ∧ First3 a j ∧ i≠j ∧ ¬Near b i ∧ ¬Near b j:=by
  by_cases t:Near b a
  · refine ⟨a+2,a+4,.inr (.inl rfl),.inr (.inr rfl),by omega,?_⟩
    unfold Near at *;omega
  by_cases t':Near b (a+2)
  · exact ⟨a,a+4,.inl rfl,.inr (.inr rfl),by omega,t,by unfold Near at *;omega⟩
  exact ⟨a,a+2,.inl rfl,.inr (.inl rfl),by omega,t,t'⟩

theorem odd_bound (h:Clean a n w u l) (o:OddAux u)
    (three:∀{i},First3 a i→InBand a i ∧ M i∈labels l) : (2:Int)*a-1≤total (delta n) l:=by
  obtain ⟨b,hb,ob,rfl⟩:=o
  have ng:=h.nonneg (by
    intro i hi pick
    have:=exclusive pick (whole b)
    have:=hi.2.2;omega)
  by_cases m:M b∈labels l
  · by_cases wide:a≤b+1
    · obtain ⟨j,hit,pj⟩:=odd_first h hb ob wide m
      obtain ⟨i,first,away⟩:=first_detached h.high b
      obtain ⟨hi,mi⟩:=three first
      have pi:=odd_other h hb ob hi mi away
      have ne:M i≠M j:=by
        intro e
        have:=M_inj e
        subst j
        have:=hi.2.2
        rcases hit with e|e
        · omega
        exact away e
      have:=pi.pair pj ne ng
      omega
    obtain ⟨i,j,fi,fj,ne,di,dj⟩:=two_detached (show b+1<a by omega)
    obtain ⟨hi,mi⟩:=three fi
    obtain ⟨hj,mj⟩:=three fj
    have pi:=odd_other h hb ob hi mi di
    have pj:=odd_other h hb ob hj mj dj
    have:=pi.pair pj (fun e=>ne (M_inj e)) ng
    omega
  obtain ⟨hi,mi⟩:=three (i:=a) (.inl rfl)
  obtain ⟨hj,mj⟩:=three (i:=a+2) (.inr (.inl rfl))
  have pi:=no_aux_paid h m hi mi
  have pj:=no_aux_paid h m hj mj
  have:=pi.pair pj (fun e=>by have:=M_inj e;omega) ng
  omega

theorem index_mem (lt:i<k) : M (a+2*i)∈targets a k:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    by_cases e:i=k
    · rw [e];exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih (by omega))

theorem initial_indices (v:Valid a k) (hk:3≤k) (h:Solves l (targets a k))
    (f:First3 a i) : InBand a i ∧ M i∈labels l:=by
  have m:M i∈targets a k:=by
    rcases f with rfl|rfl|rfl
    · exact index_mem (a:=i) (i:=0) (by omega)
    · exact index_mem (i:=1) (by omega)
    exact index_mem (i:=2) (by omega)
  obtain ⟨j,hj,e⟩:=v.band m
  exact ⟨(M_inj e).symm ▸ hj,covered v h m⟩

theorem last_index (v:Valid a k) (hk:3≤k) (hw:w+2=a+2*k) (h:Solves l (targets a k)) :
    InBand a w ∧ M w∈labels l:=by
  have m:M w∈targets a k:=by
    rw [show w=a+2*(k-1) by omega]
    exact index_mem (by omega)
  obtain ⟨j,hj,e⟩:=v.band m
  exact ⟨(M_inj e).symm ▸ hj,covered v h m⟩

theorem net_bound (v:Valid a k) (hk:3≤k) (hw:w+2=a+2*k) (h:Solves l (targets a k))
    (cl:Clean a n w u l) : (w:Int)≤total (delta n) l:=by
  obtain ⟨bw,mw⟩:=last_index v hk hw h
  have lg:=cl.high
  by_cases o:OddAux u
  · have:=odd_bound cl o (initial_indices v hk h)
    have:=bw.2.1;omega
  by_cases p:PlusAux u
  · obtain ⟨ba,ma⟩:=initial_indices v hk h (i:=a) (.inl rfl)
    have:=plus_bound cl p ba bw (by omega) ma mw
    omega
  have paid:=regular_credit cl o p (d:=0) (.inl rfl)
  have ne:M w≠3:=by intro e;have:=M_eq3 e;omega
  have:=paid.2 mw ne w (Trace.full w)
  omega

#print axioms odd_bound
#print axioms net_bound

end WordBits.One
