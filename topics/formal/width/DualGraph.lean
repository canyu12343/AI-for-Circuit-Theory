import DualClear

/- Graph-level width bound, conditional only on the separate arithmetic
classification. The induction decreases an integer bound on all labels;
it does not need a minimal graph or explicit storage of pointer choices. -/
namespace Safe.Dual
open Gap
variable {M J H t : Int} {l m T : List Int} {w n : Nat}

theorem outside (fit : ∀ x∈T, x<M) (mem : t∈l) (big : M≤t) : t∈Extra T l := by
  have no : t∉T := fun h => by have := fit t h;omega
  exact List.mem_filter.mpr ⟨mem,by simp [no]⟩

theorem only_two (len : (Extra T l).length≤2) (h : H∈Extra T l)
    (j : J∈Extra T l) (m : t∈Extra T l) (ne : H≠J) (other : t≠H) : t=J := by
  by_cases eq : t=J
  · exact eq
  have nd : [t,H,J].Nodup := by simp [eq,ne,other]
  have sub : [t,H,J]⊆Extra T l := List.cons_subset.mpr ⟨m,
    List.cons_subset.mpr ⟨h,List.cons_subset.mpr ⟨j,by simp⟩⟩⟩
  have : 3≤(Extra T l).length := nd.length_le_of_subset sub
  omega

theorem choose_second (one : 1<M) (large : M+1<H) (even : ∃ v : Int, M=2*v)
    (fit : ∀ x∈T, x<M) (c : Circuit l) (hit : H∈l)
    (bnd : ∀ x∈l, x≤H) (len : (Extra T l).length≤2) :
    ∃ J, M≤J ∧ J<H ∧ IsOdd J ∧ Domain M J H l := by
  have pick : ∃ J, M≤J ∧ J<H ∧ IsOdd J ∧
      ∀ z∈l, M≤z → z≠H → z=J := by
    by_cases second : ∃ J∈l, M≤J ∧ J≠H
    · obtain ⟨J,mj,lo,ne⟩ := second
      have := bnd J mj
      exact ⟨J,lo,by omega,(c.good J mj).2,fun _ mz ge diff =>
        only_two len (outside fit hit (by omega)) (outside fit mj lo)
          (outside fit mz ge) ne.symm diff⟩
    obtain ⟨v,e⟩ := even
    exact ⟨M+1,by omega,large,⟨v,by omega⟩,
      fun z hz ge ne => (second ⟨z,hz,ge,ne⟩).elim⟩
  obtain ⟨j,lo,hi,oj,unique⟩ := pick
  refine ⟨j,lo,hi,oj,?_⟩
  intro z hz ne
  rcases List.mem_cons.mp hz with e|mem
  · subst z
    exact ⟨⟨by decide,by omega,one_odd⟩,.inl ⟨by decide,one,one_odd⟩⟩
  obtain ⟨p,o⟩ := c.good _ mem
  have := bnd _ mem
  refine ⟨⟨p,by omega,o⟩,?_⟩
  by_cases ge : M≤z
  · exact .inr (unique _ mem ge ne)
  exact .inl ⟨p,by omega,o⟩

theorem remove_top (one : 1<M) (large : M+1<H) (even : ∃ v : Int, M=2*v)
    (fit : ∀ x∈T, x<M) (c : Circuit l) (out : Outputs T l) (clean : Clean l)
    (bnd : ∀ x∈l, x≤H) (len : (Extra T l).length≤2)
    (classify : ∀ J, M≤J → J<H → IsOdd J → IsOdd H → Three M J H →
      ∃ a b, Rule M J H a b) :
    ∃ m, Circuit m ∧ Outputs T m ∧ m.length≤l.length ∧ ∀ x∈m, x<H := by
  by_cases has : H∈l
  · obtain ⟨J,lo,hi,oj,dom⟩ := choose_second one large even fit c has bnd len
    by_cases many : Three M J H
    · obtain ⟨a,b,r⟩ := classify J lo hi oj (c.good _ has).2 many
      obtain ⟨m,cl⟩ := clear r one dom c
      refine ⟨m,cl.circuit,?_,cl.length,fun x hx => by have := cl.low x hx;omega⟩
      intro t ht
      have lim := fit _ ht
      have mem := out t ht
      exact cl.retain _ mem (partition dom mem |>.resolve_right
        (fun bg => by have := r.large bg;omega))
    obtain ⟨m,d⟩ := drop c clean (by omega) dom many
    exact ⟨m,d.circuit,fun t ht => d.retain _ (out t ht) (by have := fit t ht;omega),
      d.length,d.low⟩
  refine ⟨l,c,out,Nat.le_refl _,?_⟩
  intro x hx
  have := bnd x hx
  have : x≠H := fun e => has (e ▸ hx)
  omega

theorem cube (w : Nat) : (2:Int)^(3*w)=(2^w)^3 := by
  rw [Nat.mul_comm,Int.pow_mul]

theorem lower_all (w : Nat) (T : List Int) (hw : 3≤w)
    (nd : T.Nodup) (no1 : 1∉T) (fit : Fits w T) (classify : Classification w)
    (H : Int) (high : 2^(3*w)≤H) (c : Circuit l) (out : Outputs T l)
    (budget : l.length≤T.length+2) (bnd : ∀ x∈l, x≤H) :
    ∃ m, Circuit m ∧ Outputs T m ∧ m.length≤l.length ∧ ∀ x∈m, x<H := by
  obtain ⟨p,cp,clean,sub,len,all⟩ := prune c
  have op : Outputs T p := by
    intro x hx
    rcases List.mem_cons.mp (out x hx) with e|h
    · rw [e];exact List.mem_cons_self
    exact all _ h
  have count := count_extra nd no1 op
  have hi := Dyad.pow_le hw
  have big := Dyad.pow_le (show w+1≤3*w by omega)
  rw [Int.pow_succ] at big
  have even : ∃ v : Int, 2^w=2*v := by
    obtain ⟨v,e⟩ := Dyad.even_scaled (by omega : 0<w) 1
    exact ⟨v,by omega⟩
  have rule : ∀ J, 2^w≤J → J<H → IsOdd J → IsOdd H → Three (2^w) J H →
      ∃ a b, Rule (2^w) J H a b := by
    intro J lo up oj oh g
    rw [cube] at high
    obtain ⟨a,b,_,_,eq,mixed⟩ := classify J H lo up high oj oh g
    exact ⟨a,b,⟨lo,up⟩,eq,mixed⟩
  obtain ⟨m,cm,om,lm,bs⟩ := remove_top (by omega) (by omega) even fit cp op clean
    (fun x hx => bnd _ (sub hx)) (by omega) rule
  exact ⟨m,cm,om,by omega,bs⟩

theorem bounded (w : Nat) (T : List Int) (hw : 3≤w)
    (nd : T.Nodup) (no1 : 1∉T) (fit : Fits w T) (classify : Classification w)
    (u : Nat) (c : Circuit l) (out : Outputs T l) (budget : l.length≤T.length+2)
    (bnd : ∀ x∈l, x≤u) :
    ∃ m, Circuit m ∧ Outputs T m ∧ Fits (3*w) m ∧ m.length≤l.length := by
  induction u generalizing l with
  | zero =>
    have p := Dyad.pow_pos (3*w)
    exact ⟨l,c,out,fun x hx => by have := bnd _ hx;omega,Nat.le_refl _⟩
  | succ u ih =>
    by_cases hi : (2:Int)^(3*w)≤↑(u+1)
    · obtain ⟨m,cm,om,len,b⟩ := lower_all w T hw nd no1 fit classify _ hi c out budget bnd
      obtain ⟨r,cr,orr,fr,len'⟩ := ih cm om (by omega) (fun x hx => by have := b x hx;omega)
      exact ⟨r,cr,orr,fr,by omega⟩
    exact ⟨l,c,out,fun x hx => by have := bnd _ hx;omega,Nat.le_refl _⟩

theorem ceiling (l : List Int) : ∃ u : Nat, ∀ x∈l, x≤u := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨u,ok⟩ := ih
    exact ⟨a.toNat+u,List.forall_mem_cons.mpr ⟨by omega,fun x hx => by have := ok _ hx;omega⟩⟩

theorem bound (w n : Nat) (T : List Int) (hw : 3≤w) (nd : T.Nodup)
    (no1 : 1∉T) (fit : Fits w T) (budget : n≤T.length+2) (classify : Classification w) :
    (∃ l, Circuit l ∧ Outputs T l ∧ Fits (3*w) l ∧ l.length≤n) ↔
      ∃ l, Circuit l ∧ Outputs T l ∧ l.length≤n := by
  constructor
  · rintro ⟨l,c,out,_,len⟩
    exact ⟨l,c,out,len⟩
  rintro ⟨l,c,out,len⟩
  obtain ⟨u,b⟩ := ceiling l
  obtain ⟨m,cm,om,fm,lm⟩ := bounded w T hw nd no1 fit classify u c out (by omega) b
  exact ⟨m,cm,om,fm,by omega⟩

#print axioms lower_all
#print axioms bound
end Safe.Dual
