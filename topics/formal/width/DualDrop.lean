import DualPair

/- Removing one large value. A budget credit is kept until the first use.
If that credit was spent, two distinct incident pairs are present in the
processed prefix. A new use would exhibit a third pair because its newly
created output does not occur in the prefix. -/
namespace Safe.Dual
open Gap
variable {M J H a b c t : Int} {l m : List Int}

def Clean (l : List Int) := l.Nodup ∧ 1∉l

theorem Clean.tail (nd : Clean (t::l)) : Clean l :=
  ⟨(List.nodup_cons.mp nd.1).2,fun h => nd.2 (List.mem_cons_of_mem _ h)⟩

theorem Clean.fresh (nd : Clean (t::l)) : t∉1::l := by
  intro h
  rcases List.mem_cons.mp h with e|rest
  · exact nd.2 (List.mem_cons.mpr (.inl e.symm))
  exact (List.nodup_cons.mp nd.1).1 rest

theorem through {a : Int} (t : Int) (ha : a∈1::l) : a∈1::t::l := by
  rcases List.mem_cons.mp ha with e|h
  · exact List.mem_cons.mpr (.inl e)
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem prune (c : Circuit l) :
    ∃ m, Circuit m ∧ Clean m ∧ m⊆l ∧ l.length≥m.length ∧ Outputs l m := by
  induction c with
  | root => exact ⟨[],.root,by simp [Clean],List.Subset.refl _,Nat.le_refl _,by simp [Outputs]⟩
  | @push a b t l _ ha hb g p o ih =>
    obtain ⟨m,cm,nd,sub,len,out⟩ := ih
    by_cases old : t∈1::m
    · exact ⟨m,cm,nd,List.subset_cons_of_subset _ sub,
        by rw [List.length_cons];omega,List.forall_mem_cons.mpr ⟨old,out⟩⟩
    have mem (v : Int) (hv : v∈1::l) : v∈1::m := by
      rcases List.mem_cons.mp hv with e|h
      · rw [e];exact List.mem_cons_self
      exact out _ h
    have nx : t∉m := fun h => old (List.mem_cons_of_mem _ h)
    have one : 1∉t::m := by
      intro h
      rcases List.mem_cons.mp h with e|rest
      · exact old (List.mem_cons.mpr (.inl e.symm))
      exact nd.2 rest
    exact ⟨t::m,.push cm (mem _ ha) (mem _ hb) g p o,
      ⟨List.nodup_cons.mpr ⟨nx,nd.1⟩,one⟩,
      List.cons_subset.mpr ⟨List.mem_cons_self,List.subset_cons_of_subset _ sub⟩,
      by simp only [List.length_cons];omega,
      List.forall_mem_cons.mpr ⟨by simp,fun _ h => through _ (out _ h)⟩⟩

def Domain (M J H : Int) (l : List Int) :=
  ∀ x∈1::l, x≠H → Small H x ∧ Allowed M J x

theorem Domain.tail (d : Domain M J H (t::l)) : Domain M J H l :=
  fun x hx => d x (through _ hx)

def PairSeen (H : Int) (l : List Int) (a b : Int) :=
  a∈1::l ∧ b∈1::l ∧ a≠H ∧ b≠H ∧ Gate a b H

def Two (H : Int) (l : List Int) :=
  ∃ a b c d, PairSeen H l a b ∧ PairSeen H l c d ∧ ¬Same a b c d

theorem PairSeen.push (t : Int) (s : PairSeen H l a b) : PairSeen H (t::l) a b :=
  ⟨through t s.1,through t s.2.1,s.2.2⟩

theorem Two.push (t : Int) (f : Two H l) : Two H (t::l) := by
  obtain ⟨a,b,c,d,p,q,ne⟩ := f
  exact ⟨a,b,c,d,p.push t,q.push t,ne⟩

theorem new_pair (fresh : t∉1::l) (ma : a∈1::l) (mb : b∈1::l) : ¬Same a b c t := by
  rintro (⟨_,e⟩|⟨e,_⟩)
  · exact fresh (e ▸ mb)
  · exact fresh (e ▸ ma)

theorem Three.of_next (d : Domain M J H (t::l)) (two : Two H l)
    (fresh : t∉1::l) (mc : c∈1::l) (nc : c≠H) (nt : t≠H) (f : Gate H c t) :
    Three M J H := by
  obtain ⟨a,b,u,v,⟨ma,mb,na,nb,g⟩,⟨mu,mv,nu,nv,h⟩,ne⟩ := two
  exact ⟨a,b,u,v,c,t,(d.tail _ ma na).2,(d.tail _ mb nb).2,(d.tail _ mu nu).2,
    (d.tail _ mv nv).2,(d.tail _ mc nc).2,(d _ (by simp) nt).2,
    g,h,(rev f).swap,ne,new_pair fresh ma mb,new_pair fresh mu mv⟩

structure Removed (H : Int) (l m : List Int) : Prop where
  circuit : Circuit m
  low : ∀ v∈m, v<H
  retain : ∀ v∈1::l, v≠H → v∈1::m
  length : m.length≤l.length
  spent : H∈l → m.length=l.length → Two H l

theorem back {v : Int} (hv : v∈1::t::l) (ne : v≠t) : v∈1::l := by
  rcases List.mem_cons.mp hv with e|tail
  · exact List.mem_cons.mpr (.inl e)
  exact List.mem_cons_of_mem _ ((List.mem_cons.mp tail).resolve_left ne)

theorem Removed.simple (r : Removed H l m) (nt : t≠H) (st : Small H t)
    (ma : a∈1::l) (mb : b∈1::l) (na : a≠H) (nb : b≠H) (g : Gate a b t) :
    Removed H (t::l) (t::m) := by
  refine ⟨.push r.circuit (r.retain _ ma na) (r.retain _ mb nb) g st.1 st.2.2,
    List.forall_mem_cons.mpr ⟨st.2.1,r.low⟩,?_,by simpa using r.length,?_⟩
  · intro v hv ne
    by_cases eq : v=t
    · simp [eq]
    exact through _ (r.retain _ (back hv eq) ne)
  intro hit same
  have old := (List.mem_cons.mp hit).resolve_left (Ne.symm nt)
  exact (r.spent old (by simpa using same)).push t

theorem use_two (cm : Circuit m) (ma : a∈1::m) (mb : b∈1::m) (mc : c∈1::m)
    (sa : Small H a) (sb : Small H b) (sc : Small H c) (st : Small H t)
    (g : Gate a b H) (f : Gate H c t) (ne : ¬Same a b c t) :
    ∃ y, y<H ∧ Circuit (t::y::m) := by
  obtain ⟨y,sy,⟨ac,yb⟩|⟨bc,ya⟩⟩ := reroute sa sb sc st g f ne
  · have cy := Circuit.push cm ma mc ac sy.1 sy.2.2
    exact ⟨y,sy.2.1,.push cy (by simp) (through _ mb) yb st.1 st.2.2⟩
  have cy := Circuit.push cm mb mc bc sy.1 sy.2.2
  exact ⟨y,sy.2.1,.push cy (by simp) (through _ ma) ya st.1 st.2.2⟩

theorem Removed.next (r : Removed H l m) (h1 : 1<H) (cl : Circuit l)
    (fresh : t∉1::l) (d : Domain M J H (t::l)) (few : ¬Three M J H)
    (mh : H∈1::l) (mc : c∈1::l) (nt : t≠H) (f : Gate H c t) :
    ∃ n, Removed H (t::l) n := by
  have hit : H∈l := (List.mem_cons.mp mh).resolve_left (by omega)
  have st := (d t (by simp) nt).1
  have nc : c≠H := by
    intro e
    rw [e] at f
    exact twice_impossible st.1 st.2.2 st.2.1 (cl.good H hit).2 f
  obtain ⟨a,ma,b,mb,na,nb,g⟩ := cl.source (by omega : H≠1) hit
  have diff : ¬Same a b c t := new_pair fresh ma mb
  have short : m.length<l.length := by
    have eq : m.length≠l.length := fun eq =>
      few (Three.of_next d (r.spent hit eq) fresh mc nc nt f)
    have := r.length
    omega
  obtain ⟨y,ylow,cn⟩ := use_two r.circuit (r.retain _ ma na) (r.retain _ mb nb)
    (r.retain _ mc nc) (d.tail _ ma na).1 (d.tail _ mb nb).1 (d.tail _ mc nc).1 st g f diff
  refine ⟨t::y::m,cn,List.forall_mem_cons.mpr ⟨st.2.1,
    List.forall_mem_cons.mpr ⟨ylow,r.low⟩⟩,?_,by simp only [List.length_cons];omega,?_⟩
  · intro v hv nv
    by_cases eq : v=t
    · simp [eq]
    exact through _ (through _ (r.retain _ (back hv eq) nv))
  exact fun _ _ => ⟨a,b,c,t,⟨through _ ma,through _ mb,na,nb,g⟩,
    ⟨through _ mc,by simp,nc,nt,(rev f).swap⟩,diff⟩

theorem drop (cl : Circuit l) (nd : Clean l) (h1 : 1<H) (d : Domain M J H l)
    (few : ¬Three M J H) : ∃ m, Removed H l m := by
  induction cl with
  | root =>
    exact ⟨[],.root,by simp,fun _ h _ => h,Nat.le_refl _,by simp⟩
  | @push a b t l cl ma mb g _ _ ih =>
    by_cases equal : t=H
    · subst t
      have miss : H∉l := (List.nodup_cons.mp nd.1).1
      refine ⟨l,cl,?_,?_,by simp,by simp⟩
      · intro x hx
        exact (d.tail _ (List.mem_cons_of_mem _ hx) (fun e => miss (e ▸ hx))).1.2.1
      intro x hx ne
      exact back hx ne
    obtain ⟨m,r⟩ := ih nd.tail d.tail
    by_cases ah : a=H
    · subst a
      exact r.next h1 cl nd.fresh d few ma mb equal g
    by_cases bh : b=H
    · subst b
      exact r.next h1 cl nd.fresh d few mb ma equal g.swap
    exact ⟨_,r.simple equal (d _ (by simp) equal).1 ma mb ah bh g⟩

#print axioms drop
end Safe.Dual
