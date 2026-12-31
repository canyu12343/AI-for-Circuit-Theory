import SevenGraphClosure
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}

def Solved (T:List Int) (H:Int) :=
  ∃u v, Small H u ∧ Small H v ∧
    ∀known:Int→Prop, known 1→Closed T u v known→∀x∈T,known x

/-- The two non-targets H and J are both actual labels. T includes the root. -/
structure Frame (M J H:Int) (T L:List Int) (r:Int→Nat) : Prop extends Top L r H where
  big : 8≤M
  middle : M≤J
  above : J<H
  second : J∈L
  target : ∀x∈T,Small M x
  origin : 1∈T
  included : T⊆L
  cover : ∀x∈L,x≠H→x∈T ∨ x=J

theorem Frame.near (f:Frame M J H T L r) : Small H J :=
  f.low _ f.second (Int.ne_of_lt f.above)

theorem Frame.small (f:Frame M J H T L r) (m:x∈T) : Small H x :=
  ⟨(f.target _ m).1,Int.lt_trans (f.target _ m).2.1
    (Int.lt_of_le_of_lt f.middle f.above),(f.target _ m).2.2⟩

theorem Frame.notJ (f:Frame M J H T L r) (m:x∈T) : x≠J := by
  have:=(f.target _ m).2.1;have:=f.middle;omega

theorem Frame.notH (f:Frame M J H T L r) (m:x∈T) : x≠H :=
  Int.ne_of_lt (f.small m).2.1

theorem Frame.anchor (f:Frame M J H T L r) (m:x∈L) (s:Small M x) : x∈T := by
  have:=s.2.1;have:=f.middle;have:=f.above
  exact (f.cover _ m (by omega)).resolve_right (by omega)

theorem Frame.allowed (f:Frame M J H T L r) (m:x∈L) (n:x≠H) : Allowed M J x :=
  (f.cover _ m n).imp_left (f.target _)

theorem Top.second {w:Nat} (o:Top L r H) (base:M=2^w) (big:8≤M) (sq:M*M≤H)
    (m:Must L r H y) : ∃J∈L,M≤J ∧ J<H := by
  apply Classical.byContradiction
  intro none
  have sm {v:Int} (mem:v∈L) (ne:v≠H) : Small M v := by
    obtain ⟨p,t,u⟩ := o.low _ mem ne
    exact ⟨p,Int.lt_of_not_ge (fun k=>none ⟨_,mem,k,t⟩),u⟩
  obtain ⟨a,ma,b,mb,pa,pb,g⟩ := o.source
  obtain ⟨x,mx,ph,_,nx,k⟩ := o.side m
  have na : a≠H := fun e=>by rw [e] at pa;omega
  have nb : b≠H := fun e=>by rw [e] at pb;omega
  rcases anchor_unique base big sq (sm ma na) (sm mb nb) (sm mx nx)
      (sm m.1 (o.ne m)) g (Safe.Dyad.gate_rot k) with ⟨_,e⟩|⟨e,_⟩
  · rw [e] at pb;omega
  rw [e] at pa;omega

theorem frame {w:Nat} (o:Top (1::l) r H) (base:M=2^w) (big:8≤M) (sq:M*M≤H)
    (m:Must (1::l) r H y) (nd:T.Nodup) (no1:1∉T) (fit:∀x∈T,x<M)
    (out:Outputs T l) (budget:l.length≤T.length+2) :
    ∃J, Frame M J H (1::T) (1::l) r ∧ T.length+2≤l.length := by
  obtain ⟨J,mj,lo,hi⟩ := o.second base big sq m
  have mh : H∈l := (List.mem_cons.mp o.hit).resolve_left (by omega)
  have mj' : J∈l := (List.mem_cons.mp mj).resolve_left (by omega)
  have h := outside fit mh (by omega)
  have j := outside fit mj' lo
  have count:=count_extra nd no1 out
  have nd' : [H,J].Nodup := by simp;omega
  have le : 2≤(Extra T l).length :=
    nd'.length_le_of_subset (List.cons_subset.mpr ⟨h,List.cons_subset.mpr ⟨j,by simp⟩⟩)
  have sub : 1::T⊆1::l := List.cons_subset.mpr ⟨o.root,out⟩
  refine ⟨J,⟨o,big,lo,hi,mj,?_,List.mem_cons_self,sub,?_⟩,by omega⟩
  · intro x hx
    have low : x<M := (List.mem_cons.mp hx).elim (fun e=>by omega) (fit x)
    have g := o.low _ (sub hx) (by omega)
    exact ⟨g.1,low,g.2.2⟩
  intro x mx nx
  by_cases mem:x∈1::T
  · exact .inl mem
  have ne : x≠1 ∧ x∉T := by simpa using mem
  have ex : x∈Extra T l :=
    List.mem_filter.mpr ⟨(List.mem_cons.mp mx).resolve_left ne.1,by simp [ne.2]⟩
  exact .inr (only_two (by omega) h j ex (by omega) nx)

theorem single (f:Frame M J H T L r) (m:Must L r H y)
    (alone:∀z, Must L r H z→z=y) : Solved T H := by
  obtain ⟨a,ma,b,mb,pa,pb,g⟩:=f.source
  obtain ⟨x,mx,ph,px,nx,k⟩:=f.side m
  have na : a≠H := fun e=>by rw [e] at pa;omega
  have nb : b≠H := fun e=>by rw [e] at pb;omega
  have ne : ¬ Same a b x y := by
    rintro (⟨_,e⟩|⟨e,_⟩)
    · rw [e] at pb;omega
    rw [e] at pa;omega
  obtain ⟨u,su,choice⟩ := reroute (f.low _ ma na) (f.low _ mb nb) (f.low _ mx nx)
    (f.low _ m.1 (f.ne m)) g k ne
  refine ⟨u,J,su,f.near,?_⟩
  intro known root closed
  have all : ∀z∈L,z≠H→known z := by
    refine by_time (r:=r) (P:=fun z=>z≠H→known z) ?_
    intro z mz ih nz
    have az : z∈T ∨ z=u ∨ z=J := (f.cover _ mz nz).imp_right (.inr ·)
    by_cases zy:z=y
    · subst z
      have ka:=ih a ma (by omega) na
      have kb:=ih b mb (by omega) nb
      have kx:=ih x mx px nx
      rcases choice with ⟨g1,g2⟩|⟨g1,g2⟩
      · exact closed _ _ _ (closed _ _ _ ka kx (.inr (.inl rfl)) g1) kb az g2
      exact closed _ _ _ (closed _ _ _ kb kx (.inr (.inl rfl)) g1) ka az g2
    by_cases eq:z=1
    · rwa [eq]
    obtain ⟨p,mp,q,mq,pp,pq,edge,np,nq⟩:=alternative mz eq (fun h=>zy (alone _ h))
    exact closed _ _ _ (ih _ mp pp np) (ih _ mq pq nq) az edge
  exact fun v mv=>all v (f.included mv) (f.notH mv)

#print axioms frame
#print axioms single
end Safe.Seven.Graph
