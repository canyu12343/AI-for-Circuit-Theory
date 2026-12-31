import SevenGraphBypass
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}

variable {basis:List Int} {forced:List Event}

def Prior (T:List Int) (r:Int→Nat) (x y:Int) := x∈T ∧ r x<r y

def Uses (T L:List Int) (r:Int→Nat) (H J x y:Int) :=
  x∈T ∧ y∈T ∧ r x<r y ∧ r J<r y ∧ Gate x y J ∧ ¬Must L r H y

structure Aligned (T L:List Int) (r:Int→Nat) (H J:Int)
    (basis:List Int) (forced:List Event) : Prop where
  start : ∀x∈basis,x∈T ∧ r x<r J
  fixed : ∀e∈forced,e.2∈T ∧ r J<r e.2 ∧ ∀x∈e.1,x∈T ∧ r x<r e.2
  diff : (forced.map Prod.snd).Nodup
  exactly : ∀y∈T,Must L r H y ↔ y∈forced.map Prod.snd

theorem Aligned.history (plan:Aligned T L r H J basis forced) :
    History J T basis forced (Prior T r) (Uses T L r H J) := by
  refine ⟨fun _ h=>Nat.lt_irrefl _ h.2,
    fun _ _ _ p q=>⟨p.1,Nat.lt_trans p.2 q.2⟩,
    fun _ m=>(plan.start _ m).1,?_,?_,plan.diff,?_⟩
  · intro x m y g
    obtain ⟨p,t⟩:=plan.start _ m
    refine ⟨p,Nat.lt_trans t ?_⟩
    rcases g with h|⟨_,_,_,_,ly,_⟩
    · obtain ⟨e,me,eq⟩:=List.mem_map.mp h
      exact eq ▸ (plan.fixed _ me).2.1
    exact ly
  · intro e m
    obtain ⟨p,_,a⟩:=plan.fixed _ m
    exact ⟨p,fun _ h=>⟨(a _ h).1,a _ h⟩⟩
  rintro x y ⟨mx,my,px,_,g,no⟩
  exact ⟨mx,my,⟨mx,px⟩,g,fun h=>no ((plan.exactly _ my).mpr h)⟩

theorem Frame.pair (f:Frame M J H T L r) (alt:¬Must L r H J) :
    ∃x y,Gate x y J ∧ ∀v∈[x,y],v∈T ∧ r v<r J := by
  have nj : J≠1 := by have:=f.big;have:=f.middle;omega
  obtain ⟨x,mx,y,my,px,py,g,nx,ny⟩:=alternative f.second nj alt
  have ax := (f.cover _ mx nx).resolve_right (fun e=>by rw [e] at px;omega)
  have ay := (f.cover _ my ny).resolve_right (fun e=>by rw [e] at py;omega)
  exact ⟨x,y,g,List.forall_mem_cons.mpr ⟨⟨ax,px⟩,List.forall_mem_cons.mpr ⟨⟨ay,py⟩,by simp⟩⟩⟩

theorem Frame.event (f:Frame M J H T L r) (plan:Aligned T L r H J basis forced)
    (m:y∈T) (ne:y≠1) :
    Goal forced (Uses T L r H J) y ∨
      ∃a∈T,∃b∈T,r a<r y ∧ r b<r y ∧ Gate a b y := by
  by_cases must:Must L r H y
  · exact .inl (.inl ((plan.exactly _ m).mp must))
  obtain ⟨a,ma,b,mb,pa,pb,g,na,nb⟩ := alternative (f.included m) ne must
  rcases f.cover _ ma na with ha|ea <;> rcases f.cover _ mb nb with hb|eb
  · exact .inr ⟨a,ha,b,hb,pa,pb,g⟩
  · subst b;exact .inl (.inr ⟨a,ha,m,pa,pb,Safe.Dyad.gate_rot g.swap,must⟩)
  · subst a;exact .inl (.inr ⟨b,hb,m,pb,pa,Safe.Dyad.gate_rot g,must⟩)
  subst a;subst b
  obtain ⟨p,k,o⟩:=f.target _ m
  exact (twice_impossible p o (Int.lt_of_lt_of_le k f.middle) f.near.2.2 g).elim

theorem Frame.restore (f:Frame M J H T L r) (plan:Aligned T L r H J basis forced)
    (repair:Rebuild H T basis forced (Prior T r) (Uses T L r H J)) : Solved T H := by
  obtain ⟨u,v,su,sv,program⟩:=repair
  refine ⟨u,v,su,sv,?_⟩
  intro known root closed
  refine by_time (r:=r) (P:=known) ?_
  intro y my ih
  by_cases eq:y=1
  · rwa [eq]
  rcases f.event plan my eq with g|⟨a,ma,b,mb,pa,pb,edge⟩
  · have pre : ∀x,Prior T r x y→known x:=fun _ h=>ih _ h.1 h.2
    have start : ∀x∈basis,known x:=fun _ m=>pre _ (plan.history.start_prior _ m _ g)
    exact program known root start closed y g pre
  exact closed _ _ _ (ih _ ma pa) (ih _ mb pb) (.inl my) edge

#print axioms Aligned.history
#print axioms Frame.restore
end Safe.Seven.Graph
