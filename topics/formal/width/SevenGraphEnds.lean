import SevenGraphSplit
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}

def Active (L:List Int) (r:Int→Nat) (H y:Int) := y=H ∨ Must L r H y

def Fired (L:List Int) (r:Int→Nat) (H a b y:Int) :=
  a∈L ∧ b∈L ∧ ((y=H ∧ r a<r H ∧ r b<r H) ∨
    (y=a ∧ r H<r a ∧ r b<r a) ∨ (y=b ∧ r H<r b ∧ r a<r b))

theorem Fired.flip (g:Fired L r H a b y) : Fired L r H b a y := by
  refine ⟨g.2.1,g.1,?_⟩
  have:=g.2.2
  omega

theorem Fired.of_same (g:Fired L r H a b y) (s:Same a b c d) : Fired L r H c d y := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  exact g.flip

theorem Fired.uniq (g:Fired L r H a b x) (h:Fired L r H a b y) : x=y := by
  have:=g.2.2;have:=h.2.2;omega

theorem Fired.times (g:Fired L r H a b y) : r H≤r y ∧ r a≤r y ∧ r b≤r y := by
  rcases g.2.2 with ⟨e,_,_⟩|⟨e,_,_⟩|⟨e,_,_⟩ <;> rw [e] <;> omega

theorem Frame.incidence (f:Frame M J H T L r) (act:Active L r H y) :
    ∃a b, Pair M J H a b ∧ Fired L r H a b y := by
  rcases act with eq|m
  · obtain ⟨p,mp,q,mq,pp,pq,g⟩:=f.source
    have np:p≠H:=fun e=>by rw [e] at pp;omega
    have nq:q≠H:=fun e=>by rw [e] at pq;omega
    exact ⟨_,_,⟨f.allowed mp np,f.allowed mq nq,g⟩,mp,mq,.inl ⟨eq,pp,pq⟩⟩
  obtain ⟨x,mx,ph,px,nx,g⟩:=f.side m
  exact ⟨x,y,⟨f.allowed mx nx,f.allowed m.1 (f.ne m),Safe.Dyad.gate_rot g⟩,
    mx,m.1,.inr (.inr ⟨rfl,ph,px⟩)⟩

def Shared (L:List Int) (r:Int→Nat) (H:Int) :=
  ∃x y,Must L r H x ∧ Must L r H y ∧ x≠y

theorem Frame.three (f:Frame M J H T L r) (shared:Shared L r H) : Three M J H := by
  obtain ⟨x,y,mx,my,ne⟩:=shared
  obtain ⟨a,b,p,i⟩:=f.incidence (.inl (rfl:H=H))
  obtain ⟨c,d,q,j⟩:=f.incidence (.inr mx)
  obtain ⟨e,h,k,t⟩:=f.incidence (.inr my)
  exact ⟨a,b,c,d,e,h,p.1,p.2.1,q.1,q.2.1,k.1,k.2.1,p.2.2,q.2.2,k.2.2,
    fun s=>f.ne mx (j.uniq (i.of_same s)),fun s=>f.ne my (t.uniq (i.of_same s)),
    fun s=>ne ((j.of_same s).uniq t)⟩

structure Ends (L:List Int) (r:Int→Nat) (H J a B C d x y z:Int) : Prop where
  ax : Fired L r H a B x
  cy : Fired L r H J C y
  dz : Fired L r H J d z
  xy : x≠y
  xz : x≠z
  yz : y≠z
  act : ∀w, Active L r H w ↔ w=x ∨ w=y ∨ w=z

theorem pick_three {A P Q R:Int→Prop} (cv:∀x,A x→P x ∨ Q x ∨ R x)
    (uq:∀x y, Q x→Q y→x=y) (ur:∀x y,R x→R y→x=y)
    (hx:A x) (hy:A y) (hz:A z) (xy:x≠y) (xz:x≠z) (yz:y≠z) : ∃v,A v ∧ P v := by
  apply Classical.byContradiction
  intro no
  have alt {u:Int} (h:A u) := (cv u h).resolve_left (fun p=>no ⟨_,h,p⟩)
  rcases alt hx with i|i <;> rcases alt hy with j|j <;> rcases alt hz with k|k <;>
    first | exact xy (uq _ _ i j) | exact xz (uq _ _ i k) | exact yz (uq _ _ j k)
          | exact xy (ur _ _ i j) | exact xz (ur _ _ i k) | exact yz (ur _ _ j k)

theorem Frame.ends (f:Frame M J H T L r) (shared:Shared L r H)
    (tab:Table M J H a B C d) : ∃x y z, Ends L r H J a B C d x y z := by
  let A:=Fired L r H a B
  let P:=Fired L r H J C
  let Q:=Fired L r H J d
  let V:=Active L r H
  have cv:∀u,V u→A u ∨ P u ∨ Q u := by
    intro u hu
    obtain ⟨l,h,p,t⟩:=f.incidence hu
    exact (tab l h p).imp t.of_same (Or.imp t.of_same t.of_same)
  have ua:∀x y,A x→A y→x=y:=fun _ _ g h=>Fired.uniq g h
  have up:∀x y,P x→P y→x=y:=fun _ _ g h=>Fired.uniq g h
  have uq:∀x y,Q x→Q y→x=y:=fun _ _ g h=>Fired.uniq g h
  obtain ⟨u,v,mu,mv,uv⟩:=shared
  have hu:V u:=.inr mu
  have hv:V v:=.inr mv
  have hh:V H:=.inl rfl
  have nu:=f.ne mu
  have nv:=f.ne mv
  obtain ⟨x,tx,ax⟩:=pick_three cv up uq hu hv hh uv nu nv
  have p:∀t,V t→P t ∨ Q t ∨ A t:=fun t h=>by have:=cv t h;grind
  have q:∀t,V t→Q t ∨ A t ∨ P t:=fun t h=>by have:=cv t h;grind
  obtain ⟨y,ty,py⟩:=pick_three p uq ua hu hv hh uv nu nv
  obtain ⟨z,tz,qz⟩:=pick_three q ua up hu hv hh uv nu nv
  have all:∀w,V w↔w=x ∨ w=y ∨ w=z := by
    intro w
    constructor
    · intro h;exact (cv w h).imp (fun h=>ua _ _ h ax)
        (Or.imp (fun h=>up _ _ h py) (fun h=>uq _ _ h qz))
    rintro (rfl|rfl|rfl) <;> assumption
  have := (all u).mp hu
  have := (all v).mp hv
  have := (all H).mp hh
  exact ⟨x,y,z,ax,py,qz,by omega,by omega,by omega,all⟩

#print axioms Frame.ends
end Safe.Seven.Graph
