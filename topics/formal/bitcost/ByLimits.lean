import BySelect
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {A B:Int} {f:Cell→Int}

/-- Witnesses satisfy ordinary word-level stages. Lower bounds allow
    repeated producers via the weaker earliest-availability criterion. -/
def Exact (a k w D:Nat) (f:Cell→Int) (A:Int) : Prop :=
  (∃l:Net,Solves l (targets a k) ∧ Fits l w ∧ Staged l D ∧ total f l=A) ∧
  ∀l:Net,Solves l (targets a k)→Fits l w→Timed l D→A≤total f l

def AtOne (a k w D:Nat) (f:Cell→Int) (A:Int) : Prop :=
  (∃l:Net,Solves l (targets a k) ∧ Fits l w ∧ Staged l D ∧
      (1::labels l).Nodup ∧ l.length=k+1 ∧ total f l=A) ∧
  ∀l:Net,Solves l (targets a k)→Fits l w→Staged l D→
    (1::labels l).Nodup→l.length=k+1→A≤total f l

theorem one_exact (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (h:Size k D H L) (p:AddRight n B f) :
    AtOne a k w D f (bundle w k H L B):=by
  have two:2≤n:=by omega
  have r:=build_blocks ha two hw (Nat.le_refl _) h
  refine ⟨⟨_,r.solves,r.fit,r.staged,r.clean v ha,r.len,blocks_cost ha two hw h p⟩,?_⟩
  intro l ok fit st nd len
  have:=one v ha hk hw hn ok fit nd len h st
  have u:=Column.sum_fee (n:=n) (f:=f) (B:=B) (l:=l) (fun c _=>p.1 c)
  rw [len,Int.natCast_succ] at u
  unfold bundle;omega

theorem short_price (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (p:AddRight n B f) : total f (short a k)=priceK a k B:=by
  rw [(fixed_price p a k).1,(prices (n:=n) v (by omega) hw (by omega) B).1]

theorem either_cost (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) (h:Size k D H L)
    (budget:need w H L≤B+w-5) :
    Exact a k w D f (min (priceK a k B) (bundle w k H L B)):=by
  have s:=(both v.large (Nat.le_of_eq hw.symm)).1
  have t:=one_exact v ha hk hw hn h p
  have sk:=short_price v ha hk hw hn p
  constructor
  · rcases Int.le_total (priceK a k B) (bundle w k H L B) with a₀|a₀
    · obtain ⟨r,e,g⟩:=(short_depth ha hk).1
      have b:Levels (short a k) r 1:=g
      exact ⟨_,s.1,s.2.1,⟨r,e,b.enlarge (by have:=h.depth;omega)⟩,by omega⟩
    obtain ⟨l,o,f',d,_,_,cost⟩:=t.1
    exact ⟨l,o,f',d,by omega⟩
  intro g ok fit st
  obtain ⟨l,o,f',d,nd,fee⟩:=select_clean (by omega) hn hb p ok fit st
  rcases Nat.lt_trichotomy l.length (k+1) with less|same|more
  · have:=total_perm (f:=f) (perm_short v o (by omega));omega
  · have:=t.2 l o f' d nd same;omega
  have sharp:=Column.multiple (f:=f) (B:=B) v (by omega) hw hn o f' nd
    (by omega) (fun c _=>p.1 c) (by omega)
  rw [Int.add_mul] at sharp
  unfold bundle
  rw [Int.add_mul,Int.one_mul]
  omega

theorem first_roots (cl:Legal l) (level:Levels l s 1) (m:c∈l) : c.x=1 ∧ c.y=1:=by
  have d:=(level c m)
  have only:∀x∈1::labels l,s x=0→x=1:=by
    intro x mem zero
    rcases List.mem_cons.mp mem with e|r
    · exact e
    obtain ⟨u,h,rfl⟩:=List.mem_map.mp r
    have:=(level u h).1
    omega
  obtain ⟨x,y,_⟩:=parents cl m
  exact ⟨only _ x (by omega),only _ y (by omega)⟩

theorem all_direct (v:Valid a k) (ok:Solves l (targets a k)) (st:Staged l 1) :
    short a k⊆l:=by
  obtain ⟨s,_,g⟩:=st
  have rule:∀x∈targets a k,∃i, x=M i ∧ direct i∈l:=by
    intro x m
    obtain ⟨i,b,rfl⟩:=v.band m
    obtain ⟨d,md,e⟩:=List.mem_map.mp (covered v ok m)
    obtain ⟨dx,dy⟩:=first_roots ok.1 g md
    have:=b.1;have:=v.large
    have ne:d.z≠d.x:=by
      intro f
      have:=M_eq1 (e.symm.trans (f.trans dx));omega
    have t:=forced (by omega) b (.inl dx) (.inl dy) ne (legal_gate ok.1 md) e
    exact ⟨i,rfl,t ▸ md⟩
  have support:∀r:Nat,targets a r⊆targets a k→short a r⊆l:=by
    intro r
    induction r with
    | zero=>intro _;exact List.nil_subset _
    | succ r ih=>
      intro incl d mem
      rcases List.mem_cons.mp mem with rfl|m
      · obtain ⟨i,e,t⟩:=rule _ (incl List.mem_cons_self)
        rw [M_inj e]
        exact t
      exact ih (fun _ t=>incl (List.mem_cons_of_mem _ t)) m
  exact support k (fun _ h=>h)

theorem short_nodup (a k:Nat) : (short a k).Nodup:=by
  apply nd_cells
  have eq:labels (short a k)=targets a k:=by
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [short,targets,show labels (direct (a+2*k)::short a k)=M (a+2*k)::labels (short a k) by rfl,ih]
  rw [eq];exact nodup _ _

theorem depth_one (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) : Exact a k w 1 f (priceK a k B):=by
  have sol:=(both v.large (Nat.le_of_eq hw.symm)).1
  have sk:=short_price v ha hk hw hn p
  refine ⟨⟨_,sol.1,sol.2.1,(short_depth ha hk).1,sk⟩,?_⟩
  intro g ok fit d
  obtain ⟨l,o,f',st,_,fee⟩:=select_clean (by omega) hn hb p ok fit d
  rw [←sk]
  refine Int.le_trans (sum_subset ?_ (all_direct v o st) (short_nodup a k)) fee
  intro c m
  exact Int.le_trans ((o.1.proper (by omega) hn f' m).tariff_nn hb) (p.1 c)

#print axioms one_exact
#print axioms either_cost
#print axioms depth_one
end WordBits.Frontier
