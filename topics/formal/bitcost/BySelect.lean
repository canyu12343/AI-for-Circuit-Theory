import ByBlocks
import ByBitCount
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {B:Int} {f:Cell→Int} {xs:List Int}

/-- A relaxation of cell-by-cell timing that also accepts repeated
    producers at different stages. For each non-root coefficient,
    only one producer has to meet its assigned availability time.
    Earliest availability in an actual schedule is such a witness. -/
def Availability (g:Net) (s:Int→Nat) (D:Nat) : Prop :=
  s 1=0 ∧ ∀z∈labels g,z≠1→∃c∈g,c.z=z ∧ max (s c.x) (s c.y)+1≤s z ∧ s z≤D

def Timed (g:Net) (D:Nat) : Prop := ∃s,Availability g s D

theorem timed (st:Staged g D) : Timed g D:=by
  obtain ⟨s,zero,t⟩:=st
  refine ⟨s,zero,?_⟩
  intro z m _
  obtain ⟨c,mem,rfl⟩:=List.mem_map.mp m
  exact ⟨c,mem,rfl,t c mem⟩

structure Selected (g:Net) (s:Int→Nat) (D:Nat) (l:Net) : Prop where
  legal:Legal l
  sub:l⊆g
  nd:(1::labels l).Nodup
  lv:Levels l s D

theorem Selected.include (p:Selected g s D l) (mc:c∈g) (ok:c.ok)
    (mx:c.x∈1::labels l) (my:c.y∈1::labels l)
    (lv:max (s c.x) (s c.y)+1≤s c.z ∧ s c.z≤D) :
    ∃t:Net,Selected g s D t ∧ 1::labels l⊆1::labels t ∧ c.z∈1::labels t:=by
  by_cases old:c.z∈1::labels l
  · exact ⟨l,p,fun _ h=>h,old⟩
  refine ⟨c::l,⟨.step p.legal mx my ok,?_,?_,?_⟩,?_,List.mem_cons_of_mem _ List.mem_cons_self⟩
  · intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact mc
    exact p.sub m
  · exact (List.Perm.swap _ _ _).nodup (List.nodup_cons.mpr ⟨old,p.nd⟩)
  · intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact lv
    exact p.lv _ m
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)

theorem legal_gate (old:Legal g) (m:c∈g) : c.ok:=by
  induction old with
  | base=>exact (List.not_mem_nil m).elim
  | step _ _ _ ok ih=>
    rcases List.mem_cons.mp m with rfl|m
    · exact ok
    exact ih m

theorem grow (old:Legal g) (reach:Availability g s D) (p:Selected g s D l)
    (m:z∈1::labels g) (cap:s z≤h) :
    ∃t:Net,Selected g s D t ∧ 1::labels l⊆1::labels t ∧ z∈1::labels t:=by
  induction h generalizing l z with
  | zero=>
    by_cases eq:z=1
    · exact ⟨l,p,fun _ h=>h,List.mem_cons.mpr (.inl eq)⟩
    obtain ⟨_,_,_,a,_⟩:=reach.2 z ((List.mem_cons.mp m).resolve_left eq) eq
    omega
  | succ h ih=>
    by_cases eq:z=1
    · exact ⟨l,p,fun _ h=>h,List.mem_cons.mpr (.inl eq)⟩
    obtain ⟨c,mc,rfl,lv,limit⟩:=reach.2 z ((List.mem_cons.mp m).resolve_left eq) eq
    obtain ⟨x,y,_⟩:=parents old mc
    obtain ⟨r,pr,sub1,x'⟩:=ih p x (by omega)
    obtain ⟨u,pu,sub2,y'⟩:=ih pr y (by omega)
    obtain ⟨t,pt,sub3,out⟩:=pu.include mc (legal_gate old mc) (sub2 x') y' ⟨lv,limit⟩
    exact ⟨t,pt,fun _ m=>sub3 (sub2 (sub1 m)),out⟩

theorem supply (old:Legal g) (reach:Availability g s D) (need:xs⊆1::labels g) :
    ∃t:Net,Selected g s D t ∧ xs⊆1::labels t:=by
  induction xs with
  | nil=>exact ⟨[],⟨.base,List.nil_subset _,by simp [labels],by intro _ h;cases h⟩,List.nil_subset _⟩
  | cons z xs ih=>
    obtain ⟨l,p,sub⟩:=ih (fun _ h=>need (List.mem_cons_of_mem _ h))
    obtain ⟨t,pt,up,m⟩:=grow old reach p (need List.mem_cons_self) (Nat.le_refl _)
    refine ⟨t,pt,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · exact m
    exact up (sub h)

theorem select_clean (two:2≤n) (hn:w≤n) (hb:(w:Int)≤B) (p:AddRight n B f)
    (ok:Solves g xs) (fit:Fits g w) (d:Timed g D) :
    ∃t:Net,Solves t xs ∧ Fits t w ∧ Staged t D ∧ (1::labels t).Nodup ∧ total f t≤total f g:=by
  obtain ⟨s,reach⟩:=d
  obtain ⟨t,pt,cover⟩:=supply ok.1 reach ok.2
  refine ⟨t,⟨pt.legal,cover⟩,fun c m=>fit c (pt.sub m),
    ⟨s,reach.1,pt.lv⟩,pt.nd,?_⟩
  refine sum_subset ?_ pt.sub (nd_cells (List.nodup_cons.mp pt.nd).2)
  intro c m
  exact Int.le_trans ((ok.1.proper two hn fit m).tariff_nn hb) (p.1 c)

#print axioms select_clean
end WordBits.Frontier
