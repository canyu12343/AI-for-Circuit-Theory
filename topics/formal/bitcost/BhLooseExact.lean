import BhLoosePad

namespace LP.Loose
open WordBits WordBits.Lowpass WordBits.ByCase
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

variable {q:Bool} {n:Nat} {f:Cell→Int} {l:Net} {c:Cell} {a:Int→Nat} {H:List Nat} {x:Int}

/-- C4.24--27 and C4.30--31 for a single active cell with exact right shift.
    The MSB map a is shared across every use of each label. -/
structure Limits (a:Int→Nat) (c:Cell) (g ψ:Nat) : Prop where
  z:g≤a c.z
  right:c.op=.minusR→g=0
  overlap:c.p≤a c.y→g≤c.p
  left:c.op=.minusL→g≤c.p
  bit:ψ≤1
  lhs:ψ=1→a c.x+c.p+1≤a c.z+c.r
  rhs:ψ=1→a c.y+1≤a c.z+c.r

def Priced (a:Int→Nat) (f:Cell→Int) (c:Cell) :=
  ∃g ψ:Nat,Limits a c g ψ ∧ f c=(a c.z:Int)+1+c.r-g-ψ

/-- The minimum-index inequalities use exact integer products. -/
def Realized (n:Nat) (a:Int→Nat) (f:Cell→Int) (l:Net) :=
  a 1=n-1 ∧ (∀x∈1::labels l,M n*x<2^(a x+1)) ∧ ∀c∈l,Priced a f c

theorem cost_lower (p:Priced a f c) : padCost a c≤f c:=by
  obtain ⟨g,ψ,d,e⟩:=p
  have fst:g≤maxGain c (a c.y) (a c.z):=by
    rw [maxGain];split
    · next r=>exact Nat.le_of_eq (d.right r)
    split
    · next w=>
      have m:=w.elim d.overlap d.left
      have:=d.z
      omega
    exact d.z
  have bit:(ψ:Int)≤padCarry a c:=by
    have h:=d.bit
    rw [padCarry]
    split
    · omega
    next k=>
      have r:ψ≠1:=by
        intro u
        have:=d.lhs u;have:=d.rhs u
        omega
      omega
  rw [padCost,e];omega

theorem cost_attained (a:Int→Nat) (c:Cell) : Priced a (padCost a) c:=by
  let ψ:=if a c.x+c.p<a c.z+c.r ∧ a c.y<a c.z+c.r then 1 else 0
  refine ⟨maxGain c (a c.y) (a c.z),ψ,⟨gain_cap _ _,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro e;rw [maxGain,ite_eq_left e]
  · intro e;rw [maxGain];split <;> first | omega | rw [ite_eq_left (Or.inl e)];omega
  · intro e;rw [maxGain];split <;> first | omega | rw [ite_eq_left (Or.inr e)];omega
  · unfold ψ;split <;>omega
  · unfold ψ;split <;>intro <;>omega
  · unfold ψ;split <;>intro <;>omega
  rw [padCost,padCarry];unfold ψ;split <;>omega

theorem msb_le (h:8≤n) (g:Good 11 x) (e:M n*x<2^(a x+1)) : position n x≤a x:=by
  have p:=Int.mul_pos (show 0<M n by have:=large (show 2≤n by omega);omega) (show 0<x by have:=g.1;omega)
  have k:((M n*x).toNat).log2<a x+1:=by
    apply (Nat.log2_lt (by omega)).mpr
    have cast:((2^(a x+1):Nat):Int)=2^(a x+1):=by simp
    omega
  rw [position,msb];omega

theorem msb_suffices (n:Nat) (x:Int) : M n*x<2^(position n x+1):=by
  have g:=(Nat.lt_log2_self (n:=(M n*x).toNat))
  rw [position,msb,Nat.add_sub_cancel]
  have cast:((2^(((M n*x).toNat).log2+1):Nat):Int)=2^(((M n*x).toNat).log2+1):=by simp
  omega

def extendIndex (n:Nat) (a:Int→Nat) (z:Int) := max (position n z) (a z)

theorem Realized.outcome (s:Feasible l) (h:8≤n) (r:Realized n a f l) :
    Outcome n f l:=by
  have up:Raised n (extendIndex n a):=fun _ _=>Nat.le_max_left _ _
  have stay {x:Int} (m:x∈1::labels l) : extendIndex n a x=a x:=by
    have t:=msb_le h (s.1.1.rooted (by decide) s.2.1 m) (r.2.1 _ m)
    exact Nat.max_eq_right t
  apply padded_network s h up
  intro c m
  obtain ⟨_,x,y,z,_⟩:=inputs s.1.1 s.2.2 m
  have eq:padCost (extendIndex n a) c=padCost a c:=by
    simp only [padCost,padCarry,stay x,stay y,stay (List.mem_cons_of_mem 1 z)]
  rw [eq]
  exact cost_lower (r.2.2 _ m)

theorem same_minimum (s:Clean c) (h:8≤n) :
    padCost (position n) c=activeCharge n c:=by
  have x:=scaled s.left h
  have y:=scaled s.right h
  have z:=scaled s.out h
  rw [padCost,activeCharge,padCarry,carry]
  have e:(msb n c.x-1+c.p<msb n c.z-1+c.r ∧ msb n c.y-1<msb n c.z-1+c.r)↔
    (msb n c.x+c.p<msb n c.z+c.r ∧ msb n c.y<msb n c.z+c.r):=by omega
  simp only [position,e]

theorem minimal_realized (s:Feasible l) (h:8≤n) :
    Realized n (position n) (activeCharge n) l:=by
  refine ⟨by rw [position,WordBits.one (by omega)],fun _ _=>msb_suffices _ _,?_⟩
  intro c m
  obtain ⟨g,ψ,u,e⟩:=cost_attained (position n) c
  have t:=same_minimum (all_clean s.1.1 s.2.1 s.2.2 _ m) h
  exact ⟨g,ψ,u,t.symm.trans e⟩

/-- The lower bound covers arbitrary raised indices at used labels.
    The attaining choices of the shared indices are pointwise minimal. -/
theorem active_frontier (h:8≤n) :
    (∀l a f,Feasible l→Realized n a f l→Outcome n f l) ∧
    (∀l a f d,Feasible l→Realized n a f l→total f l=optimum n→Staged l d→leastDepth n≤d) ∧
    Feasible (choice n) ∧ Realized n (position n) (activeCharge n) (choice n) ∧
    total (activeCharge n) (choice n)=optimum n ∧ Depth (choice n) (leastDepth n):=by
  obtain ⟨s,e,d⟩:=(active_minimum h).winner
  exact ⟨fun _ _ _ p w=>w.outcome p h,
    fun _ _ _ _ p w e t=>(w.outcome p h).depth e t,s,minimal_realized s h,e,d⟩

theorem shifted_outcome (s:Feasible l) (h:8≤n) (g:AddRight n n f) : Outcome n f l:=by
  have p:=manuscript_policy h (show (n:Int)≤n by omega) (by omega) g
  refine relaxed s (q:=true) ⟨by omega,by intro e;contradiction,?_,?_,?_,?_⟩
  · intro c m d
    exact Int.le_trans p.nonneg (p.dropped_cost c (all_clean s.1.1 s.2.1 s.2.2 _ m) d)
  · intro hi c m d
    exact Int.le_trans (p.expensive hi) (p.dropped_cost c (all_clean s.1.1 s.2.1 s.2.2 _ m) d)
  · intro c m d
    exact p.ordinary c (all_clean s.1.1 s.2.1 s.2.2 _ m) d
  intro _ _ _ _ c m
  obtain ⟨z,t⟩:=trim_iff.mp m
  rw [←floor_value]
  exact p.ordinary c (all_clean s.1.1 s.2.1 s.2.2 _ z) t

theorem shifted_depth (h:8≤n) (g:AddRight n n f) :
    (∀l d,Feasible l→total f l=optimum n→Staged l d→leastDepth n≤d) ∧
    Feasible (choice n) ∧ total f (choice n)=optimum n ∧ Depth (choice n) (leastDepth n):=by
  exact ⟨fun _ _ s e d=>(shifted_outcome s h g).depth e d,(shifted h g).winner⟩

#print axioms active_frontier
#print axioms shifted_depth
#print axioms shifted_outcome
end LP.Loose
