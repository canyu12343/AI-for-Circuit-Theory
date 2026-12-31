import BiDummy
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

open LP.Loose WordBits.ByCase
variable {n:Nat} {u:Int→Nat}

/-- The one added label has minimum zero-based index n+k-1 and
    the alternative shared position n+k, where k=n+12. -/
def raised (n:Nat) (x:Int) : Nat :=
  if x=(dummy n).z then n+(n+12) else position n x

theorem simple (n:Nat) (m:x∈pool) : raised n x=position n x:=by
  have ne:x≠(dummy n).z:=fun e=>no_high (dummy_high n) (e ▸ m)
  rw [raised,ite_eq_right ne]

theorem dummy_index (h:8≤n) : msb n (dummy n).z=n+(n+12):=by
  have a:=(dummy_high n)
  have lower:=high_msb (n:=n) (h:=(dummy n).z) (j:=n+12) (by omega) (by omega)
    (show (2:Int)^(n+12)≤(dummy n).z by rw [dummy];dsimp only;omega)
  have upper:(M n)*(dummy n).z<2^(n+(n+12)):=by
    have:=WordBits.up (show n≤n+12 by omega)
    change ((2:Int)^n-1)*(2^(n+12)+1)<_
    rw [Int.mul_add,Int.sub_mul,Int.one_mul,Int.mul_one,Int.pow_add (m:=n) (n:=n+12)]
    omega
  have:=cap_le upper (by omega)
  omega

theorem raised_valid (h:8≤n) :
    Realized n (raised n) (padCost (raised n)) (extra n):=by
  refine ⟨by rw [simple n List.mem_cons_self,position,WordBits.one (by omega)],?_,
    fun _ _=>cost_attained _ _⟩
  intro x _
  rw [raised]
  split
  · next e=>
    subst x
    exact Int.lt_of_lt_of_le (cap n _) (WordBits.up (by rw [dummy_index h];omega))
  exact msb_suffices _ _

theorem dummy_zero (h:8≤n) : padCost (raised n) (dummy n)=0:=by
  have atz:raised n (dummy n).z=n+(n+12):=by rw [raised,ite_eq_left rfl]
  have root:raised n 1=n-1:=by
    rw [simple n List.mem_cons_self,position,WordBits.one (by omega)]
  have x:raised n (dummy n).x=n-1:=root
  have y:raised n (dummy n).y=n-1:=root
  have op:(dummy n).op=.plus:=rfl
  have p:(dummy n).p=n+12:=rfl
  have r:(dummy n).r=0:=rfl
  rw [padCost,maxGain,padCarry,op,x,y,atz,p,r]
  simp only [reduceCtorEq,ite_false,or_false]
  split <;>split <;>omega

theorem raised_bill (h:8≤n) :
    total (padCost (raised n)) (extra n)=25*(n:Int)+59:=by
  have g:=(active_wide h).1.small
  have s:=g.feasible
  have p:=exact_labels s.1 labels25 (Nat.le_of_eq g.len)
  have all:=p.cons 1
  have agreement:lp25.map (padCost (raised n))=lp25.map (activeCharge n):=by
    apply List.map_congr_left
    intro c m
    obtain ⟨_,x,y,z,_⟩:=inputs s.1.1 s.2.2 m
    have x':=simple n (all.subset x)
    have y':=simple n (all.subset y)
    have z':=simple n (target (p.subset z))
    have eq:=same_minimum (all_clean s.1.1 s.2.1 s.2.2 _ m) h
    rw [←eq]
    simp only [padCost,padCarry,x',y',z']
  rw [extra,total_cons,dummy_zero h,Int.zero_add,total,agreement]
  exact g.bill

theorem padded_any (h:8≤n) :
    (∀l u f,Feasible26 l→l.length=26→Realized n u f l→
      min (25*(n:Int)+59) (26*(n:Int)+42)≤total f l) ∧
    (∃l u f,Feasible26 l ∧ l.length=26 ∧ Realized n u f l ∧
      total f l=min (25*(n:Int)+59) (26*(n:Int)+42)) ∧
    (∀l u f,Feasible26 l→l.length=26→Used l→Realized n u f l→Exact26 n f l) ∧
    Feasible26 lp26 ∧ lp26.length=26 ∧ Used lp26 ∧
      Realized n (position n) (activeCharge n) lp26 ∧
      total (activeCharge n) lp26=26*(n:Int)+42 ∧ Depth lp26 6:=by
  have m:=(active_wide h).1.middle
  have ok:Feasible26 lp26:=⟨m.feasible.1,m.feasible.2.2,Nat.le_of_eq m.len⟩
  have best:=minimal_realized m.feasible h
  refine ⟨fun _ _ _ s _ r=>(padded_wide h s r).budget,?_,
    fun _ _ _ s k t r=>(padded_wide h s r).used k t,
    ok,m.len,used26,best,m.bill,m.height⟩
  by_cases small:n≤17
  · exact ⟨lp26,_,_,ok,m.len,best,by rw [m.bill];omega⟩
  have q:=extra_ok n
  exact ⟨extra n,_,_,q.1,q.2,raised_valid h,by rw [raised_bill h];omega⟩

#print axioms padded_any
end LP.Wide
