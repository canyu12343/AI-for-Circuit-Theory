import BzPairRows
namespace WordBits.Lowpass
open WordBits.ByCase
set_option maxHeartbeats 2300000
set_option maxRecDepth 4000
variable {n:Nat} {B:Int} {f:Cell→Int} {l:Net}

def lay27 (z:Int) : Nat :=
  if z=101 ∨ z=61 ∨ z=613 ∨ z=93 then eta27 z+1 else eta27 z

theorem chain27 : chain lay27 6 lp27=true:=by decide +kernel
theorem makes27 : makes paired lp27=true:=by decide +kernel
theorem offset27 : total offset lp27=33:=by decide +kernel

theorem witness27 (hn:5≤n) (cost:AddRight n B f) :
    Solves lp27 paired ∧ Fits lp27 11 ∧ Staged lp27 6 ∧
    (∀c∈lp27,c.r=0) ∧ lp27.length=27 ∧ total f lp27=27*B+33:=by
  have h:=verified hn cost chain27
  refine ⟨built_solves h makes27,h.fits,⟨_,by decide,h.layers⟩,h.left,rfl,?_⟩
  rw [h.value,offset27]
  rfl


theorem minimum_with_both (hn:5≤n) (cost:AddRight n B f) :
    OptimumAt paired 27 lp27 f (27*B+33) 6:=by
  have low:∀l:Net,Solves l paired→l.length≤27→
      Result paired 7 l f (27*B+33) 6:=by
    intro t o len
    have res:=lower q27 cuts27 o labels27 len active27 widths27 all27 hn cost
      (v:=7) (by decide) (by decide)
    rw [lower27] at res
    exact res
  obtain ⟨o,fit,stage,_,len,val⟩:=witness27 hn cost
  have exactD:Depth lp27 6:=⟨stage,((low lp27 o (Nat.le_of_eq len)).2.2.2 val).2⟩
  refine ⟨o,fit,len,val,exactD,?_⟩
  intro t o len
  have r:=low t o len
  exact ⟨r.1,r.2.1,r.2.2.2⟩

theorem filter27 (hn:5≤n) (cost:AddRight n B f) :
    Solves lp27 filter15 ∧ Fits lp27 11 ∧ lp27.length=27 ∧
    total f lp27=27*B+33 ∧ Depth lp27 6:=by
  obtain ⟨o,fit,len,v,d,_⟩:=minimum_with_both hn cost
  exact ⟨⟨o.1,fun _ m=>o.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))⟩,fit,len,v,d⟩


/-- The second comparison below assumes that the 26-gate graph
    also generates 3. The 27-gate comparison assumes both 3 and 9. -/
theorem three_prices (hn:5≤n) (cost:AddRight n B f) :
    OptimumAt filter15 25 lp25 f (25*B+59) 9 ∧
    OptimumAt augmented 26 lp26 f (26*B+42) 6 ∧
    OptimumAt paired 27 lp27 f (27*B+33) 6:=
  ⟨minimum25 hn cost,minimum_with_3 hn cost,minimum_with_both hn cost⟩

theorem index8_pair :
    Solves lp27 filter15 ∧ Fits lp27 11 ∧ lp27.length=27 ∧ Depth lp27 6 ∧
    total (indexCost 8) lp27=249 ∧ total (indexCost 8) lp26=250 ∧
    total (indexCost 8) lp25=259:=by
  rw [←as_index]
  have p:=base_charge 8 8
  obtain ⟨o,fit,len,v,d⟩:=filter27 (by decide) p
  exact ⟨o,fit,len,d,v,(minimum_with_3 (by decide) p).2.2.2.1,
    (minimum25 (by decide) p).2.2.2.1⟩

#print axioms minimum_with_both
#print axioms filter27
#print axioms three_prices
#print axioms index8_pair
end WordBits.Lowpass
