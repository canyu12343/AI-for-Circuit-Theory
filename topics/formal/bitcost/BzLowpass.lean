import BzDepth
/- Lowpass 15, positive odd fundamentals, exact shifts, no truncation.
   The first comparison is unconstrained in shifts and word length.
   The second is restricted to graphs required to generate 3 as well.
   Both exhibited networks fit the original eleven-bit label domain. -/
namespace WordBits.Lowpass
open WordBits.ByCase
set_option maxHeartbeats 2300000
set_option maxRecDepth 4000
variable {n:Nat} {B:Int} {f:Cell→Int} {l:Net}

def OptimumAt (T:List Int) (k:Nat) (g:Net) (f:Cell→Int) (val:Int) (D:Nat) :=
  Solves g T ∧ Fits g 11 ∧ g.length=k ∧ total f g=val ∧ Depth g D ∧
  (∀l:Net,Solves l T→l.length≤k→
    l.length=k ∧ val≤total f l ∧
    (total f l=val→(∀c∈l,c.r=0) ∧ ∀h,Staged l h→D≤h))

theorem minimum25 (hn:5≤n) (cost:AddRight n B f) :
    OptimumAt filter15 25 lp25 f (25*B+59) 9:=by
  have low:∀l:Net,Solves l filter15→l.length≤25→
      Result filter15 113 l f (25*B+59) 9:=by
    intro t o len
    have res:=lower q25 cuts25 o labels25 len active25 widths25 all25 hn cost
      (v:=113) (by decide) (by decide)
    rw [lower25] at res
    exact res
  obtain ⟨o,fit,stage,_,len,val⟩:=witness25 hn cost
  have exactD:Depth lp25 9:=⟨stage,((low lp25 o (Nat.le_of_eq len)).2.2.2 val).2⟩
  refine ⟨o,fit,len,val,exactD,?_⟩
  intro t o len
  have r:=low t o len
  exact ⟨r.1,r.2.1,r.2.2.2⟩

theorem minimum_with_3 (hn:5≤n) (cost:AddRight n B f) :
    OptimumAt augmented 26 lp26 f (26*B+42) 6:=by
  have low:∀l:Net,Solves l augmented→l.length≤26→
      Result augmented 7 l f (26*B+42) 6:=by
    intro t o len
    have res:=lower q26 cuts26 o labels26 len active26 widths26 all26 hn cost
      (v:=7) (by decide) (by decide)
    rw [lower26] at res
    exact res
  obtain ⟨o,fit,stage,_,len,val⟩:=witness26 hn cost
  have exactD:Depth lp26 6:=⟨stage,((low lp26 o (Nat.le_of_eq len)).2.2.2 val).2⟩
  refine ⟨o,fit,len,val,exactD,?_⟩
  intro t o len
  have r:=low t o len
  exact ⟨r.1,r.2.1,r.2.2.2⟩

theorem filter26 (hn:5≤n) (cost:AddRight n B f) :
    Solves lp26 filter15 ∧ Fits lp26 11 ∧ lp26.length=26 ∧
    total f lp26=26*B+42 ∧ Depth lp26 6:=by
  obtain ⟨o,fit,len,v,d,_⟩:=minimum_with_3 hn cost
  exact ⟨⟨o.1,fun _ m=>o.2 (List.mem_cons_of_mem _ m)⟩,fit,len,v,d⟩

/-- Exact separation from *every* graph of minimum adder count.
    This does not assert global cost optimality over all longer graphs. -/
theorem gap (hn:5≤n) (cost:AddRight n B f) (cheap:B<17)
    (o:Solves l filter15) (len:l.length≤25) :
    l.length=25 ∧ total f lp26<total f l ∧
    (Staged l 6→total f lp26+(18-B)≤total f l):=by
  have a:=(minimum25 hn cost).2.2.2.2.2 l o len
  have b:=(filter26 hn cost).2.2.2.1
  refine ⟨a.1,by omega,?_⟩
  intro d
  by_cases t:total f l=25*B+59
  · have:=(a.2.2 t).2 6 d
    omega
  omega

theorem no_word_best (hn:5≤n) (cost:AddRight n B f) (cheap:B<17)
    (best:Best 11 filter15 f l) : 26≤l.length:=by
  by_cases len:l.length≤25
  · have w:=filter26 hn cost
    have:=best.2.2 _ w.1 w.2.1
    have:=(gap hn cost cheap best.1 len).2.1
    omega
  omega

theorem index8 :
    OptimumAt filter15 25 lp25 (indexCost 8) 259 9 ∧
    OptimumAt augmented 26 lp26 (indexCost 8) 250 6 ∧
    Solves lp26 filter15 ∧
    (∀l:Net,Solves l filter15→l.length≤25→250<total (indexCost 8) l):=by
  rw [←as_index]
  have p:=base_charge 8 8
  refine ⟨minimum25 (by decide) p,minimum_with_3 (by decide) p,(filter26 (by decide) p).1,?_⟩
  intro t o len
  have:=((minimum25 (by decide) p).2.2.2.2.2 t o len).2.1
  exact Int.lt_of_lt_of_le (by decide) this

theorem paper8 :
    OptimumAt filter15 25 lp25 (units 8) 284 9 ∧
    OptimumAt augmented 26 lp26 (units 8) 276 6 ∧
    Solves lp26 filter15 ∧
    (∀l:Net,Solves l filter15→l.length≤25→276<total (units 8) l):=by
  rw [←as_units]
  have p:=base_charge 8 ((8:Int)+1)
  refine ⟨minimum25 (by decide) p,minimum_with_3 (by decide) p,(filter26 (by decide) p).1,?_⟩
  intro t o len
  have:=((minimum25 (by decide) p).2.2.2.2.2 t o len).2.1
  exact Int.lt_of_lt_of_le (by decide) this

#print axioms minimum25
#print axioms minimum_with_3
#print axioms gap
#print axioms no_word_best
#print axioms index8
#print axioms paper8
end WordBits.Lowpass
