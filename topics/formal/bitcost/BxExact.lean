import BxShift
import BxOne

/- Exact solution of the capped bit objective. Inputs are positive odd
   fundamentals. See BcRoot for the graph, BcPrice for the charge. -/
namespace WordBits
set_option maxHeartbeats 1700000
variable {a k n w:Nat} {b:Int} {f:Cell→Int}

theorem single (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n) :
    CostCase a k n w :=
  fun ok fit nd len=>One.lower v ha hk hw hn ok fit nd len

/-- Applies to every number of helpers, including arbitrary redundant gates. -/
theorem optimum (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤b) (p:AddRight n b f) :
    Value w (targets a k) f (min (priceK a k b) (priceS w k b)):=
  premium v (by omega) hw (by omega) hn hb (single v ha hk hw hn) p

/-- Exact transition, with equality allowing both lengths. -/
theorem policy (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤b) (p:AddRight n b f) :
    (Best w (targets a k) f (short a k) ↔ threshold a k≤b) ∧
    (Best w (targets a k) f (long a k) ↔ b≤threshold a k) ∧
    ((∃g,Best w (targets a k) f g ∧ g.length≤k) ↔ threshold a k≤b):=
  choices v (by omega) hw (by omega) hn hb (single v ha hk hw hn) p

theorem both_indices (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n) :
    Value w (targets a k) (units n) (min (priceK a k (n+1)) (priceS w k (n+1))) ∧
    Value w (targets a k) (indexCost n) (min (priceK a k n) (priceS w k n)):=by
  rw [←as_units,←as_index]
  constructor <;> exact optimum v ha hk hw hn (by omega) (base_charge _ _)

theorem optimal16 :
    Value 14 [16383,4095,1023,255] (units 15) 94 ∧
    Value 14 [16383,4095,1023,255] (indexCost 15) 89 ∧
    (∀g:Net,Solves g [16383,4095,1023,255]→g.length≤4→
       total (units 15) g=108 ∧ total (indexCost 15) g=104):=by
  have v:Valid 8 4:=⟨by decide,by decide,by decide⟩
  have t:[16383,4095,1023,255]=targets 8 4:=by decide
  rw [t]
  have h:=both_indices v (by decide) (by decide) (w:=14) (by decide) (n:=15) (by decide)
  refine ⟨h.1,h.2,?_⟩
  intro g ok small
  have m:=perm_short v ok small
  rw [total_perm (f:=units 15) m,total_perm (f:=indexCost 15) m]
  decide

#print axioms optimum
#print axioms policy
#print axioms both_indices
#print axioms optimal16
#print axioms One.lower
#print axioms Many.lower
#print axioms ratio
#print axioms no_word_optimum
end WordBits
