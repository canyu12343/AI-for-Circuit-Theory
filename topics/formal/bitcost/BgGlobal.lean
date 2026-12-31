import BgModel
/- Global LP15 certificates. All labels are distinct (including the root),
   positive odd, and bounded by eleven bits. The number of adders is free.
   Use the appendix theorem for the consistent zero-based MSB convention.
   Use the shifted theorem for subtracting one from the whole printed price. -/
namespace LP
open WordBits WordBits.Lowpass WordBits.ByCase

set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {n:Nat} {b u:Int} {f:Cell→Int} {l:Net} {q:Bool}

def Feasible (l:Net) := Solves l filter15 ∧ Fits l 11 ∧ Distinct l

def choice (b:Int) := if b≤8 then lp27 else if b≤17 then lp26 else lp25
def leastDepth (b:Int) : Nat := if b≤17 then 6 else 9

def CanWin (b:Int) (f:Cell→Int) (k:Nat) :=
  ∃l:Net,Feasible l ∧ total f l=optimum b ∧ l.length=k

structure Achieved (f:Cell→Int) (l:Net) (B:Int) (k d:Nat) : Prop where
  feasible:Feasible l
  bill:total f l=B
  len:l.length=k
  height:Depth l d

structure Global (b:Int) (f:Cell→Int) : Prop where
  small:Achieved f lp25 (25*b+59) 25 9
  middle:Achieved f lp26 (26*b+42) 26 6
  large:Achieved f lp27 (27*b+33) 27 6
  winner:Feasible (choice b) ∧ total f (choice b)=optimum b ∧ Depth (choice b) (leastDepth b)
  lower:∀l,Feasible l→optimum b≤total f l
  one:∀l,Feasible l→l.length=26→
    26*b+42≤total f l ∧ (total f l=26*b+42→(labels l).Perm augmented ∧ AtDepth l 6)

structure Sharp (b:Int) (f:Cell→Int) : Prop extends Global b f where
  profile:∀l,Feasible l→total f l=optimum b→Profile b f l
  depth:∀l,Feasible l→total f l=optimum b→AtDepth l (leastDepth b)
  counts:∀k,CanWin b f k ↔ (k=25 ∧ 17≤b) ∨ (k=26 ∧ 9≤b ∧ b≤17) ∨ (k=27 ∧ b≤9)

theorem achieved {D:List Int} {v:Int} {d:Nat} {w:Net} (nd:(1::D).Nodup)
    (sub:filter15⊆D) (a:OptimumAt D D.length w f v d) : Achieved f w v D.length d:=by
  obtain ⟨ok,fit,len,val,dep,_⟩:=a
  have pa:=exact_labels ok nd (Nat.le_of_eq len)
  exact ⟨⟨⟨ok.1,fun _ m=>ok.2 (sub m)⟩,fit,(pa.symm.cons 1).nodup nd⟩,val,len,dep⟩

theorem global_cost (s:Policy q b u f) (k:Fixed b f) : Global b f:=by
  have a:Achieved f lp25 (25*b+59) 25 9:=achieved labels25 (by decide +kernel) k.small
  have m:Achieved f lp26 (26*b+42) 26 6:=achieved labels26 (by decide +kernel) k.middle
  have d:Achieved f lp27 (27*b+33) 27 6:=achieved labels27 (by decide +kernel) k.large
  have check (t:Net) (g:Feasible t) :=policy_report s k g.1 g.2.1 g.2.2
  refine ⟨a,m,d,?_,fun t h=>(check t h).1,?_⟩
  · unfold choice leastDepth optimum
    by_cases lo:b≤8
    · rw [ite_eq_left lo,ite_eq_left (show b≤17 by omega)]
      exact ⟨d.feasible,by rw [d.bill];omega,d.height⟩
    rw [ite_eq_right lo]
    by_cases hi:b≤17
    · rw [ite_eq_left hi,ite_eq_left hi]
      exact ⟨m.feasible,by rw [m.bill];omega,m.height⟩
    rw [ite_eq_right hi,ite_eq_right hi]
    exact ⟨a.feasible,by rw [a.bill];omega,a.height⟩
  intro t h len
  have r:=(check t h).2.1 len
  exact ⟨r.1,fun e=>⟨exact_labels (r.2 e).1 labels26 (Nat.le_of_eq len),(r.2 e).2⟩⟩

theorem sharpen (g:Global b f)
    (all:∀l,Feasible l→total f l=optimum b→Profile b f l) : Sharp b f:=by
  refine ⟨g,all,?_,?_⟩
  · intro t ok eq
    have p:=all t ok eq
    unfold optimum at eq
    rcases p with ⟨_,_,z,floor⟩|⟨_,_,v,a⟩|⟨_,_,v,a⟩
    · exact ⟨z,fun k h=>by have:=floor _ h;unfold leastDepth;split <;> omega⟩
    · have e:b≤17:=by omega
      rw [leastDepth,ite_eq_left e];exact a
    have e:b≤17:=by omega
    rw [leastDepth,ite_eq_left e];exact a
  intro k
  constructor
  · rintro ⟨t,h,e,rfl⟩
    have p:=all t h e
    unfold optimum at e
    rcases p with ⟨_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega
  rintro (⟨rfl,h⟩|⟨rfl,x,y⟩|⟨rfl,h⟩)
  · exact ⟨lp25,g.small.feasible,by rw [g.small.bill,optimum];omega,g.small.len⟩
  · exact ⟨lp26,g.middle.feasible,by rw [g.middle.bill,optimum];omega,g.middle.len⟩
  exact ⟨lp27,g.large.feasible,by rw [g.large.bill,optimum];omega,g.large.len⟩

theorem sharp_cost (s:Policy q b u f) (paid:1≤u) (k:Fixed b f) : Sharp b f:=by
  apply sharpen (global_cost s k)
  intro l o
  exact (policy_report s k o.1 o.2.1 o.2.2).2.2 paid

/-- Chapter/manuscript objective with any nonnegative premium on right shifts. -/
theorem manuscript (h:8≤n) (s:AddRight n ((n:Int)+1) f) : Sharp ((n:Int)+1) f:=by
  apply sharp_cost (manuscript_policy h (by omega) (by omega) s) _ (fixed_prices (by omega) s)
  unfold reserve;split <;>omega

/-- Minimum position of the zero-based appendix with the same interpretation
    of carry and arbitrary nonnegative premiums on exact right shifts. -/
theorem zero_based (h:8≤n) (s:AppendixRight n f) : Sharp n f:=by
  apply sharp_cost (appendix_policy h s) _ (appendix_fixed h s)
  unfold base_fee;split <;>omega

/-- One less than the manuscript charge on each gate. The 8/9-bit cases
    allow outputs of cost zero, hence no support uniqueness is claimed here. -/
theorem shifted (h:8≤n) (s:AddRight n n f) : Global n f:=
  global_cost (manuscript_policy h (by omega) (by omega) s) (fixed_prices (by omega) s)

theorem shifted_large (h:10≤n) (s:AddRight n n f) : Sharp n f:=by
  apply sharp_cost (manuscript_policy (by omega) (by omega) (by omega) s) _ (fixed_prices (by omega) s)
  rw [reserve,ite_eq_left h];omega

theorem paper_standard (h:8≤n) : Sharp ((n:Int)+1) (units n):=by
  rw [←as_units]
  exact manuscript h (base_charge _ _)

theorem appendix_standard (h:8≤n) : Sharp n (appendix n):=
  zero_based h ⟨fun _=>Int.le_refl _,fun _ _=>rfl⟩

theorem shifted_standard (h:8≤n) : Global n (indexCost n):=by
  rw [←as_index];exact shifted h (base_charge _ _)

theorem sample :
    (∀l,Feasible l→249≤total (appendix 8) l) ∧
    (∀l,Feasible l→249≤total (indexCost 8) l) ∧
    (∀l,Feasible l→276≤total (units 8) l) ∧
    total (appendix 8) lp27=249 ∧ total (indexCost 8) lp27=249 ∧
    total (units 8) lp26=276 ∧ total (units 8) lp27=276:=
  ⟨(appendix_standard (n:=8) (by decide)).lower,(shifted_standard (n:=8) (by decide)).lower,
   (paper_standard (n:=8) (by decide)).lower,
   by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms manuscript
#print axioms zero_based
#print axioms shifted
#print axioms shifted_large
#print axioms sample
end LP
