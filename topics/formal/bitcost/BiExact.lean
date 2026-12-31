import BiAll
/- Public entry points for the unrestricted LP15 budget of 26 gates.
   No restriction on left/right shifts, stored magnitudes, aligned
   temporaries, or duplicate positive odd labels. The additional term
   d in the 26-gate formula prices a completely unused helper. -/
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

open WordBits.ByCase
variable {n:Nat} {u:Int→Nat}

def SplitResult (b d:Int) (f:Cell→Int) : Prop :=
  Full b f ∧ Achieves26 (min (25*b+59+d) (26*b+42)) f

def UniformResult (b:Int) (f:Cell→Int) : Prop :=
  Full b f ∧ Achieves26 (26*b+42) f ∧
  ∀l,Allowed l→l.length=26→Exact26 b f l

def FeeFloor (d:Int) (f:Cell→Int) :=
  ∀l,Allowed l→∀c∈l,d≤f c

theorem Full.floor (r:Full b f) (h:d≤b-5)
    (small:∀l,Feasible26 l→∀c∈l,d≤f c) : FeeFloor d f:=by
  intro t a c m
  by_cases nd:(1::labels t).Nodup
  · exact small t ⟨a.1,nd,a.2⟩ _ m
  exact Int.le_trans h ((r.duplication _ a nd).2.2 _ m)

theorem manuscript26 (h:8≤n) (g:AddRight n ((n:Int)+1) f) :
    SplitResult ((n:Int)+1) 1 f ∧ FeeFloor 0 f ∧
    ∀floor:Int,∃l,Solves l filter15 ∧ l.length=27 ∧ total f l<floor:=by
  have a:=full (manuscript_wide h g).1 (pool_charge h g)
  exact ⟨⟨a,a.any (manuscript_any h g)⟩,
    a.floor (by omega) (fun _ s _ m=>manuscript_floor h g s m),no_lower_bound h g⟩

theorem shifted26 (h:8≤n) (g:AddRight n n f) :
    SplitResult n 0 f ∧ FeeFloor (min 0 ((n:Int)-9)) f:=by
  have a:=full (shifted_wide h g) (pool_charge h g)
  exact ⟨⟨a,a.any (shifted_any h g)⟩,
    a.floor (by omega) (fun _ s _ m=>shifted_floor h g s m)⟩

theorem appendix26 (h:8≤n) (g:AppendixRight n f) :
    SplitResult n 1 f ∧ FeeFloor (min 0 ((n:Int)-9)) f:=by
  have a:=full (appendix_wide h g).1 (pool_appendix h g)
  exact ⟨⟨a,a.any (appendix_any h g)⟩,
    a.floor (by omega) (fun _ s _ m=>appendix_floor h g s m)⟩

theorem active26 (h:8≤n) :
    SplitResult n 1 (activeCharge n) ∧ ∀c,0≤activeCharge n c:=by
  have a:=full (active_wide h).1 (pool_active h)
  exact ⟨⟨a,a.any (active_any h)⟩,active_nonnegative n⟩

theorem j26 (h:8≤n) :
    UniformResult n (jCharge n) ∧ ∀c,0≤jCharge n c:=by
  have a:=full (j_wide h).1 (pool_j h)
  exact ⟨⟨a,a.regular (j_wide h).2⟩,j_nonnegative n⟩

theorem signed26 (h:8≤n) :
    UniformResult n (signedCharge n) ∧ FeeFloor (min 0 ((n:Int)-9)) (signedCharge n):=by
  have a:=full (signed_wide h).1 (pool_signed n)
  exact ⟨⟨a,a.regular (signed_wide h).2⟩,
    a.floor (by omega) (fun _ s _ m=>signed_floor h s m)⟩

theorem clipped_body (h:8≤n) (g:AddRight n ((n:Int)+1) f) :
    SplitResult ((n:Int)+1) 1 (clamp f):=by
  have a:=full (paper_clamp h g).1
    (fun t=>(pool_charge h g t).increase (fun c _=>above f c))
  exact ⟨a,a.any (paper_clamp h g).2⟩

theorem clipped_shift (h:8≤n) (g:AddRight n n f) :
    SplitResult n 0 (clamp f):=by
  have a:=full (shift_clamp h g).1
    (fun t=>(pool_charge h g t).increase (fun c _=>above f c))
  exact ⟨a,a.any (shift_clamp h g).2⟩

theorem clipped_appendix (h:8≤n) (g:AppendixRight n f) :
    SplitResult n 1 (clamp f):=by
  have a:=full (appendix_clamp h g).1
    (fun t=>(pool_appendix h g t).increase (fun c _=>above f c))
  exact ⟨a,a.any (appendix_clamp h g).2⟩

theorem clipped_signed (h:8≤n) : UniformResult n (clamp (signedCharge n)):=by
  have a:=full (signed_clamp h).1
    (fun t=>(pool_signed n t).increase (fun c _=>above _ _))
  exact ⟨a,a.regular (signed_clamp h).2⟩

theorem padded_lower (h:8≤n) (s:Allowed l) (q:Loose.Realized n u f l) : Outcome n f l:=by
  by_cases nd:(1::labels l).Nodup
  · exact padded_wide h ⟨s.1,nd,s.2⟩ q
  exact duplicates s nd (pool_pad h s q)

theorem padded26 (h:8≤n) :
    (∀l u f,Allowed l→Loose.Realized n u f l→
      min (25*(n:Int)+59) (26*(n:Int)+42)≤total f l ∧ (∀c∈l,0≤f c)) ∧
    (∃l u f,Allowed l ∧ l.length=26 ∧ Loose.Realized n u f l ∧
      total f l=min (25*(n:Int)+59) (26*(n:Int)+42)) ∧
    (∀l u f,Allowed l→l.length=26→Used l→Loose.Realized n u f l→Exact26 n f l) ∧
    Allowed lp26 ∧ lp26.length=26 ∧ Used lp26 ∧
      Loose.Realized n (position n) (activeCharge n) lp26 ∧
      total (activeCharge n) lp26=26*(n:Int)+42 ∧ Depth lp26 6:=by
  obtain ⟨_,⟨t,w,p,ok,v⟩,_,s,z⟩:=padded_any h
  refine ⟨?_,⟨t,w,p,ok.allowed,v⟩,fun _ _ _ s k a q=>(padded_lower h s q).used k a,
    s.allowed,z⟩
  intro t w p ok r
  exact ⟨(padded_lower h ok r).budget,
    fun c m=>Int.le_trans (Loose.nonnegative w c) (Loose.cost_lower (r.2.2 c m))⟩

theorem paper26 (h:8≤n) :
    SplitResult ((n:Int)+1) 1 (units n) ∧ FeeFloor 0 (units n) ∧
    ∀floor:Int,∃l,Solves l filter15 ∧ l.length=27 ∧ total (units n) l<floor:=by
  rw [←as_units];exact manuscript26 h (base_charge _ _)

theorem paper_budget (h:8≤n) :
    (∀l,Allowed l→min (25*((n:Int)+1)+59) (26*((n:Int)+1)+42)≤total (units n) l) ∧
    (∃l,Allowed l ∧ total (units n) l=min (25*((n:Int)+1)+59) (26*((n:Int)+1)+42)) ∧
    (∀l,Allowed l→l.length=26→Used l→Exact26 ((n:Int)+1) (units n) l) ∧
    Allowed lp26 ∧ lp26.length=26 ∧ Used lp26 ∧
      total (units n) lp26=26*((n:Int)+1)+42 ∧ Depth lp26 6:=
  (paper26 h).1.1.minimum

#print axioms manuscript26
#print axioms paper_budget
#print axioms shifted26
#print axioms appendix26
#print axioms active26
#print axioms j26
#print axioms signed26
#print axioms clipped_body
#print axioms clipped_shift
#print axioms clipped_appendix
#print axioms clipped_signed
#print axioms padded26
#print axioms seven
end LP.Wide
