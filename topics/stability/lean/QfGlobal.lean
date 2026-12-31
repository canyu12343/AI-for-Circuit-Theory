import QfUnbounded

/- Eventual periodicity of the actual unrestricted optimum.
   The same uniform condition covers every budget up to a chosen cap. -/
namespace Breakpoint
open RootThree Project
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {W : List PolyZ} {N N' M k u j : Nat} {A B : PolyZ→Int}
variable {l m : List Rat} {w v : Rat}


theorem from_terms (W : List PolyZ) (N : Nat) :
    ∃ m, Add [1] m (easyCost W) ∧ ∀ p∈W,Know m (atN p N) := by
  induction W with
  | nil => exact ⟨_,.skip .base _,by simp⟩
  | cons p W ih =>
    obtain ⟨m,r,w⟩:=ih
    obtain ⟨z,k,v⟩:=add_poly r.run (r.sub List.mem_cons_self) p N
    refine ⟨_,(r.chain k).weaken (by simp only [easyCost,List.map_cons,List.sum_cons];omega),?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · exact v
    exact (w _ h).mono k.sub

theorem Valid.easy (h : Valid W N A) : extra W A≤easyExtra W := by
  obtain ⟨m,r,w⟩:=from_terms W N
  have outs : ∀ t∈W.map A,∃ x∈m,DyadicEq (t:Rat) x := by
    intro t p
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp p
    have k:=w v hv
    rw [h.value _ hv] at k
    exact k.resolve_left (by rw [Rat.intCast_eq_zero_iff];have:=h.positive v hv;omega)
  have b := (h.cost _).mp (r.run.toCostFromScale h.good outs)
  have t:=r.bound
  rw [List.length_singleton] at t
  unfold extra easyExtra
  omega

theorem lc_divides (le : j≤k) : lc j ∣ lc k := by
  induction le with
  | refl => exact Nat.dvd_refl _
  | @step m _ ih =>
    change lc j ∣ Nat.lcm (m+1) (lc m)
    exact Nat.dvd_trans ih (Nat.dvd_lcm_right _ _)

theorem period_divides (le : j≤k) : period j∣period k := lc_divides (size_mono le)

theorem general_minimum (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset k M<N) (le : extra W A≤k)
    (shift : (period k:Int)∣(N':Int)-(N:Int)) : extra W B≤extra W A := by
  have e := Int.dvd_trans (Int.natCast_dvd_natCast.mpr (period_divides le)) shift
  exact (v.demand _).mp (budget_propagates h v bound m
    (Nat.lt_of_le_of_lt (onset_mono le M) large) e ((h.demand _).mpr (Nat.le_refl _)))

theorem optimum_periodic (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset (easyExtra W) M<N) (late : onset (easyExtra W) M<N')
    (shift : (period (easyExtra W):Int)∣(N':Int)-(N:Int)) :
    minimum (W.map A)=minimum (W.map B) := by
  have rev:(period (easyExtra W):Int)∣(N:Int)-(N':Int):=by
    rw [←Int.neg_sub];exact Int.dvd_neg.mpr shift
  rw [h.minimum_eq,v.minimum_eq]
  have:=general_minimum h v bound m large h.easy shift
  have:=general_minimum v h bound m late v.easy rev
  omega

/-- A one-sided small modulus, sometimes far below the common period. -/
theorem local_modulus (h : Valid W N A)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset (extra W A) M<N) :
    ∃ r : Nat,0<r ∧ r≤size (extra W A) ∧ ∀ N' B, Valid W N' B →
      (r:Int)∣(N':Int)-(N:Int) → minimum (W.map B)≤minimum (W.map A) := by
  obtain ⟨r,p,s,c⟩:=transfer_witness h bound m large ((h.demand _).mpr (Nat.le_refl _))
  refine ⟨r,p,s,?_⟩
  intro N' B v e
  rw [h.minimum_eq,v.minimum_eq]
  exact Nat.add_le_add_left ((v.demand _).mp (c _ _ v e)) _

#print axioms optimum_periodic
#print axioms local_modulus
end
end Breakpoint
