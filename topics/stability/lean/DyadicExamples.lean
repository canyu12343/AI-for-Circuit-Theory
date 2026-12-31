import DyadicEquivalence

namespace Breakpoint.DyadicExamples
open RootThree

/-- The first rational gate cancels, the second uses two copies of 1 with
different negative coefficients, and the third multiplies the nonzero result
by a signed shift while reusing the zero. Both nonzero rational values
represent 3. Neither is literally 3. -/
def half : Rat := (2:Rat)^(-1:Int)
def sample : List Rat := [6,-half*3,0,1]

theorem half_mul : half*2=1 := by
  have h := pow_cancel UnitThree.two.ne 1
  rw [Rat.zpow_one] at h
  exact (Rat.mul_comm half 2).trans h

theorem sample_run : RationalRun sample := by
  have z : RationalRun [0,1] := by
    have r : RationalRun [1*1+(-1)*1,1] :=
      .step .base List.mem_cons_self List.mem_cons_self Dyadic.one (Dyadic.neg Dyadic.one)
    rw [show (1:Rat)*1+(-1)*1=0 by grind only] at r
    exact r
  have hhalf : SignedPower half := ⟨-1,.inl rfl⟩
  have t := half_mul
  have g : RationalRun [-half*3,0,1] := by
    have r : RationalRun [(-1)*1+(-half)*1,0,1] :=
      .step z (by simp) (by simp) (Dyadic.neg Dyadic.one) (Dyadic.neg hhalf)
    rw [show (-1:Rat)*1+(-half)*1= -half*3 by grind only] at r
    exact r
  have f : SignedPower (-4) := by
    exact ⟨2,.inr (by
      rw [show (2:Int)=1+1 by omega, Rat.zpow_add_one UnitThree.two.ne, Rat.zpow_one]
      grind only)⟩
  have r : RationalRun [(-4)*(-half*3)+1*0,-half*3,0,1] :=
    .step g List.mem_cons_self (by simp) f Dyadic.one
  rw [show (-4:Rat)*(-half*3)+1*0=6 by grind only] at r
  exact r

theorem sample_three_not_literal : (3:Rat)∉sample := by
  have t := half_mul
  simp only [sample, List.mem_cons, List.not_mem_nil]
  grind only

theorem sample_three : HasClass sample 3 := by
  refine ⟨-half*3, List.mem_cons_of_mem _ List.mem_cons_self,
    -half, Dyadic.neg ⟨-1,.inl rfl⟩,?_⟩
  rw [Rat.intCast_ofNat]

theorem sample_exactly_one :
    ∃ w, Realization sample w ∧ w.length=1 ∧ 3∈w := by
  obtain ⟨w,p⟩ := sample_run.compile
  have three := p.available (t:=3) (by decide) ⟨1,rfl⟩ sample_three
  have h3 : (3:Int)∈w := (List.mem_cons.mp three).resolve_left (by decide)
  have h1 := (List.nodup_cons.mp p.nodup).1
  have sub : w ⊆ [(3:Int)] := by
    intro t ht
    have e := List.mem_cons_of_mem 1 ht
    have pos := p.good e
    obtain ⟨x,hx,ex⟩ := p.origin t e
    simp only [sample,List.mem_cons,List.not_mem_nil] at hx
    rcases hx with rfl|rfl|rfl|rfl|no
    · have h : DyadicEq 6 ((3:Int):Rat) := by
        exact ⟨2,⟨1,.inl (Rat.zpow_one 2).symm⟩,by rw [Rat.intCast_ofNat]; grind only⟩
      have eq := (ex.symm.trans h).odd pos.1 (by decide) pos.2 ⟨1,rfl⟩
      exact List.mem_singleton.mpr eq
    · have h : DyadicEq (-half*3) ((3:Int):Rat) := by
        exact ⟨-half,Dyadic.neg ⟨-1,.inl rfl⟩,by rw [Rat.intCast_ofNat]⟩
      have eq := (ex.symm.trans h).odd pos.1 (by decide) pos.2 ⟨1,rfl⟩
      exact List.mem_singleton.mpr eq
    · have nz := ex.nz (by rw [Ne,Rat.intCast_eq_zero_iff]; omega)
      exact False.elim (nz rfl)
    · have m : DyadicEq 1 ((1:Int):Rat) := by rw [Rat.intCast_one]; exact DyadicEq.refl _
      have eq := (ex.symm.trans m).odd pos.1 (by decide) pos.2 Gap.one_odd
      exact False.elim (h1 (eq ▸ ht))
    · contradiction
  have ub := (List.nodup_cons.mp p.nodup).2.length_le_of_subset sub
  have lb := List.length_pos_of_mem h3
  rw [List.length_cons,List.length_nil] at ub
  exact ⟨w,p,by omega,h3⟩

theorem duplicate_targets : FreeCut.Cost [1,3,3] 1 := by
  obtain ⟨w,p,len,three⟩ := sample_exactly_one
  refine ⟨w,p.circuit,?_,Nat.le_of_eq len⟩
  intro t ht
  simp at ht
  rcases ht with rfl|rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ three

end Breakpoint.DyadicExamples

#print axioms Breakpoint.DyadicExamples.sample_three_not_literal
#print axioms Breakpoint.DyadicExamples.sample_exactly_one
#print axioms Breakpoint.DyadicExamples.duplicate_targets
