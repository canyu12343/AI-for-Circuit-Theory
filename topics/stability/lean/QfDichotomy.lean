import QfMinimum

/- Professor-facing statements. No finite search is needed for these
   universal theorems. Only the existence of an alternating example is
   a separate issue. -/
namespace Breakpoint
open Project
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {W : List PolyZ} {N N' M k : Nat} {A B : PolyZ→Int}

/-- Optimal-cost transfer, with only the source required to be late. -/
theorem transfer_minimum (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset k M<N)
    (small : k≤4) (room : extra W A≤k)
    (phase : k≤3 ∨ N%2=N'%2) : extra W B ≤ extra W A := by
  have late:=Nat.lt_of_le_of_lt (onset_mono room M) large
  have c:=(h.demand _).mpr (Nat.le_refl _)
  apply (v.demand _).mp
  by_cases easy:extra W A≤3
  · exact three h v bound m late easy c
  have e:extra W A=4:=by omega
  rw [e] at c late ⊢
  exact four h v bound m late (by omega) c

/-- Below the fourth auxiliary the truncated optimum is independent of N. -/
theorem clipped_three (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset 3 M<N) (late : onset 3 M<N') :
    min (extra W A) 4=min (extra W B) 4 := by
  have x:=fun (a:extra W A≤3)=>transfer_minimum h v bound m large (by decide) a (.inl (by decide))
  have y:=fun (a:extra W B≤3)=>transfer_minimum v h bound m late (by decide) a (.inl (by decide))
  by_cases a:extra W A≤3
  · have:=x a;have:=y (by omega);omega
  by_cases b:extra W B≤3
  · have:=y b;omega
  omega

/-- Through four auxiliaries parity is sufficient, at all valid indices
    beyond a uniform bound. -/
theorem clipped_four (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset 4 M<N) (late : onset 4 M<N') (phase : N%2=N'%2) :
    min (extra W A) 5=min (extra W B) 5 := by
  have x:=fun (a:extra W A≤4)=>transfer_minimum h v bound m large (by decide) a (.inr phase)
  have y:=fun (a:extra W B≤4)=>transfer_minimum v h bound m late (by decide) a (.inr phase.symm)
  by_cases a:extra W A≤4
  · have:=x a;have:=y (by omega);omega
  by_cases b:extra W B≤4
  · have:=y b;omega
  omega

/-- Any late crossing forces an exact 4/5 alternation of the *unclipped*
    optimum. Only the cheaper observation needs to be beyond the onset. -/
theorem exact_alternation (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset 4 M<N) (low : extra W A≤4) (high : 4<extra W B) :
    extra W A=4 ∧ extra W B=5 ∧ N%2≠N'%2 ∧
    ∀ n C, Valid W n C → onset 4 M<n →
      extra W C=if n%2=N%2 then 4 else 5 := by
  have phase : N%2≠N'%2:=by
    intro e
    have:=transfer_minimum h v bound m large (by decide) low (.inr e)
    omega
  have stable : ∀ {n C}, Valid W n C → onset 4 M<n → 4≤extra W C := by
    intro n C valid big
    by_cases p:extra W C≤3
    · have:=transfer_minimum valid v bound m
        (Nat.lt_of_le_of_lt (onset_mono (by decide : 3≤4) M) big)
        (by decide) p (.inl (by decide))
      omega
    omega
  have up : ∀ {n C}, Valid W n C → extra W C≤5 :=
    fun valid=>(valid.demand _).mp (four_loss h valid bound m large ((h.demand _).mpr low))
  refine ⟨by have:=stable h large;omega,by have:=up v;omega,phase,?_⟩
  intro n C valid big
  have:=stable valid big
  have:=up valid
  split
  · rename_i e
    have:=transfer_minimum h valid bound m large (by decide) low (.inr e.symm)
    omega
  by_cases low':extra W C≤4
  · have:=transfer_minimum valid v bound m big (by decide) low' (.inr (by omega))
    omega
  omega

#print axioms transfer_minimum
#print axioms clipped_three
#print axioms clipped_four
#print axioms exact_alternation
end
end Breakpoint
