import FsBothJobs
import FsThreshold
import QfOnset

/- This root exposes the conditional sharpness results alongside
   the unconditional period and transition theorems. -/
namespace FiniteShift.Probes
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
variable {N : Nat}

theorem pivotSeven (h : sevenJobs) (wide : Seven.pivotCutoff N<N) (k : Nat) :
    FreeCut.Cost (ParitySeven.targets (2^N)) k ↔ (if N%2=0 then 11 else 12)≤k :=
  Seven.pivot_test (sevenSeed h) wide k

theorem pivotFour (h : fourJobs) (wide : Quartic.pivotCutoff N<N) (k : Nat) :
    FreeCut.Cost (Quartic.targets (2^N)) k ↔ (if N%2=0 then 8 else 9)≤k :=
  Quartic.pivot_test (fourSeed h) wide k


theorem settled_at (w : List Breakpoint.PolyZ) (m k : Nat) (hm : 1≤m)
    (ht : ∀ p∈w, Breakpoint.Height p m) (small : k≤3)
    (N a P b) (late : Breakpoint.Onset.onset k m < N) (big : Breakpoint.Onset.onset k m < P)
    (h : Breakpoint.Valid w N a) (v : Breakpoint.Valid w P b) :
    Breakpoint.demand w a k ↔ Breakpoint.demand w b k := by
  exact ⟨Breakpoint.Onset.three h v ht hm late small, Breakpoint.Onset.three v h ht hm big small⟩

#print axioms pivotSeven
#print axioms pivotFour
#print axioms settled_at
#print axioms sharp
#print axioms Breakpoint.Onset.transfer_minimum
#print axioms Breakpoint.Onset.exact_alternation
end FiniteShift.Probes
