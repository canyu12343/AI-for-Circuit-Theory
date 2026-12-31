import FsPrimary
import FsDualControl

/- Either list of 275 finite coefficient tests suffices for the
   sharp universal statement. The lists remain explicit premises.
   The two large-parameter conclusions do not rely on even tests. -/
namespace FiniteShift.Probes
open Order122 Transpose
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
variable {N : Nat}

def sevenJobs := Exclusions [0,1,4117,21,17,536887301,536887297,32769] 285973025227178009 4
def fourJobs := Exclusions [0,1,4107,4111,4095] 562193955041643 4

theorem sevenSeed (h : sevenJobs) : Seven.Seed :=
  fun b => no_scan h (direct List.mem_cons_self b)

theorem fourSeed (h : fourJobs) : Quartic.Seed :=
  fun b => no_scan h (direct List.mem_cons_self b)

theorem seven (h : sevenJobs) (wide : Seven.shortCutoff N<N) (k : Nat) :
    FreeCut.Cost (ParitySeven.targets (2^N)) k ↔ (if N%2=0 then 11 else 12)≤k :=
  Seven.one_test (sevenSeed h) wide k

theorem four (h : fourJobs) (wide : Quartic.shortCutoff N<N) (k : Nat) :
    FreeCut.Cost (Quartic.targets (2^N)) k ↔ (if N%2=0 then 8 else 9)≤k :=
  Quartic.one_test (fourSeed h) wide k

theorem sharp (any : sevenJobs ∨ fourJobs) :
    (∀ j, j<4 → Primary.Universal j) ∧ ¬Primary.Universal 4 :=
  Primary.first_break (any.imp sevenSeed fourSeed)

#print axioms sevenSeed
#print axioms fourSeed
#print axioms seven
#print axioms four
#print axioms sharp
end FiniteShift.Probes
