import AgSevenAbstract
import AgSevenLegal
import AgSevenGate

/- Review entry point for `python -B -X utf8 sources/replay.py AgSevenReview --topic scm`.
   Audits all milestone theorems from `AgSevenAbstract`, `AgSevenLegal`, and `AgSevenGate`.
   These are conditional combinatorial and local-exclusion theorems; the arithmetic
   instantiation of `SufficientTests` and `ReverseGateTests` is verified separately. -/

namespace ReverseSeven.Review

-- Milestone 1: abstract timestamped birth table forcing
#print axioms ReverseSeven.CompatPair.mono
#print axioms ReverseSeven.CompatPair.of_time
#print axioms ReverseSeven.BirthTable.present_J
#print axioms ReverseSeven.BirthTable.forces_HJ

-- Milestone 2: RightRef.Graph.Legal adaptation and clean/exact-length consequences
#print axioms ReverseSeven.firstTime_birth
#print axioms ReverseSeven.firstTime_inj
#print axioms ReverseSeven.extra_two_slots
#print axioms ReverseSeven.legal_forces_HJ_outputs
#print axioms ReverseSeven.legal_forces_HJ

-- Milestone 3: local arithmetic exclusions forcing the reverse left subtraction gate
#print axioms ReverseSeven.no_scale_larger
#print axioms ReverseSeven.no_repeat_smaller
#print axioms ReverseSeven.pow_mul_odd_eq_pow
#print axioms ReverseSeven.no_sum_of_half_odd
#print axioms ReverseSeven.legal_forces_reverse_gate_outputs
#print axioms ReverseSeven.legal_forces_reverse_gate
#print axioms ReverseSeven.left_bound_ge_e

end ReverseSeven.Review
