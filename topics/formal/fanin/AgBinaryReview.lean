import AgBinaryBridge

/-!
Unified review entry for Task A02 (Binary addition chains third term).

Separates the three required acceptance entries:
1. Pool replenishment theorem (`replenish_pool_theorem`) — conditional on the
   one common finite law serving all tests at once (`short-audit.md` §1 item 1).
2. Unconditional binary star-chain upper bound (`binary_star_upper_bound`) —
   reuses `FanIn.Star.program` and `FanIn.Sample.capped_sampler` with exact
   cleared-denominator third-term step counting (`theorem1_step_count`).
3. Reverse counting / Corollary 2 (`ddv_exceptional_fraction`,
   `refute_positive_third_term`, `corollary2_two_sided`) — the external
   De Koninck–Doyon–Verreault upper bound is an EXPLICIT hypothesis parameter,
   NEVER postulated globally.
-/

-- Entry 1: Pool replenishment & rational potential method
#print axioms FanIn.Binary.chord_int
#print axioms FanIn.Binary.chord_q
#print axioms FanIn.Binary.one_sub_div_pow_le
#print axioms FanIn.Binary.exists_noninc_outcome
#print axioms FanIn.Binary.deterministic_schedule
#print axioms FanIn.Binary.candidate_mod_eq
#print axioms FanIn.Binary.retain_window_bounds
#print axioms FanIn.Binary.ApproxUniform.coarser
#print axioms FanIn.Binary.pair_mean_three_term
#print axioms FanIn.Binary.replenish_relative_error
#print axioms FanIn.Binary.pair_constant_bound
#print axioms FanIn.Binary.replenish_pool_theorem

-- Entry 2: Unconditional binary star-chain upper bound & Fg/Fs bridge
#print axioms FanIn.Binary.segEnd_bounds
#print axioms FanIn.Binary.reserve_bounds
#print axioms FanIn.Binary.planOK_eq
#print axioms FanIn.Binary.planOK_pos
#print axioms FanIn.Binary.carry_term_bound
#print axioms FanIn.Binary.quotient_bound
#print axioms FanIn.Binary.first_prefix_ge
#print axioms FanIn.Binary.greedy_subset_sum
#print axioms FanIn.Binary.weightedLevelSum_le
#print axioms FanIn.Binary.single_level_fraction
#print axioms FanIn.Binary.insertion_sum_arith
#print axioms FanIn.Binary.theorem1_step_count
#print axioms FanIn.Binary.accurate_to_ratio
#print axioms FanIn.Binary.binary_stage_sampler
#print axioms FanIn.Binary.binary_star_upper_bound

-- Entry 3: Reverse counting / third-term limit (explicit hDDV hypothesis)
#print axioms FanIn.Binary.ddv_exceptional_fraction
#print axioms FanIn.Binary.refute_positive_third_term
#print axioms FanIn.Binary.corollary2_two_sided
