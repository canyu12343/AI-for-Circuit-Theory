import AgPipePCMM
import AgPipeScalar

/-!
Unified review entry for Task B05 (Pipelines without a depth bound).

Clearly separates:
1. Self-contained unrestricted-depth weight-3 binary row PCMM (`Pipeline.PCMM`):
   - `dual_le_span`, `pipeline_stage_ge_rank`, `pcmm_weight3_any_depth_lower`
   - `pcmm_weight3_upper_cost`, `pcmm_weight3_upper_correct`
   - `pcmm_weight3_depth_ge3_strict` (forcing depth 2 when `τ < m`)
2. Self-contained exact scalar 3/4-digit construction (`Pipeline.Scalar`):
   - `dyadic_gap_split`, `no_isolated_term`
   - `bigExp_pair_sum_inj`, `dict_exp_inj`
   - `fixed_pair_three_hits`
   - `calibration_pigeonhole`, `edge_pigeonhole`, `scalar_optimum_cost`
3. Conditional 3-digit PMCM completeness–soundness gap (`pmcm_gap_conditional`):
   - Explicitly parameterized by the cited unpipelined MCM3 soundness theorem
     (from LeanPMCM commit `0d46f8919f4e2b073432e68bdcb77013b567755d`).
     Never postulated globally!
-/

namespace Pipeline.PMCM

/-- Conditional 3-digit PMCM completeness/soundness gap (`first-proof.md` §2).
    Parameters:
    - `M ≥ 1` (`blow3(2k+1)`), `m'` (blown-up edges), `k` (vertex-cover bound)
    - `HasCover G k` (yes-instance cover)
    - `HasPipe m' budget` (existence of a feasible unrestricted-depth pipeline)
    - `hcomplete`: yes-instance gives a depth-2 pipeline of cost `≤ m' + 2*k*M + 1`
    - `hsound`: any feasible pipeline drops stage restrictions to an MCM program,
      whose soundness forces `HasCover G k` whenever `cost ≤ m' + (2*k + 1)*M`.
    Conclusion: completeness cost `≤ m' + 2*k*M + 1`, soundness gap `≥ M` gates! -/
theorem pmcm_gap_conditional {M m' k : Nat} {HasCover : Nat → Prop} {MinPipeCost : Nat}
    (hM : 1 ≤ M)
    (hcomplete : HasCover k → MinPipeCost ≤ m' + 2 * k * M + 1)
    (hsound : MinPipeCost ≤ m' + (2 * k + 1) * M → HasCover k) :
    (HasCover k → MinPipeCost ≤ m' + 2 * k * M + 1) ∧
    (¬HasCover k → m' + (2 * k + 1) * M + 1 ≤ MinPipeCost) ∧
    ((m' + (2 * k + 1) * M + 1) - (m' + 2 * k * M + 1) = M) := by
  refine ⟨hcomplete, ?_, ?_⟩
  · intro hno
    apply Classical.byContradiction
    intro hlt
    exact hno (hsound (by omega))
  · have h1 : (2 * k + 1) * M = 2 * k * M + M := by rw [Nat.add_mul, Nat.one_mul]
    have _ := hM
    omega

end Pipeline.PMCM

-- §1: Self-contained weight-3 binary row PCMM (no depth cap)
#print axioms Pipeline.PCMM.dual_le_span
#print axioms Pipeline.PCMM.pipeline_stage_ge_rank
#print axioms Pipeline.PCMM.pcmm_weight3_any_depth_lower
#print axioms Pipeline.PCMM.pcmm_weight3_upper_cost
#print axioms Pipeline.PCMM.pcmm_weight3_upper_correct
#print axioms Pipeline.PCMM.pcmm_weight3_depth_ge3_strict

-- §2: Conditional 3-digit PMCM (explicit cited soundness hypothesis)
#print axioms Pipeline.PMCM.pmcm_gap_conditional

-- §3: Self-contained exact scalar 3/4-digit construction
#print axioms Pipeline.Scalar.dyadic_gap_split
#print axioms Pipeline.Scalar.no_isolated_term
#print axioms Pipeline.Scalar.bigExp_strictMono
#print axioms Pipeline.Scalar.bigExp_pair_sum_inj
#print axioms Pipeline.Scalar.dict_exp_inj
#print axioms Pipeline.Scalar.fixed_pair_three_hits
#print axioms Pipeline.Scalar.calibration_pigeonhole
#print axioms Pipeline.Scalar.edge_pigeonhole
#print axioms Pipeline.Scalar.scalar_optimum_cost
