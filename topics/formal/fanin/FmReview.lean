import FmExample

/-!
Finite positive addition chains for mixed long and short windows

The principal results are FanIn.Mixed.chain_with_pools and size_depth.
A Scheduled plan is finite arithmetic data, without a graph assumption:
a padded seed and tables of positive integers, blocks with local residue
checks, a global positive-contribution budget at each layer, and exact
references to the seed or to labels inside strictly earlier layers.
The top answer is finish initial ls. Choosing eps=0 at the top gives z.
Lists of groups, blocks and layers are stored in reverse execution order.

Strict requires a genuine chain increasing from 1 to the requested
answer. Each gate has 2 through g arguments with repetitions allowed.
Each argument is the unit or has a preceding producer with a smaller
time. No arithmetic operation besides addition is a primitive gate.

Proof map
* FmGate, FmSide, FmBuild, FmBlock construct the gates and deadlines.
* FmValue proves the exact block expression with multiplier
  g^S (g-1)^G and the per-group coefficient (g-1)^i.
* FmGrid through FmRecovery prove relative-power availability and low
  digits for both kinds of labels. In particular a+W≤2d suffices.
* FmDigits, FmRadix and FmStage strip residues in the low-to-high
  direction and implement the high coefficient from the other end.
* FmSeed, FmSource, FmStack and FmCount pay for the starting tables,
  connect the levels, and account for every path and side gate.
* FmSort and FmStrict retain only the earliest copy of each needed
  value. FmBound and FmPreserve keep all candidate pools intact.
* FmConstruct collects the general statements. FmExample gives one
  nested ternary instance using both pool types and paid translations.

The result is conditional on a numerical schedule. It does not assert
probability bounds, asymptotic schedule existence or optimality.
-/
namespace FanIn.Mixed

#print axioms block_eq
#print axioms Block.physical
#print axioms segment
#print axioms long_factor
#print axioms short_factor
#print axioms Harvest.long
#print axioms Harvest.short
#print axioms Grid.store
#print axioms decode
#print axioms borrowing
#print axioms level
#print axioms seed
#print axioms stack
#print axioms Scheduled.size
#print axioms depth_account
#print axioms normalize_keep
#print axioms Scheduled.preserve
#print axioms realize
#print axioms chain_with_pools
#print axioms addition_chain
#print axioms size_depth
#print axioms Example.nested

end FanIn.Mixed
