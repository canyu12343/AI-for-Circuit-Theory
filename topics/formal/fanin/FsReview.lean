import FsExample
import FsSplice

/-!
Positive g-star chains from a single unit

A step appends the previous endpoint plus 1 through g-1 available
arguments, with repetitions. Path.chain gives the ordinary strictly
increasing chain of FcChain. Made.splice extends any already fixed
implementation of a prefix, preserving its actual choices of operands.

Section 14. Path.prescribe stores arbitrary requested residues (including
zero) for a finite list of positive, possibly different moduli. The
representatives are positive and strictly increasing, on the same star
chain. The parameter B = span g rs is the sum of the least positive
digit widths reaching each modulus. The preliminary chain costs ≤2B,
and its endpoint Y satisfies g^B ≤ Y < 2g^B. Palette extension preserves
all earlier choices. The bridge connects Y to the prescribed prefix.
Then stack executes the existing all-singleton mixed-window schedule.
The final theorem program gives a certificate and an explicit sum-row
semantics. Probability estimates and existence of asymptotically good
schedules are separate from this finite statement.

Sharp bridge bounds. For a prefix ending at Y, a difference v < gY
can be represented greedily in the old entries. If t is the remainder
after taking c copies of a, then t < a and
  (t+1)(c+1) ≤ ca+t+1.
The product of the digit factors c+1 is therefore at most v+1.
For N=(g-1)m+t copies with 0≤t<g-1 this product is at least g^m(t+1).
Consequently v+1 < 2g^n suffices for n steps, batching g-1 extra
arguments per step. The next difference 2g^n-1 can fail even before
twice Y, since an old power chain forces at least n(g-1)+1 operands.

joint_width and joint_near give the full decision rule. The old chain
and the target are universally quantified, the implementation is
existential, and the original chain is kept. With additive gap ≤V
and digit bound r, the guarantee holds exactly when
  n ≥ nearCost g r  OR  V+1 < 2g^n.
Here nearCost is r-1 for g=2 and for g=3 with r≥3, and r otherwise.
One can impose equal digit lengths, or use the broader promise
Y≤Z<gY and Z<g^r. For the exceptional ternary crossing from 3^(r-1)
to 3^r-1, a half-difference followed by doubling saves the final step
when r≥3. In every failing case the first impossible distance for
some old chain is exactly 2g^n-1.
-/
namespace FanIn.Star
open FanIn.Mixed

/-- End-to-end finite implementation, including all preparation and
the bridge. Each program row omits its mandatory previous summand. -/
theorem program {g r initial : Nat} {rs : List Request} {ls : List Layer}
    (hg : 2≤g) (good : Valid rs) (room : lastValue g 1 rs≤initial)
    (hi : initial<g^r) (plan : Planned g initial rs ls) :
    ∃ rows xs, interpret g [] rows=some xs ∧ Certificate g rs r initial ls xs ∧
      rows.length+saving g≤span g rs+2*r+preliminary ls+paths ls := by
  obtain ⟨xs,cert,bound⟩ := tight_program hg good room hi plan.ready.1 plan.ready.2
  obtain ⟨rows,run,len⟩ := cert.star.program
  exact ⟨rows,xs,run,cert,by rw [len];exact bound⟩

#print axioms Path.chain
#print axioms Made.splice
#print axioms width_spec
#print axioms entries_spec
#print axioms entries_append
#print axioms Path.prescribe
#print axioms prefix_bounds
#print axioms extend_plan
#print axioms Path.bridge_any
#print axioms Path.expand
#print axioms Path.advance
#print axioms Path.fast_all
#print axioms increments
#print axioms first_failure
#print axioms exact_near
#print axioms exact_width
#print axioms joint_near
#print axioms joint_width
#print axioms execute
#print axioms segment
#print axioms stack
#print axioms Planned.certificate
#print axioms Planned.tight
#print axioms program
#print axioms Example.nested
#print axioms Example.thirty

end FanIn.Star
