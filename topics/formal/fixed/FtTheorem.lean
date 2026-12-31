import FtNetSize

namespace Fixed.Probes.Net
open Ratios Four.Power
variable {m : Nat} {N : Net m}

def Realizes.connect (L : N.Realizes) : Wired m where
  p := N.guard
  inspected := N.inspected
  probe := N.probes
  small := L.guardBits
  bounded := L.measured
  gate := L.read
  rootHit := L.seen L.demand
  hit := fun i => L.seen (L.demands i)
  X := N.X
  Y := N.Y
  Z := N.Z
  init := L.init
  makeX := L.makeX
  makeY := L.makeY
  makeZ := L.makeZ
  test1 := by
    intro i
    rw [finalProbe]
    exact Block.checked (L.test1 i.val i.isLt)
  test2 := by
    intro i
    rw [finalProbe]
    exact Block.checked (L.test2 i.val i.isLt)
  test3 := by
    intro i
    rw [finalProbe]
    exact Block.checked (L.test3 i.val i.isLt)

/-- Exponential lower bound with no prescribed output assignment.
    All slot matching and letters are recovered inside the proof.
    Arbitrary signed shifts on both arguments, negative or zero values
    and arbitrary initial tree shapes of the prescribed sizes are allowed. -/
theorem forced {w : Nat} (L : N.Realizes) (hm : 2 ≤ m)
    (bound : (N.X m).natAbs < 2^w) :
    2^m ≤ 3 * (max w 12800000002 + 12800000002)+4 :=
  L.connect.lower hm scale bound

/-- A concrete consequence for the formal addresses, with a weak but
    explicit lower bound on the size of the stored integer at m=64. -/
theorem forced64 {N : Net 64} (L : N.Realizes) :
    2^6148914678436517200 ≤ (N.X 64).natAbs := by
  apply Nat.le_of_not_gt
  intro h
  have k := forced L (by decide) h
  exact (by decide : ¬(2^64 ≤ 3 * (max 6148914678436517200 12800000002+12800000002)+4)) k

#print axioms forced
#print axioms forced64
end Fixed.Probes.Net
