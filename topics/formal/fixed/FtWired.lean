import FtPositions

namespace Fixed.Probes
open Four.Power Ratios

/-- Gate semantics below the probes, with unconstrained integer values
    on the three variable families. -/
structure Wired (m : Nat) extends Observed m where
  X : Nat → Int
  Y : Nat → Int
  Z : Nat → Int
  init : X 0 = toObserved.two 0
  makeX : ∀ i < m, Gate (toObserved.lit 0) (if i%2=0 then toObserved.lit 2 else toObserved.lit 1) (X (i+1))
  makeY : ∀ i < m, Gate (toObserved.lit 0) (if i%2=0 then toObserved.lit 2 else toObserved.lit 1) (Y i)
  makeZ : ∀ i < m, Gate (if i%2=0 then toObserved.lit 1 else toObserved.lit 2)
    (if i%2=0 then toObserved.lit 2 else toObserved.lit 1) (Z i)
  test1 : ∀ i : Fin m, Checked (X i.val) (Y i.val) (toObserved.two 2) toObserved.pin
    (inspected (lastSlot i 0))
  test2 : ∀ i : Fin m, Checked (Y i.val) (Z i.val)
    (if i.val%2=0 then toObserved.two 0 else toObserved.two 1) toObserved.pin
    (inspected (lastSlot i 1))
  test3 : ∀ i : Fin m, Checked (X i.val) (Z i.val) (X (i.val+1)) toObserved.pin
    (inspected (lastSlot i 2))

namespace Wired
variable {m : Nat} (W : Wired m)

theorem unwrap : ∃ data : ArrayData book D m, data.X = W.X := by
  obtain ⟨⟨a,injA,lit⟩,⟨b,injB,two⟩,hs⟩ := W.toObserved.types
  have difA : ∀ {i j : Axis}, i ≠ j → a i ≠ a j := fun ne e => ne (injA e)
  have difB : ∀ {i j : Axis}, i ≠ j → b i ≠ b j := fun ne e => ne (injB e)
  have ht : ∀ (i : Fin m) (j : Axis),
      Dyadic (W.inspected (lastSlot i j)) (weight D) := fun i j =>
    hs _ (by unfold lastSlot;simp;omega)
  let data : ArrayData book D m := {
    a := a 0, b := a 1, c := a 2
    ab := difA (by decide), ac := difA (by decide), bc := difA (by decide)
    A := W.toObserved.lit 0, Bv := W.toObserved.lit 1, C := W.toObserved.lit 2
    smallA := lit 0, smallB := lit 1, smallC := lit 2
    u := pair (b 0), v := pair (b 1), w := pair (b 2)
    U := W.toObserved.two 0, V := W.toObserved.two 1, W := W.toObserved.two 2
    pairU := two 0, pairV := two 1, pairW := two 2
    inventory := triangleInventory _ _ _ (difB (by decide)) (difB (by decide)) (difB (by decide))
    distinct := triangleCover _ _ (difB (by decide))
    D := W.toObserved.pin, marker := hs (markSlot m) (Nat.le_refl _)
    X := W.X, Y := W.Y, Z := W.Z
    init := W.init, xgate := W.makeX, ygate := W.makeY, zgate := W.makeZ
    first := fun i hi => ⟨_,W.test1 ⟨i,hi⟩,ht ⟨i,hi⟩ 0⟩
    second := fun i hi => ⟨_,W.test2 ⟨i,hi⟩,ht ⟨i,hi⟩ 1⟩
    third := fun i hi => ⟨_,W.test3 ⟨i,hi⟩,ht ⟨i,hi⟩ 2⟩
  }
  exact ⟨data,rfl⟩

theorem lower {cap w : Nat} (hm : 2 ≤ m) (scale : Small book cap)
    (endWord : (W.X m).natAbs < 2^w) :
    2^m ≤ 3 * (max w cap+cap)+4 := by
  obtain ⟨data,e⟩ := W.unwrap
  rw [←e] at endWord
  exact data.large bridgeD scale hm endWord

end Wired
end Fixed.Probes
