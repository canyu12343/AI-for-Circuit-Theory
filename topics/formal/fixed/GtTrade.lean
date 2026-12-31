import GtLocal
import GpTightRule

namespace Fixed.Tri
open Ratios Build Low
open Probes (Block)

variable {m i j x y r w : Nat} {V Y M : Int} {P : Block}

/-- A target on the right branch alone would remain achievable by
    cancelling V against itself and taking no final right shift. The
    same lower bound rules this out. -/
theorem force_last (hi : i<2*m) (hj : j<2*m) (large : 3*B m<x)
    (test : Test Gate P V V Y M)
    (hit : P.right=T m i ∨ P.last=T m i)
    (v : Width V x) (yt : Width Y y)
    (mk : Dyadic M (F (h m j))) (eq : y+d m i=2*x) :
    P.last=T m i ∧ Dyadic Y (F y) := by
  have ny := (test_mode hi hj test hit v yt mk large).2 eq
  refine ⟨?_,ny⟩
  rcases hit with right|last
  · have left : Gate V V 0 :=
      ⟨Shift.one,Shift.one.neg,Shift.one,by simp; omega⟩
    have last : EqAt 0 0 0 P.right (T m i) := .inl (by simp [right])
    have z := low_trade hi hj large left test.2.1
      ⟨0,Or.inl last⟩ v ny mk eq (by rw [Int.natAbs_zero];exact Nat.two_pow_pos _)
    have p := d_small hi
    omega
  exact last

/-- The final right-shift obstruction for either assignment of a
    test. No nonzero, odd, or sign condition on the physical gates. -/
theorem test_trade (hi : i<2*m) (hj : j<2*m) (large : 3*B m<x)
    (test : Test Gate P V V Y M)
    (hit : P.right=T m i ∨ P.last=T m i)
    (last : ∃ p q : Nat, q≤r ∧
      (EqAt p q P.left P.right P.last ∨ EqAt p q P.right P.left P.last))
    (v : Width V x) (yt : Width Y y)
    (mk : Dyadic M (F (h m j))) (eq : y+d m i=2*x)
    (fit : P.left.natAbs<2^w) (hw : w<2*x) : x-d m i≤r := by
  obtain ⟨out,ny⟩ := force_last hi hj large test hit v yt mk eq
  obtain ⟨p,q,le,h⟩ := last
  rw [out] at h
  have small : P.left.natAbs<2^(2*x-1) :=
    Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.le_trans (low_trade hi hj large test.1 test.2.1
    ⟨p,h⟩ v ny mk eq small) le

namespace Sweep

/-- Ordinary signed-integer syntax with prescribed shift caps. Unlike
    ShiftBox this makes no assumption of odd, positive, or nonzero
    values, and includes every physical upper witness. -/
def Syntax (l r : Nat) (x y z : Int) :=
  ∃ p q : Nat, p≤l ∧ q≤r ∧ (EqAt p q x y z ∨ EqAt p q y x z)

theorem syntax_gate {l r : Nat} {x y z : Int} (g : Syntax l r x y z) : Gate x y z := by
  obtain ⟨p,q,_,_,h|h⟩ := g
  · exact LeftGate.gate ⟨p,q,h⟩
  exact gate_swap (LeftGate.gate ⟨p,q,h⟩)

theorem syntax_box {l r : Nat} {x y z : Int} (g : ShiftBox l r x y z) :
    Syntax l r x y z := g.law

theorem run_mono {G H : Low.Op} {N : Net} {m : Nat}
    (f : ∀ {x y z}, G x y z → H x y z)
    (g : N.Run G m) : N.Run H m := by
  refine ⟨fun a ha => f (g.source a ha),g.beginX,?_,f g.shared,
    fun i hi => f (g.newY i hi),fun i hi => f (g.newX i hi),
    fun i hi => f (g.pair i hi),fun i hi => f (g.lock i hi),?_,?_⟩
  · intro t ht
    have b := g.install t ht
    exact ⟨f b.one,f b.two,f b.three,f b.l,f b.r,f b.o⟩
  · intro i hi
    have b := g.even i hi
    exact ⟨f b.1,f b.2.1,f b.2.2⟩
  intro i hi
  have b := g.odd i hi
  exact ⟨f b.1,f b.2.1,f b.2.2⟩

end Sweep
#print axioms force_last
#print axioms test_trade
end Fixed.Tri
