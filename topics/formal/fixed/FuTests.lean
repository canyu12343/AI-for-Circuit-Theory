import FuNormalize
import FuSkeleton

namespace Fixed.Build
open Ratios Four.Power Probes

/-- The three physical nodes of a test use the stated predecessor pairs. -/
def PhysicalBlock (b : Block) (x y z d : Int) : Prop :=
  RealGate x y b.left ∧ RealGate z d b.right ∧ RealGate b.left b.right b.last

theorem PhysicalBlock.holds {b : Block} {x y z d : Int}
    (h : PhysicalBlock b x y z d) : b.holds x y z d :=
  ⟨h.1.gate,h.2.1.gate,h.2.2.gate⟩

noncomputable def mix (z : Int) (p : Odd z) : Rep (z + Label.d.value) :=
  Rep.normalize _ (by have := p.pos; have := Label.d.pos; omega)

noncomputable def check (z : Int) (p : Odd z) : Block :=
  ⟨z,(mix z p).value,Label.d.value⟩

theorem check_ok {x y z : Int} (g : RealGate x y z) :
    PhysicalBlock (check z g.out) x y z Label.d.value := by
  let p := mix z g.out
  have md := label_odd .d
  have join : RealGate z Label.d.value p.value :=
    (Rep.plain g.out).add (Rep.plain md) p
  have last : RealGate z p.value Label.d.value := by
    apply RealGate.of_gate g.out p.odd md
    refine ⟨Shift.one.neg,p.scale,Shift.one,?_⟩
    rw [Shift.changeSign,Shift.value_one,Int.neg_mul,Int.one_mul,←p.eqn,Int.one_mul]
    omega
  exact ⟨g,join,last⟩

theorem check_bound (z : Int) (p : Odd z) (v : Int) (u : (check z p).uses v) :
    Odd v ∧ v ≤ z+Label.d.value := by
  have a := Label.d.pos
  have b := p.pos
  have n := (mix z p).small
  rw [Int.natAbs_of_nonneg (by omega : 0 ≤ z+Label.d.value)] at n
  rcases u with rfl|rfl|rfl
  · exact ⟨p,by omega⟩
  · exact ⟨(mix z p).odd,n⟩
  exact ⟨label_odd .d,by change Label.d.value ≤ _;omega⟩

noncomputable def tests (i : Nat) (j : Axis) : Block :=
  if j=0 then check Label.bc.value (label_odd .bc)
  else if j=1 then check (pairLabel i).value (label_odd _)
  else check (X (i+1)) (repX _).odd

theorem test_one (i : Nat) :
    PhysicalBlock (tests i 0) (X i) (Y i) Label.bc.value Label.d.value :=
  check_ok (headFirst i)

theorem test_two (i : Nat) :
    PhysicalBlock (tests i 1) (Y i) (Z i) (pairLabel i).value Label.d.value :=
  check_ok (headSecond i)

theorem test_three (i : Nat) :
    PhysicalBlock (tests i 2) (X i) (Z i) (X (i+1)) Label.d.value :=
  check_ok (headThird i)

theorem last_d (i : Nat) (j : Axis) : (tests i j).last = Label.d.value := by
  unfold tests
  split
  · rfl
  split <;> rfl

theorem readout (x y : Int) (a : Odd x) (b : Odd y) {p : Nat} (pos : 0<p) :
    RealGate x y (x+2^p*y) := by
  have u := Int.mul_pos (Int.pow_pos (n:=2) (m:=p) (by decide)) b.pos
  have v := a.pos
  have dv : (2:Int) ∣ 2^p*y := by
    refine ⟨2^(p-1)*y,?_⟩
    rw [←Int.mul_assoc,Int.mul_comm 2 (2^(p-1)),←Int.pow_succ,
      show (p-1).succ=p by omega]
  have odd : Odd (x+2^p*y) := ⟨by omega,by have := a.odd;omega⟩
  exact ⟨a,b,odd,.inr ⟨p,0,.inl (by rw [Int.pow_zero,Int.one_mul,Int.add_comm])⟩⟩

theorem request_gate (j : Nat) : RealGate guardOdd (name j).value (request j) :=
  readout _ _ guard_odd_pos (label_odd _) (by unfold gap;omega)

#print axioms test_one
#print axioms test_two
#print axioms test_three
#print axioms request_gate
end Fixed.Build
