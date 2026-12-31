import GpTightHead

namespace Fixed.Tri.Tight
open Build Provide
open Probes (Block)

variable {m j i w r : Nat}

def need (m j : Nat) := u m j - d m (turn m j)
def plus (j : Nat) := decide (j%2=0)

theorem wide_gap (hj : j<2*m) : s m (turn m j)+h m (turn m j)+4<u m j := by
  have p := first_le m (j/2)
  have q := sh_small (turn_bound hj)
  have g : c+4<B m := by unfold c B Q;omega
  have f : (j%2)*c≤c := by
    simpa using Nat.mul_le_mul_right c (show j%2≤1 by omega)
  unfold start at p
  unfold u
  omega

def scene (m j : Nat) (hj : j<2*m) : Scene where
  u := u m j
  y := y m j
  d := d m (turn m j)
  s := s m (turn m j)
  h := h m (turn m j)
  pd := d_pos _ _
  ds := d_lt_s m _ (turn_bound hj)
  ph := h_pos _ _
  wide := wide_gap hj
  meet := test_eq m j

def compact (m j : Nat) : Block :=
  if hj : j<2*m then
    let a := scene m j hj
    ⟨a.left (plus j),a.right (plus j),T m (turn m j)⟩
  else test m j

def choose (sel : Nat → Bool) (m j : Nat) : Block :=
  if sel j then compact m j else test m j

def network (sel : Nat → Bool) (m : Nat) : Net :=
  { system m with test := choose sel m }

theorem last (sel : Nat → Bool) (m j : Nat) :
    ((network sel m).test j).last=T m (turn m j) := by
  change (choose sel m j).last=_
  unfold choose
  split
  · unfold compact
    split <;> rfl
  rfl

theorem y_top (hj : j<2*m) : y m j≤optimal m m :=
  mono m (show j/2+1≤m by omega)

theorem compact_ok (hj : j<2*m) (hw : optimal m m≤w) (hr : need m j≤r) :
    let a := scene m j hj
    Low.Test (ShiftBox w r) (compact m j) (a.input (plus j)) (a.input (plus j))
      (F (y m j)) (F (h m (turn m j))) := by
  let a := scene m j hj
  have e : a.y≤w := Nat.le_trans (y_top hj) hw
  have u := a.facts.2.2.2.2.1
  have v := a.facts.2.2.2.2.2.1
  have left := includeAt (r:=r) (a.left_gate (plus j)) (show a.v≤w by omega)
  have right := includeAt (r:=r) (a.right_gate (plus j)) (show a.l≤w by omega)
  have out := a.result_gate (w:=w) (r:=r) (plus j) hr
  have value : a.result=T m (turn m j) := (test_word _ _).symm
  rw [value] at out
  rw [compact,dite_eq_left hj]
  exact ⟨left,right,out⟩

theorem legacy {a b c d : Int} {t : Block}
    (h : Low.Test (ShiftCap w) t a b c d) : Low.Test (ShiftBox w r) t a b c d :=
  ⟨includeCap h.1,includeCap h.2.1,includeCap h.2.2⟩

theorem use_even (sel : Nat → Bool) (hi : i<m) (hw : optimal m m≤w)
    (hr : sel (2*i)=true → need m (2*i)≤r) :
    Low.Test (ShiftBox w r) ((network sel m).test (2*i))
      ((network sel m).X i) ((network sel m).X i)
      ((network sel m).X (i+1)) ((network sel m).S (2*i+3)) := by
  have hj : 2*i<2*m := by omega
  change Low.Test _ (choose sel m (2*i)) (F (optimal m i)) (F (optimal m i))
    (F (optimal m (i+1))) (F (seed m (dart m (2*i+3))))
  unfold choose
  split
  next b =>
    have left : (scene m (2*i) hj).input (plus (2*i))=F (optimal m i) := by
      simp only [Scene.input,plus,show 2*i%2=0 by omega,decide_true,↓reduceIte]
      exact congrArg F (u_even m i)
    have t : y m (2*i)=optimal m (i+1) := by unfold y; rw [show 2*i/2=i by omega]
    rw [←left,←t,after]
    exact compact_ok hj hw (hr b)
  exact legacy (even hi hw)

theorem use_odd (sel : Nat → Bool) (hi : i<m) (hw : optimal m m≤w)
    (hr : sel (2*i+1)=true → need m (2*i+1)≤r) :
    Low.Test (ShiftBox w r) ((network sel m).test (2*i+1))
      ((network sel m).Y i) ((network sel m).Y i)
      ((network sel m).X (i+1)) ((network sel m).S (2*i+1+3)) := by
  have hj : 2*i+1<2*m := by omega
  change Low.Test _ (choose sel m (2*i+1)) (negTail (optimal m i-c)) (negTail (optimal m i-c))
    (F (optimal m (i+1))) (F (seed m (dart m (2*i+1+3))))
  unfold choose
  split
  next b =>
    have left : (scene m (2*i+1) hj).input (plus (2*i+1))=negTail (optimal m i-c) := by
      simp only [Scene.input,plus,show (2*i+1)%2=1 by omega,Nat.one_ne_zero,
        decide_false,Bool.false_eq_true,↓reduceIte]
      exact congrArg negTail (u_odd m i)
    have t : y m (2*i+1)=optimal m (i+1) := by unfold y; rw [show (2*i+1)/2=i by omega]
    rw [←left,←t,after]
    exact compact_ok hj hw (hr b)
  exact legacy (odd hi hw)

#print axioms compact_ok
#print axioms use_even
#print axioms use_odd
end Fixed.Tri.Tight
