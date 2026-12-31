import GpCells
import GpReverse

namespace Fixed.Tri.Provide
open Build
open Probes (Block)

def u (m j : Nat) := optimal m (j/2) - (j%2)*c
def y (m j : Nat) := optimal m (j/2+1)

def test (m j : Nat) : Block :=
  let k := turn m j
  ⟨negTail (2*u m j),F (y m j)+2^(s m k-d m k)*F (h m k),T m k⟩

def system (m : Nat) : Net where
  S := fun a => F (seed m (dart m a))
  X := fun i => F (optimal m i)
  Y := fun i => negTail (optimal m i-c)
  pad := fun t => panel m (target m t)
  R := shared
  L := fun _ => F c
  Z := P
  test := test m

theorem opt_pos (m i : Nat) : 0<optimal m i :=
  Nat.lt_of_lt_of_le (start_pos _) (first_le _ _)

theorem u_pos (m j : Nat) : 0<u m j := by
  have p := (big m (j/2)).1
  unfold u
  have h : j%2=0 ∨ j%2=1 := by omega
  rcases h with h|h <;> rw [h] <;> simp <;> omega

theorem u_even (m i : Nat) : u m (2*i)=optimal m i := by
  unfold u
  rw [show 2*i/2=i by omega,show 2*i%2=0 by omega]
  simp

theorem u_odd (m i : Nat) : u m (2*i+1)=optimal m i-c := by
  unfold u
  rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  simp

theorem test_eq (m j : Nat) : 2*u m j=y m j+d m (turn m j) := by
  let i := j/2
  have p := (big m i).1
  have a := (big m i).2
  have b := pick_le m i
  unfold pick at b
  have e : j=2*i ∨ j=2*i+1 := by unfold i; omega
  rcases e with g|g
  · have t : turn m (2*i)=2*rev m i := by unfold turn rev; omega
    rw [g,u_even,y,t,show 2*i/2=i by omega,op_step,pick]
    omega
  have t : turn m (2*i+1)=2*rev m i+1 := by unfold turn rev; omega
  have h := gap_pair m (rev m i)
  rw [g,u_odd,y,t,show (2*i+1)/2=i by omega,op_step,pick]
  omega

theorem after (m j : Nat) : seed m (dart m (j+3))=h m (turn m j) := by
  rw [dart,ite_eq_right (by omega),Nat.add_sub_cancel]
  simp [seed]

theorem u_top {m j : Nat} (hj : j<2*m) : u m j≤optimal m m :=
  Nat.le_trans (Nat.sub_le _ _) (mono m (show j/2≤m by omega))

theorem test_shift {m j w : Nat} {a : Int} (hj : j<2*m) (hw : optimal m m≤w)
    (head : AtShift (u m j) a a (negTail (2*u m j))) :
    Low.Test (ShiftCap w) (test m j) a a (F (y m j)) (F (h m (turn m j))) := by
  have t := turn_bound hj
  have p : 0<y m j := opt_pos _ _
  have b := (big m m).2
  have g := sh_small t
  have r := d_lt_s m _ t
  have q := join (first p).out (first (h_pos m (turn m j))).out (Nat.sub_pos_of_lt r)
  exact ⟨cap head (Nat.le_trans (u_top hj) hw),cap q (by omega),
    cap (last_gate t (u_pos _ _) p (test_eq m j)) (by omega)⟩

theorem even {m w i : Nat} (hi : i<m) (hw : optimal m m≤w) :
    Low.Test (ShiftCap w) ((system m).test (2*i)) ((system m).X i) ((system m).X i)
      ((system m).X (i+1)) ((system m).S (2*i+3)) := by
  change Low.Test (ShiftCap w) (test m (2*i)) (F (optimal m i)) (F (optimal m i))
    (F (optimal m (i+1))) (F (seed m (dart m (2*i+3))))
  have r : y m (2*i) = optimal m (i+1) := by unfold y; rw [show 2*i/2=i by omega]
  rw [after,←r]
  apply test_shift (by omega) hw
  rw [u_even]
  exact twice_plus (opt_pos _ _)

theorem odd {m w i : Nat} (hi : i<m) (hw : optimal m m≤w) :
    Low.Test (ShiftCap w) ((system m).test (2*i+1)) ((system m).Y i) ((system m).Y i)
      ((system m).X (i+1)) ((system m).S (2*i+1+3)) := by
  change Low.Test (ShiftCap w) (test m (2*i+1)) (negTail (optimal m i-c))
    (negTail (optimal m i-c)) (F (optimal m (i+1))) (F (seed m (dart m (2*i+1+3))))
  have r : y m (2*i+1) = optimal m (i+1) := by unfold y; rw [show (2*i+1)/2=i by omega]
  rw [after,←r]
  apply test_shift (by omega) hw
  rw [u_odd]
  exact twice_minus (Nat.sub_pos_of_lt (big m i).1)

#print axioms test_eq
#print axioms even
#print axioms odd
end Fixed.Tri.Provide
