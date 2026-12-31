import GpSpan
import GaOptimal

namespace Fixed.Tri.Provide
variable {m i j t : Nat}

def turn (m j : Nat) := 2 * rev m (j/2) + j%2
def dart (m a : Nat) := if a<3 then a else turn m (a-3)+3
def target (m t : Nat) :=
  if t<15 then t else 2*turn m ((t-15)/2)+(t-15)%2+15

theorem turn_bound (hj : j<2*m) : turn m j<2*m := by
  unfold turn rev
  omega

theorem turn_back (hj : j<2*m) : turn m (turn m j)=j := by
  unfold turn rev
  omega

theorem dart_bound {a : Nat} (ha : a<2*m+3) : dart m a<2*m+3 := by
  unfold dart
  split
  · omega
  have := turn_bound (m:=m) (j:=a-3) (by omega)
  omega

theorem target_bound (ht : t<4*m+15) : target m t < 4*m+15 := by
  unfold target
  split
  · omega
  have := turn_bound (m:=m) (j:=(t-15)/2) (by omega)
  omega

theorem target_back (ht : t<4*m+15) : target m (target m t)=t := by
  by_cases a : t<15
  · simp [target,a]
  have h : 15≤target m t := by unfold target;split <;> omega
  have q : (target m t-15)/2 = turn m ((t-15)/2) := by
    unfold target
    split <;> omega
  have b := turn_back (m:=m) (j:=(t-15)/2) (by omega)
  rw [target,ite_eq_right (by omega),q,b]
  unfold target
  split <;> omega

theorem owner_eq (m t : Nat) : owner (target m t) = dart m (owner t) := by
  by_cases a : t<15
  · have b : owner t<3 := by unfold owner;split <;> first | omega | split <;> omega
    simp only [target,a,dart,b,↓reduceIte]
  have h : 15≤target m t := by unfold target;split <;> omega
  have q (n : Nat) (hn : 15≤n) : owner n=(n-15)/2+3 := by
    unfold owner
    split <;> first | omega | split <;> first | omega | split <;> omega
  rw [q _ h,q _ (by omega),dart,ite_eq_right (by omega),Nat.add_sub_cancel]
  unfold target
  split <;> omega

theorem pick_le (m i : Nat) : pick m i<B m := by
  unfold pick rev d B Q
  omega

theorem floor (m i : Nat) :
    (start m-B m)*2^i + B m ≤ optimal m i := by
  induction i with
  | zero =>
    rw [op_zero,Nat.pow_zero,Nat.mul_one]
    unfold start
    omega
  | succ i ih =>
    have h := pick_le m i
    rw [op_step,Nat.pow_succ,←Nat.mul_assoc]
    omega

theorem first_le (m i : Nat) : start m≤optimal m i := by
  have h := floor m i
  have g := Nat.le_mul_of_pos_right (start m-B m) (Nat.two_pow_pos i)
  omega

theorem grows (m i : Nat) : optimal m i<optimal m (i+1) := by
  have h := pick_le m i
  have g := first_le m i
  rw [op_step]
  unfold start at g
  omega

theorem mono {i j : Nat} (m : Nat) (e : i≤j) : optimal m i≤optimal m j := by
  induction e with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (grows m _))

theorem top (m i : Nat) : optimal m i≤start m*2^i := by
  induction i with
  | zero => simp [op_zero]
  | succ i ih =>
    rw [op_step,Nat.pow_succ,←Nat.mul_assoc]
    omega

theorem big (m i : Nat) : c < optimal m i ∧ B m < optimal m i := by
  have h := first_le m i
  unfold start B Q at h
  unfold c B Q
  omega

theorem shift_room (h : 12≤m) : linear m+8≤optimal m m := by
  have a := floor m m
  have b := Nat.mul_le_mul_left (start m-B m)
    (Nat.pow_le_pow_right (n:=2) (by decide) h)
  have aux : (start m-B m)*4096+B m ≤ optimal m m := by
    exact Nat.le_trans (Nat.add_le_add_right b _) a
  unfold start B Q at aux
  unfold linear
  omega

#print axioms target_back
#print axioms shift_room
end Fixed.Tri.Provide
