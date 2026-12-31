import BcGap
namespace WordBits
set_option maxHeartbeats 3000000
variable {a k n w:Nat} {f:Cell→Int} {l:Net}

def indexCost (n:Nat) (c:Cell) := units n c-1
theorem shift_origin (n:Nat) (g:Net) :
    total (indexCost n) g=total (units n) g-g.length:=by
  induction g with
  | nil=>rfl
  | cons h g ih=>
    rw [total_cons,total_cons,ih,List.length_cons,indexCost]
    omega

def start (k:Nat):=2*k*k
def input (k:Nat):=start k+2*k
def width (k:Nat):=input k-2

theorem limits (hk:6≤k) :
    Valid (start k) k ∧ 2≤input k ∧ start k+2*k≤width k+2 ∧ width k<input k := by
  have e:=Nat.mul_le_mul (show 2≤2*k by omega) hk
  unfold start input width
  simp only [input,start]
  exact ⟨⟨by omega,by rw [Nat.mul_assoc];omega,by
    have:=Nat.mul_le_mul (show 1≤2 by decide) hk
    have t:=Nat.mul_le_mul_left (2*k) (show 1≤k by omega)
    omega⟩,by omega,by omega,by omega⟩

theorem poly_bound (hk:6≤k) :
    (2*k-5:Int)*(improved (start k) k (input k)+1) <
      (k:Int)*(baseline (start k) k (input k)-k) := by
  have p : (0:Int)<k:=by omega
  have p2:=Int.mul_pos p p
  have p3:=Int.mul_pos p p2
  unfold improved baseline input start
  have e:(k:Int)*(k*((↑(2*k*k+2*k):Int)+↑(2*k*k)+k)-k) -
      (2*k-5:Int)*(((k:Int)+1)*↑(2*k*k+2*k)+↑(2*k*k)+3*k-1+1) =
      (k:Int)*(k*k)+19*(k*k)+25*k:=by grind
  omega

/-- No input left shift exceeds the input MSB. Even allowing inconsistent
    carry decisions, the ratio exceeds 2-5/k. -/
theorem nearly_two (hk:6≤k) (h:flexible (input k) f)
    (ok:Solves l (targets (start k) k)) (b:l.length≤k) :
    0<total f (long (start k) k) ∧
    (2*k-5:Int)*total f (long (start k) k) < (k:Int)*total f l := by
  obtain ⟨v,hn,_,_⟩:=limits hk
  have hi:0<total f (long (start k) k) ∧
      total f (long (start k) k)≤improved (start k) k (input k)+1:=by
    cases k with
    | zero=>omega
    | succ j=>exact high_estimate h hn v.large j
  have lo:=low_estimate h hn v.large k
  have l1:=Int.mul_le_mul_of_nonneg_left hi.2 (show 0≤(2*k-5:Int) by omega)
  have l2:=Int.mul_le_mul_of_nonneg_left lo (show 0≤(k:Int) by omega)
  rw [total_perm (f:=f) (perm_short v ok b)]
  exact ⟨hi.1,Int.lt_of_le_of_lt l1 (Int.lt_of_lt_of_le (poly_bound hk) l2)⟩

#print axioms nearly_two
end WordBits
