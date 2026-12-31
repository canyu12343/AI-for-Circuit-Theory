import FcRoom
namespace FanIn
variable {p q a b k w m : Nat}

def reserve (a b p q : Nat) := 2*(q*b)+p*(a+2*b)

theorem room_scale (big : cutoff (reserve a b p q) ≤ w)
    (hk : k+1+2*(w.log2+1) = w)
    (fit : q*a < p*b) : 2*(q*b)+q*a*w ≤ p*((k+1)*b-a) := by
  have h₀ := log_room big
  have h₁ : p*(a+2*((w.log2+1)*b)) + 2*(q*b) ≤ w := by
    unfold reserve at h₀
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_add p,
        Nat.add_mul (p*a)] at h₀
    have ha := Nat.le_mul_of_pos_right (p*a) (show 0 < w.log2+1 by omega)
    have hq := Nat.le_mul_of_pos_right (2*(q*b)) (show 0 < w.log2+1 by omega)
    have e : p*(2*((w.log2+1)*b))=p*(2*b)*(w.log2+1) := by ac_rfl
    rw [Nat.mul_add, e]
    omega
  have h₂ := Nat.mul_le_mul_right w (show q*a+1 ≤ p*b from fit)
  rw [Nat.add_mul,Nat.one_mul] at h₂
  have h₃ : p*b*w = p*((k+1)*b) + p*(2*((w.log2+1)*b)) := by
    calc
      _ = p*b*(k+1+2*(w.log2+1)) := by rw [hk]
      _ = _ := by rw [Nat.mul_add]; congr 1 <;> ac_rfl
  rw [Nat.mul_sub]
  rw [Nat.mul_add] at h₁
  omega

theorem table_price {u t : Nat} (hh : w*w*t ≤ m) (hu : u ≤ w*b) :
    q*w*(u*t) ≤ q*b*m := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t hu)) ?_
  rw [show q*w*(w*b*t)=q*b*(w*w*t) by ac_rfl]
  exact Nat.mul_le_mul_left _ hh

end FanIn
