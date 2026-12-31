import SlWindow
namespace Shift.Count

variable {cost : Nat → Nat} {t : Nat}

theorem absorb {n y b e w : Nat} (hb : 0 < b) (mass : w*n ≤ b*y + w*e)
    (few : e*(b+1) ≤ n) :
    w*n ≤ (b+1)*y := by
  have h := Nat.mul_le_mul_left (b+1) mass
  rw [Nat.mul_add (b+1), Nat.add_mul (n := b) 1 (w*n),
      Nat.one_mul (w*n)] at h
  have h' : (b+1)*(w*e) ≤ w*n := by
    rw [show (b+1)*(w*e) = w*(e*(b+1)) by ac_rfl]
    exact Nat.mul_le_mul_left w few
  have eq : (b+1)*(b*y) = b*((b+1)*y) := by ac_rfl
  apply Nat.le_of_mul_le_mul_left (c := b) _ hb
  omega

theorem mean_lower (model : Between cost) (h : 12 ≤ (t+2).log2) :
    (t+2)*(oddWords t).length ≤ (lowDen (t+2)+1)*((oddWords t).map cost).sum := by
  refine absorb (show 0 < lowDen (t+2) by unfold lowDen; omega) (mass_bound (odd_clean t) (fun _ hx => point_lower model hx)) ?_
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (tail_uniform t h)
  have hr := room _ h
  let k := (t+2).log2
  have hp := Nat.mul_le_mul_left (2*k+6) (show 2 ≤ 4*k+7 by omega)
  change 2*k+6+1 ≤ 2^k
  unfold k at hp ⊢
  omega

theorem mean_upper (model : Between cost) (h : reserve (t+2).log2 < (t+2).log2) :
    highDen (t+2) * ((oddWords t).map cost).sum ≤ (t+2)*(oddWords t).length :=
  sum_bound (fun _ hx => point_upper model hx h)

end Shift.Count
