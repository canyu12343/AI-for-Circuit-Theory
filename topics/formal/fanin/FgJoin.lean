import FgPotential
namespace FanIn.Sample
noncomputable section

def prepend (b : Nat) (xs ys : List Nat) : List Nat :=
  xs.flatMap fun x => ys.map fun y => x + b*y

theorem prepend_length (b : Nat) (xs ys : List Nat) :
    (prepend b xs ys).length = xs.length * ys.length := by
  have h := tot_flat xs (fun x => ys.map fun y => x + b*y) (fun _ => 1)
  simp only [tot_const, Int.mul_one, List.length_map] at h
  unfold prepend
  exact_mod_cast h

theorem prepend_counts {b : Nat} (hb : 0 < b)
    (xs ys : List Nat) (q x y : Nat) :
    matchesAt (prepend b xs ys) (b*q) x y =
      pairs xs (fun u v => eqmod b (x+u) (y+v) *
        matchesAt ys q ((x+u)/b) ((y+v)/b)) := by
  unfold matchesAt prepend
  rw [pairs_flat]
  apply pairs_congr
  intro u _ v _
  simp only [tot_map, ← Nat.add_assoc, eqmod_step hb, tot_lmul, pairs]

variable {b q : Nat} {ks xs ys : List Nat} {K L R : Int}

theorem compose_step (hb : 0 < b) (h : localBound b ks xs K)
    (hR : 0 ≤ R)
    (tail : ∀ x y, L * q * matchesAt ys q x y ≤ R * potential ks x y)
    (x y : Nat) :
    L * ((b*q : Nat) : Int) * matchesAt (prepend b xs ys) (b*q) x y ≤
      stepCost b ks xs K * R * potential ks x y := by
  let g := fun u v => eqmod b (x+u) (y+v)
  let p := fun u v => potential ks ((x+u)/b) ((y+v)/b)
  let m := fun u v => matchesAt ys q ((x+u)/b) ((y+v)/b)
  have step : L*q * pairs xs (fun u v => g u v * m u v) ≤
      R * pairs xs (fun u v => g u v * p u v) := by
    rw [← pairs_lmul, ← pairs_lmul]
    apply pairs_mono
    intro u _ v _
    calc
      _ = g u v * (L*q*m u v) := by grind
      _ ≤ g u v * (R*p u v) := Int.mul_le_mul_of_nonneg_left
        (tail _ _) (eqmod_nonneg _ _ _)
      _ = _ := by grind
  have htr : (b : Int)*pairs xs (fun u v => g u v * p u v) ≤
      stepCost b ks xs K * potential ks x y := transfer h x y
  rw [prepend_counts hb, Int.natCast_mul]
  change L * ((b:Int)*q) * pairs xs (fun u v => g u v * m u v) ≤ _
  calc
    _ = (b:Int) * (L*q * pairs xs (fun u v => g u v * m u v)) := by grind
    _ ≤ (b:Int) * (R * pairs xs (fun u v => g u v * p u v)) :=
      Int.mul_le_mul_of_nonneg_left step (Int.natCast_nonneg b)
    _ = R * ((b:Int)*pairs xs (fun u v => g u v * p u v)) := by grind
    _ ≤ R * (stepCost b ks xs K * potential ks x y) :=
      Int.mul_le_mul_of_nonneg_left htr hR
    _ = _ := by grind

end
end FanIn.Sample
