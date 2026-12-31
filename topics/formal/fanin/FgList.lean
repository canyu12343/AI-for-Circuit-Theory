import FgLift

namespace FanIn.Sample
noncomputable section

variable {g a b W D c : Nat} {A : Nat → Nat} {B : Int}

theorem Tested.unequal_bound (h : Tested g a b W D A B) (hg : 0 < g)
    (hc : g.Coprime c) {s v : Nat} (hs : s ≤ a) (hv : v < W) (x y : Nat) :
    ((g^s : Nat):Int) * pairs (List.range D) (fun i j =>
      flag (i ≠ j) * eqmod (g^s) (x+c*A i) (y+c*(g^v*A j))) ≤ (D:Int)*B := by
  have hu := (h.diff v hv).lower (Nat.pow_pos hg) (Nat.pow_dvd_pow g hs)
  have hb := hu.scale (Nat.pow_pos hg) (hc.pow_left s) x y
  simpa only [tally, indexPairs, tot_flat, tot_map, unequal, pairs] using hb

theorem Tested.same_bound (h : Tested g a b W D A B) (hg : 0 < g) (hd : 0 < D)
    (hB : 0 ≤ B) (hc : g.Coprime c) {s v : Nat} (hs : g^s ≤ D*g^b)
    (hv : 0 < v) (x y : Nat) :
    ((g^s : Nat):Int) * tot (List.range D) (fun i =>
      eqmod (g^s) (x+c*A i) (y+c*(g^v*A i))) ≤ (D:Int)*B := by
  have hm := h.margin_at hg hd hB hs
  have hu := (hc.pow_left s).mul_right (pow_unit hg hv s)
  have hb := hm.scale (Nat.pow_pos hg) hu y x
  apply Int.le_trans _ hb
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  apply tot_mono
  intro i _
  have hp : 1 ≤ g^v := Nat.pow_pos hg
  have he : y+c*(g^v*A i) = y+c*(g^v-1)*A i+c*A i := by
    conv => lhs; rw [← Nat.sub_add_cancel hp]
    grind
  rw [he,eqmod_cancel (Nat.pow_pos hg)]
  simp [eqmod, eq_comm]

theorem diag_weight (D : Nat) (f : Nat → Int) :
    pairs (List.range D) (fun i j => flag (i=j)*f i) =
      tot (List.range D) f := by
  unfold pairs
  apply tot_congr
  intro i hi
  rw [tot_rmul, hit_sum, flag_true (List.mem_range.mp hi), Int.one_mul]

def reduced (g c D : Nat) (A : Nat → Nat) (x y s v : Nat) : Int :=
  pairs (List.range D) fun i j =>
    flag (¬(v=0 ∧ i=j)) * eqmod (g^s) (x+c*A i) (y+c*(g^v*A j))

theorem Tested.reduced_bound (h : Tested g a b W D A B) (hg : 0 < g) (hd : 0 < D)
    (hB : 0 ≤ B) (hc : g.Coprime c) {s v : Nat} (hs : g^s ≤ D*g^b)
    (ha : s ≤ a) (hv : v<W) (x y : Nat) :
    ((g^s : Nat):Int) * reduced g c D A x y s v ≤ (D:Int)*B + (D:Int)*B := by
  have hu := h.unequal_bound hg hc ha hv x y
  by_cases h0 : v=0
  · apply Int.le_trans _ (Int.le_add_of_nonneg_right (Int.mul_nonneg (Int.natCast_nonneg D) hB))
    simpa only [reduced,h0,true_and] using hu
  have hm := h.same_bound hg hd hB hc hs (show 0<v by omega) x y
  rw [← diag_weight] at hm
  have htot := Int.add_le_add hu hm
  rw [← Int.mul_add, ← pairs_add] at htot
  apply Int.le_trans _ htot
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  apply pairs_mono
  intro i _ j _
  by_cases hij : i=j
  · subst j; simp [h0]
  · simp [h0,hij]

end
end FanIn.Sample
