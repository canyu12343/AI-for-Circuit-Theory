import FgBayes

namespace FanIn.Sample
noncomputable section
variable {α β : Type}

theorem freq_bounds (q : Nat) (xs : List α) (code : α → Nat) (evt : α → Prop) (x : Nat) :
    0 ≤ freq q xs code evt x ∧ freq q xs code evt x ≤ freq q xs code (fun _ => True) x := by
  refine ⟨number_nonneg _ _, ?_⟩
  apply tot_mono
  intro y _
  by_cases h : evt y
  · simp [h]
  · simp only [h, false_and, flag_false (not_false), true_and]
    exact flag_nonneg _

theorem gap_sq {q : Nat} {xs : List α} {code : α → Nat}
    {test : β → α → Prop} {w : β → Int} (e : β) (x : Nat) :
    let c := (q : Int) * w e * freq q xs code (test e) x
    gap q xs code test w e x * gap q xs code test w e x =
      c*c - 2*(xs.length : Int)*gap q xs code test w e x -
        (xs.length : Int)*xs.length := by
  unfold gap
  grind

/-- Count of ordered pairs with the same image, including identical records. -/
def collisions (q : Nat) (xs : List α) (code : α → Nat) : Int :=
  sq q (freq q xs code (fun _ => True))

theorem gap_energy {q : Nat} {xs : List α} {code : α → Nat}
    {es : List β} {test : β → α → Prop} {w : β → Int} {B : Int}
    (h : centered q es (gap q xs code test w))
    (hb : ∀ e ∈ es, 0 ≤ w e ∧ w e ≤ B) :
    energy q es (gap q xs code test w) ≤
      (es.length : Int) * (((q : Int)*B)*((q : Int)*B)*collisions q xs code) := by
  apply tot_bound
  intro e he
  have hc := h e he
  let p := fun x => (q : Int)*w e*freq q xs code (test e) x
  have fit : sq q (gap q xs code test w e) =
      sq q p - (q : Int)*((xs.length : Int)*xs.length) := by
    unfold sq
    simp only [gap_sq, tot_sub, tot_lmul, hc, Int.mul_zero, Int.sub_zero, tot_const,
      List.length_range, p]
    grind
  rw [fit]
  have hz := Int.mul_nonneg (Int.natCast_nonneg q) (sq_nonneg (xs.length : Int))
  suffices hh : sq q p ≤ ((q : Int)*B)*((q : Int)*B)*collisions q xs code by omega
  unfold collisions sq
  rw [← tot_lmul]
  apply tot_mono
  intro x _
  have ⟨h0,hb'⟩ := hb e he
  have ⟨h1,h2⟩ := freq_bounds q xs code (test e) x
  have hp := Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg q) h0) h1
  have hu := Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left hb' (Int.natCast_nonneg q))
    h2 h1 (Int.mul_nonneg (Int.natCast_nonneg q) (Int.le_trans h0 hb'))
  exact Int.le_trans (Int.mul_le_mul hu hu hp (Int.le_trans hp hu))
    (Int.le_of_eq (by grind))

end
end FanIn.Sample
