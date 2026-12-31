import FgCover

namespace FanIn.Sample
noncomputable section
variable {α : Type}

def point (es : List α) (f : α → Nat → Int) (x : Nat) : Int :=
  tot es fun e => f e x * f e x

theorem point_nonneg (es : List α) (f : α → Nat → Int) (x : Nat) :
    0 ≤ point es f x := tot_nonneg fun _ _ => sq_nonneg _

theorem point_sum (q : Nat) (es : List α) (f : α → Nat → Int) :
    tot (List.range q) (point es f) = energy q es f := by
  unfold point energy sq
  rw [swap]

def excessive (es : List α) (f : α → Nat → Int) (a m : Int) (x : Nat) : Prop :=
  m * m < a * a * point es f x

theorem excessive_bound (q : Nat) (es : List α) (f : α → Nat → Int) (a m : Int) :
    m * m * number (List.range q) (excessive es f a m) ≤ a * a * energy q es f := by
  rw [← point_sum, ← tot_lmul]
  exact markov (fun x _ => Int.mul_nonneg (sq_nonneg a) (point_nonneg es f x))
    (fun _ _ h => Int.le_of_lt h)

theorem sq_le_abs {x m : Int} (hm : 0 ≤ m) (h : x*x ≤ m*m) : -m ≤ x ∧ x ≤ m := by
  have aux : ∀ y : Int, y*y ≤ m*m → y ≤ m := by
    intro y hy
    by_cases hl : y ≤ m
    · exact hl
    · have gt : 0 < y := by omega
      have ht := Int.mul_lt_mul_of_pos_left (show m < y by omega) gt
      have hn := Int.mul_le_mul_of_nonneg_right (show m ≤ y by omega) hm
      omega
  have hn := aux (-x) (by simpa only [Int.neg_mul_neg] using h)
  exact ⟨by omega, aux x h⟩

theorem at_good {es : List α} {f : α → Nat → Int} {a m : Int} {x : Nat}
    (hm : 0 ≤ m) (hg : ¬excessive es f a m x) {e : α} (he : e ∈ es) :
    -m ≤ a * f e x ∧ a * f e x ≤ m := by
  have hp : f e x * f e x ≤ point es f x :=
    one_le_tot (f := fun i => f i x * f i x) he (fun _ _ => sq_nonneg _)
  have hu := Int.mul_le_mul_of_nonneg_left hp (sq_nonneg a)
  apply sq_le_abs hm
  rw [show a * f e x * (a * f e x) = a*a*(f e x * f e x) by grind]
  unfold excessive at hg
  omega

theorem pow_mono {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) :
    a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih h ha (Int.pow_nonneg (Int.le_trans ha h))

/-- Bad residue count, allowing a separate set of trials rejected for excessive work. -/
theorem count_bad {q : Nat} {es : List α} {f : α → Nat → Int} {a m t b j : Int}
    {slow : Nat → Prop} (hm : 0 < m) (he : energy q es f ≤ t)
    (hs : number (List.range q) slow ≤ j)
    (ht : a*a*t ≤ m*m*b) :
    number (List.range q) (fun x => excessive es f a m x ∨ slow x) ≤ b+j := by
  apply Int.le_trans (number_add _ _ _)
  apply Int.add_le_add _ hs
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hm hm)
  exact Int.le_trans (excessive_bound _ _ _ _ _)
    (Int.le_trans (Int.mul_le_mul_of_nonneg_left he (sq_nonneg a)) ht)

end
end FanIn.Sample
