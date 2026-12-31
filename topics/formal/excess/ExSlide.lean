import Std

/-!
Integer compression for at most six signed translates. Find an unused
block of w+3 positions. Subtotals on opposite sides of it vanish
separately. Shifting the entire upper side down by one preserves both
the sum and all distinctions between occupied exponents.
-/

namespace Excess.Short

structure Term where
  value : Int
  shift : Nat

def total (f : Nat → Nat) : List Term → Int
  | [] => 0
  | t :: ts => t.value * 2^(f t.shift) + total f ts

private def lower (f : Nat → Nat) (j : Nat) : List Term → Int
  | [] => 0
  | t :: ts => (if f t.shift < j then t.value * 2^(f t.shift) else 0) + lower f j ts

def slide (f : Nat → Nat) (j x : Nat) :=
  if f x < j then f x else f x - 1

def Gap (f : Nat → Nat) (j w : Nat) (ts : List Term) :=
  ∀ t ∈ ts, f t.shift < j ∨ j + (w+3) ≤ f t.shift

def Small (w : Nat) (ts : List Term) := ∀ t ∈ ts, t.value.natAbs < 2^w

variable {w j : Nat} {f : Nat → Nat} {ts : List Term}

theorem find_gap (f : Nat → Nat) (w : Nat) (len : ts.length ≤ 6) :
    ∃ j, j ≤ 6 * (w+3) ∧ Gap f j w ts := by
  let blocks := ts.map (fun t => f t.shift / (w+3))
  have missed : ∃ i, i < 7 ∧ i ∉ blocks := by
    by_cases h : ∃ i, i < 7 ∧ i ∉ blocks
    · exact h
    have sub : List.range 7 ⊆ blocks := by
      intro i hi
      by_cases e : i ∈ blocks
      · exact e
      · exact False.elim (h ⟨i, List.mem_range.mp hi, e⟩)
    have bound := List.nodup_range.length_le_of_subset sub
    simp only [List.length_range, blocks, List.length_map] at bound
    omega
  obtain ⟨i, lt, miss⟩ := missed
  refine ⟨i * (w + 3), Nat.mul_le_mul_right _ (by omega), ?_⟩
  intro t ht
  have p : 0 < w + 3 := by omega
  rcases Nat.lt_trichotomy (f t.shift / (w+3)) i with l | e | r
  · exact Or.inl ((Nat.div_lt_iff_lt_mul p).mp l)
  · exact False.elim (miss (List.mem_map.mpr ⟨t, ht, e⟩))
  · right
    have k := (Nat.le_div_iff_mul_le p).mp
      (show i+1 ≤ f t.shift / (w+3) by omega)
    rwa [Nat.succ_mul] at k

private theorem lower_bound (small : Small w ts) (f : Nat → Nat) (j : Nat) :
    (lower f j ts).natAbs ≤ ts.length * 2^(w+j) := by
  induction ts with
  | nil => simp [lower]
  | cons t ts ih =>
    have tail := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    have one : (if f t.shift < j then t.value * 2^(f t.shift) else (0 : Int)).natAbs
        ≤ 2^(w+j) := by
      split
      next h =>
        rw [Int.natAbs_mul, Int.natAbs_pow, Nat.pow_add]
        exact Nat.mul_le_mul (Nat.le_of_lt (small t List.mem_cons_self))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt h))
      next => simp
    rw [lower, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add one tail)

private theorem upper_divides (gap : Gap f j w ts) :
    (2 : Int)^(j+(w+3)) ∣ total f ts - lower f j ts := by
  induction ts with
  | nil => simp [total, lower]
  | cons t ts ih =>
    have tail := ih (fun x hx => gap x (List.mem_cons_of_mem _ hx))
    rcases gap t List.mem_cons_self with lt | ge
    · rw [total, lower, ite_eq_left lt]
      have eq : t.value * 2^(f t.shift) + total f ts -
          (t.value * 2^(f t.shift) + lower f j ts) = total f ts - lower f j ts := by omega
      rw [eq]
      exact tail
    · rw [total, lower, ite_eq_right (show ¬ f t.shift < j by omega), Int.zero_add]
      have eq : t.value * 2^(f t.shift) + total f ts - lower f j ts =
          t.value * 2^(f t.shift) + (total f ts - lower f j ts) := by omega
      rw [eq]
      apply Int.dvd_add _ tail
      apply Int.dvd_mul_of_dvd_right
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ge
      exact ⟨2^d, by rw [hd, Int.pow_add]⟩

private theorem double_slide (gap : Gap f j w ts) :
    2 * total (slide f j) ts = total f ts + lower f j ts := by
  induction ts with
  | nil => simp [total, lower]
  | cons t ts ih =>
    have tail := ih (fun x hx => gap x (List.mem_cons_of_mem _ hx))
    rcases gap t List.mem_cons_self with lt | ge
    · rw [total, total, lower, slide, ite_eq_left lt, ite_eq_left lt]
      omega
    · have nq : ¬ f t.shift < j := by omega
      rw [total, total, lower, slide, ite_eq_right nq, ite_eq_right nq]
      have eq : (2 : Int)^(f t.shift) = 2^(f t.shift - 1) * 2 := by
        calc
          (2 : Int)^(f t.shift) = 2^((f t.shift - 1)+1) := by
            exact congrArg (fun i : Nat => (2 : Int)^i) (by omega)
          _ = _ := Int.pow_succ _ _
      rw [eq]
      grind

theorem slide_zero (len : ts.length ≤ 6) (small : Small w ts) (gap : Gap f j w ts)
    (zero : total f ts = 0) : total (slide f j) ts = 0 := by
  have high := upper_divides gap
  rw [zero, Int.zero_sub] at high
  have dvd := Int.dvd_neg.mp high
  have bound : (lower f j ts).natAbs < ((2 : Int)^(j+(w+3))).natAbs := by
    apply Nat.lt_of_le_of_lt (lower_bound small f j)
    rw [Int.natAbs_pow, show j+(w+3) = 3+(w+j) by omega, Nat.pow_add _ 3 (w+j)]
    exact Nat.mul_lt_mul_of_pos_right (show ts.length < 8 by omega)
      (Nat.pow_pos (by decide : 0 < 2))
  have low := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd bound
  have h := double_slide gap
  omega

end Excess.Short
