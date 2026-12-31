import FaBase

namespace Fixed
variable {k a : Int} {l r : List Term}

theorem score_filter (k : Int) (p : Term → Bool) (l : List Term) :
    score k l = score k (l.filter p) + score k (l.filter (fun t => !p t)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases h : p x <;> simp [h] <;> omega

theorem proper_filter (h : Proper k l) (p : Term → Bool) : Proper k (l.filter p) :=
  fun x m => h x (List.mem_filter.mp m).1

theorem filter_nil {α : Type} {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y m => h y (by simp [m]))
    simp [a,b]

theorem score_bound (k a : Int) (l : List Term) (lo : ∀ t ∈ l, t.exp ≤ a) :
    let m : Int := 2 ^ (a + k).toNat;
    -((l.length:Int) * m) ≤ score k l ∧ score k l ≤ (l.length:Int) * m := by
  have p : (0:Int) < 2 ^ (a+k).toNat := Int.pow_pos (by decide)
  induction l with
  | nil => simp
  | cons x xs ih =>
    have b := lo x (by simp)
    have c : (2:Int) ^ (x.exp+k).toNat ≤ 2 ^ (a+k).toNat := by
      by_cases h : (x.exp+k).toNat = (a+k).toNat
      · rw [h]; exact Int.le_refl _
      exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) (by omega))
    have d : (0:Int) < 2 ^ (x.exp+k).toNat := Int.pow_pos (by decide)
    have e := ih (fun t m => lo t (by simp [m]))
    dsimp only at e ⊢
    rw [score_cons, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul]
    unfold Term.eval
    split <;> omega

theorem score_dvd (k a : Int) (l : List Term) (hi : ∀ t ∈ l, a ≤ t.exp) :
    (2:Int) ^ (a+k).toNat ∣ score k l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [score_cons]
    refine Int.dvd_add ?_ (ih (fun t m => hi t (by simp [m])))
    have b := hi x (by simp)
    have d : (2:Int) ^ (a+k).toNat ∣ 2 ^ (x.exp+k).toNat := by
      refine ⟨(2:Int) ^ ((x.exp+k).toNat - (a+k).toNat), ?_⟩
      rw [← Int.pow_add]
      congr 1
      omega
    unfold Term.eval
    split
    · exact d
    exact Int.dvd_neg.mpr d

/-- A vacant interval of seven integer exponents separates two exact zeros.
    A common shift clears all denominators before the divisibility argument. -/
theorem split_score (proper : Proper k l) (short : l.length ≤ 128)
    (zero : score k l + score k r = 0)
    (lo : ∀ t ∈ l, t.exp ≤ a) (hi : ∀ t ∈ r, a + 8 ≤ t.exp) :
    score k l = 0 ∧ score k r = 0 := by
  by_cases ak : 0 ≤ a+k
  · have d := score_dvd k (a+8) r hi
    have e : score k r = -score k l := by omega
    rw [e,Int.dvd_neg] at d
    have u : (a+8+k).toNat = (a+k).toNat+8 := by omega
    rw [u,Int.pow_add,show (2:Int)^8=256 by decide] at d
    have p : (0:Int) < 2 ^ (a+k).toNat := Int.pow_pos (by decide)
    have b := score_bound k a l lo
    dsimp only at b
    have c := Int.mul_le_mul_of_nonneg_right
      (show (l.length:Int) ≤ 128 by omega) (Int.le_of_lt p)
    have f := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    omega
  cases l with
  | nil => simp at zero ⊢; exact zero
  | cons x xs =>
    have := proper x (by simp)
    have := lo x (by simp)
    omega

theorem filtered_split (proper : Proper k l) (short : l.length ≤ 128)
    (zero : score k l = 0) (p : Term → Bool)
    (lo : ∀ t ∈ l, p t = true → t.exp ≤ a)
    (hi : ∀ t ∈ l, p t = false → a+8 ≤ t.exp) :
    score k (l.filter p) = 0 ∧ score k (l.filter (fun t => !p t)) = 0 := by
  refine split_score (a:=a) (proper_filter proper p)
    (Nat.le_trans (List.length_filter_le p l) short) ((score_filter k p l).symm.trans zero) ?_ ?_
  · intro x m
    exact lo x (List.mem_filter.mp m).1 (List.mem_filter.mp m).2
  intro x m
  obtain ⟨m,h⟩ := List.mem_filter.mp m
  exact hi x m (by simpa using h)

#print axioms split_score
end Fixed
