import Std

/-! An unbounded explicit supply of separated addresses. The integer at a
given index is an exponent, not a dense bit vector stored in this file. -/
namespace Fixed.Four.Power

def addr (n : Nat) : Int := 32768 * 5^n

def valid (x : Int) : Prop := ∃ n, addr n = x

theorem pos (n : Nat) : 0 < addr n := by
  have : (0 : Int) < 5^n := Int.pow_pos (by decide)
  unfold addr
  omega

theorem step (n : Nat) : (32768 : Int) ∣ addr n := ⟨_,rfl⟩

theorem sep {i j : Nat} (lt : i < j) : 5 * addr i ≤ addr j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have sj : addr (j+1) = 5 * addr j := by
      unfold addr
      rw [Int.pow_succ]
      omega
    by_cases e : i = j
    · simp [e,sj]
    have h := ih (by omega)
    have q := pos j
    omega

theorem inj {i j : Nat} (e : addr i = addr j) : i = j := by
  have u := pos i
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := sep h
    omega
  · exact h
  · have := sep h
    omega

theorem valid.pos {x : Int} (v : valid x) : 0 < x := by
  obtain ⟨n,rfl⟩ := v
  exact Power.pos n

theorem valid.lt {x y : Int} (vx : valid x) (vy : valid y) (h : x < y) : 5 * x ≤ y := by
  obtain ⟨i,rfl⟩ := vx
  obtain ⟨j,rfl⟩ := vy
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact sep lt
  · subst i
    omega
  · have := sep gt
    have := Power.pos j
    omega

private theorem sumPerm {l r : List Int} (e : l.Perm r) : l.sum = r.sum := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih it => exact ih.trans it

private theorem sumPositive {l : List Int} (vl : ∀ x ∈ l, valid x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := (vl a List.mem_cons_self).pos
    have := ih (fun x m => vl x (List.mem_cons_of_mem a m))
    rw [List.sum_cons]
    omega

private theorem fiveSum {l : List Int} {y : Int} (vy : valid y)
    (h : ∀ x ∈ l, valid x ∧ x < y) : 5 * l.sum ≤ (l.length : Int) * y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨v,lt⟩ := h a List.mem_cons_self
    have := v.lt vy lt
    have := ih (fun x m => h x (List.mem_cons_of_mem a m))
    rw [List.sum_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

private theorem must {l r : List Int} {x : Int} (len : r.length ≤ 4)
    (vl : ∀ y ∈ l, valid y) (vr : ∀ y ∈ r, valid y)
    (top : ∀ y ∈ r, y ≤ x) (eq : l.sum = r.sum) (m : x ∈ l) : x ∈ r := by
  by_cases hit : x ∈ r
  · exact hit
  have v := vl x m
  have ip := v.pos
  have lo := sumPerm (List.perm_cons_erase m)
  rw [List.sum_cons] at lo
  have nn := sumPositive (l := l.erase x) (fun y my => vl y (List.erase_subset my))
  have a := fiveSum (l := r) v (fun y my =>
    ⟨vr y my, by have := top y my; have e : y ≠ x := fun eq => hit (eq ▸ my); omega⟩)
  have b := Int.mul_le_mul_of_nonneg_right
    (show (r.length : Int) ≤ 4 by omega) (show 0 ≤ x by omega)
  omega

/-- Multisets of up to four addresses have unique sums, repetitions included. -/
theorem unique {l r : List Int} (hl : l.length ≤ 4) (hr : r.length = l.length)
    (vl : ∀ x ∈ l, valid x) (vr : ∀ x ∈ r, valid x) (eq : l.sum = r.sum) : l.Perm r := by
  by_cases ne : l ++ r = []
  · obtain ⟨h,g⟩ := List.append_eq_nil_iff.mp ne
    rw [h,g]
  let x := (l++r).max ne
  have left : ∀ y ∈ l, y ≤ x := fun _ m =>
    List.le_max_of_mem (List.mem_append.mpr (.inl m))
  have right : ∀ y ∈ r, y ≤ x := fun _ m =>
    List.le_max_of_mem (List.mem_append.mpr (.inr m))
  have both : x ∈ l ∧ x ∈ r := by
    rcases List.mem_append.mp (List.max_mem ne) with m | m
    · exact ⟨m,must (by omega) vl vr right eq m⟩
    · exact ⟨must hl vr vl left eq.symm m,m⟩
  have lp := List.perm_cons_erase both.1
  have rp := List.perm_cons_erase both.2
  have el := sumPerm lp
  have er := sumPerm rp
  rw [List.sum_cons] at el er
  have eql := lp.length_eq
  have eqr := rp.length_eq
  rw [List.length_cons] at eql eqr
  have rest := unique (l := l.erase x) (r := r.erase x) (by omega) (by omega)
    (fun y m => vl y (List.erase_subset m)) (fun y m => vr y (List.erase_subset m))
    (by omega)
  exact lp.trans ((rest.cons x).trans rp.symm)
termination_by l.length
decreasing_by
  change (l.erase x).length < l.length
  have d := lp.length_eq
  rw [List.length_cons] at d
  omega

end Fixed.Four.Power
