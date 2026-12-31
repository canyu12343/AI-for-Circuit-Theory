import Std

/-!
An integer form of AM–GM.  The balancing step eliminates one argument at
the exact (integer) mean.  Scaling the original list by its length makes
that induction applicable without rounding.
-/
namespace Shift.Pareto

variable {ι : Type}

def total (xs : List ι) (f : ι → Nat) : Nat := (xs.map f).sum

@[simp] theorem total_nil (f : ι → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : ι) (xs : List ι) (f : ι → Nat) :
    total (x :: xs) f = f x + total xs f := by
  simp [total]

theorem total_const (xs : List ι) (c : Nat) : total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem total_mono (xs : List ι) {f g : ι → Nat} (h : ∀ i ∈ xs, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem total_scale (xs : List ι) (c : Nat) (f : ι → Nat) :
    total xs (fun i => c * f i) = c * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons, ih, total_cons, Nat.mul_add]

private theorem sum_upper {xs : List Nat} {k : Nat} (h : ∀ x ∈ xs, x ≤ k) :
    xs.sum ≤ xs.length * k := by
  have t := total_mono xs (f := id) (g := fun _ => k) h
  rw [total_const] at t
  simpa [total] using t

private theorem sum_lower {xs : List Nat} {k : Nat} (h : ∀ x ∈ xs, k ≤ x) :
    xs.length * k ≤ xs.sum := by
  have t := total_mono xs (f := fun _ => k) (g := id) h
  rw [total_const] at t
  simpa [total] using t

private theorem improves {x y k : Nat} (hx : x ≤ k) (hy : k ≤ y) :
    x*y ≤ k*(x+y-k) := by
  have a : x*y = x*k + x*(y-k) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [a, Nat.add_sub_assoc hy, Nat.mul_add, Nat.mul_comm k x]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hx) _

private theorem balance {n k : Nat} (xs : List Nat)
    (hl : xs.length = n) (hs : xs.sum = n*k) : xs.prod ≤ k^n := by
  induction n generalizing xs with
  | zero =>
    have h : xs = [] := List.length_eq_zero_iff.mp hl
    simp [h]
  | succ n ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [List.sum_cons, Nat.succ_mul] at hs
      rw [List.prod_cons, Nat.pow_succ, Nat.mul_comm (k^n)]
      by_cases e : x = k
      · subst x
        exact Nat.mul_le_mul_left _ (ih xs hl (by omega))
      have both : ∃ y ∈ xs, (x ≤ k ∧ k ≤ y) ∨ (y ≤ k ∧ k ≤ x) := by
        apply Classical.byContradiction
        intro hn
        by_cases hx : x ≤ k
        · have hle := sum_upper (xs := xs) (k := k) fun y hy =>
            Nat.le_of_not_gt fun h => hn ⟨y, hy, .inl ⟨hx, Nat.le_of_lt h⟩⟩
          rw [hl] at hle
          omega
        · have hge := sum_lower (xs := xs) (k := k) fun y hy =>
            Nat.le_of_not_gt fun h => hn ⟨y, hy, .inr ⟨Nat.le_of_lt h, by omega⟩⟩
          rw [hl] at hge
          omega
      obtain ⟨y, hy, h⟩ := both
      obtain ⟨l,r,rfl⟩ := List.append_of_mem hy
      have pair : x*y ≤ k*(x+y-k) := by
        rcases h with h | h
        · exact improves h.1 h.2
        · rw [Nat.mul_comm x y, Nat.add_comm x y]
          exact improves h.1 h.2
      have smaller := ih ((x+y-k) :: (l++r))
        (by simp only [List.length_append, List.length_cons] at *; omega)
        (by simp only [List.sum_append, List.sum_cons] at *; omega)
      rw [List.prod_cons, List.prod_append] at smaller
      rw [List.prod_append, List.prod_cons]
      calc
        x * (l.prod * (y * r.prod)) = x*y * (l.prod*r.prod) := by ac_rfl
        _ ≤ (k*(x+y-k)) * (l.prod*r.prod) := Nat.mul_le_mul_right _ pair
        _ ≤ k * k^n := by
          rw [Nat.mul_assoc k]
          exact Nat.mul_le_mul_left _ smaller

theorem prod_scale (xs : List ι) (c : Nat) (f : ι → Nat) :
    (xs.map (fun i => c * f i)).prod = c^xs.length * (xs.map f).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, Nat.pow_succ]
    ac_rfl

theorem integer_mean (xs : List ι) (f : ι → Nat) :
    xs.length ^ xs.length * (xs.map f).prod ≤ (total xs f)^xs.length := by
  rw [← prod_scale]
  exact balance _ (by simp) (total_scale xs xs.length f)

end Shift.Pareto
