import SpMean

/-!
The list of events has doubling upper endpoints.  For one fixed template
the integer j denotes a terminal tuple in any fixed enumeration.  Its
hypothetical result y = evaluate j is the same at every event admitting
the tuple.  The eligible sets themselves may depend on the whole history.
-/
namespace Shift.Pareto

variable {ι τ : Type}

private theorem total_add (xs : List ι) (f g : ι → Nat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons, ih, total_cons, total_cons]
    ac_rfl

theorem total_swap (xs : List ι) (ts : List τ) (f : ι → τ → Nat) :
    total xs (fun i => total ts (f i)) = total ts (fun t => total xs (fun i => f i t)) := by
  induction xs with
  | nil =>
    simp only [total_nil]
    rw [total_const, Nat.mul_zero]
  | cons x xs ih =>
    simp only [total_cons]
    rw [ih, total_add]

theorem total_term {x : ι} {xs : List ι} (hx : x ∈ xs) (f : ι → Nat) :
    f x ≤ total xs f := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hx
  simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

private theorem total_indicator (xs : List ι) (p : ι → Bool) :
    total xs (fun i => if p i then 1 else 0) = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases h : p i = true <;> simp [ih, h, Nat.add_comm]

private theorem spread (M : ι → Nat) {y r : Nat} (xs : List ι)
    (grow : xs.Pairwise (fun i j => 2*M i ≤ M j))
    (within : ∀ i ∈ xs, y ≤ M i ∧ M i < 2^r*y) : xs.length ≤ r := by
  induction r generalizing y xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons i _ =>
      have h := within i (by simp)
      simp at h
      omega
  | succ r ih =>
    cases xs with
    | nil => simp
    | cons i xs =>
      obtain ⟨first, tail⟩ := List.pairwise_cons.mp grow
      have hi := (within i (by simp)).1
      refine Nat.succ_le_succ (ih (y := 2*y) xs tail ?_)
      intro j hj
      refine ⟨Nat.le_trans (Nat.mul_le_mul_left 2 hi) (first j hj), ?_⟩
      have b := (within j (by simp [hj])).2
      rw [Nat.pow_succ, Nat.mul_assoc] at b
      exact b

def inBand (T y M : Nat) : Bool := decide (y ≤ M ∧ M < T*y)

/-- Even at the boundaries, a fixed side value can occur in at most r
bands of ratio T at doubling record levels, when T ≤ 2^r. -/
theorem overlap (xs : List ι) (M : ι → Nat) {T r : Nat} (y : Nat)
    (grow : xs.Pairwise (fun i j => 2*M i ≤ M j)) (ht : T ≤ 2^r) :
    total xs (fun i => if inBand T y (M i) then 1 else 0) ≤ r := by
  rw [total_indicator]
  refine spread M (y := y) _ (grow.filter _) ?_
  intro i hi
  have b := (List.mem_filter.mp hi).2
  simp only [inBand, decide_eq_true_eq] at b
  exact ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.mul_le_mul_right y ht)⟩

/-- Cardinality of the admissible indices among 0,...,U−1. -/
def rankCard (U : Nat) (ok : Nat → Bool) : Nat :=
  ((List.range U).filter ok).length

def bandCard (T U : Nat) (evaluate : Nat → Nat) (M : Nat) : Nat :=
  rankCard U (fun j => inBand T (evaluate j) M)

theorem rank_le_band {T U M : Nat} (evaluate : Nat → Nat) (ok : Nat → Bool)
    (adm : ∀ j, j < U → ok j = true → evaluate j ≤ M ∧ M < T*evaluate j) :
    rankCard U ok ≤ bandCard T U evaluate M := by
  unfold bandCard rankCard
  rw [← total_indicator, ← total_indicator]
  apply total_mono
  intro j hj
  by_cases h : ok j = true
  · have b := adm j (List.mem_range.mp hj) h
    simp [h, inBand, b]
  · simp [h]

/-- A double count over all terminal tuples of one shape. -/
theorem one_template (xs : List ι) (M : ι → Nat) {T r : Nat}
    (U : Nat) (evaluate : Nat → Nat)
    (grow : xs.Pairwise (fun i j => 2*M i ≤ M j)) (ht : T ≤ 2^r) :
    total xs (fun i => bandCard T U evaluate (M i)) ≤ U*r := by
  have h : (fun i => bandCard T U evaluate (M i)) =
      (fun i => total (List.range U)
        (fun j => if inBand T (evaluate j) (M i) then 1 else 0)) := by
    funext i
    rw [total_indicator]
    rfl
  rw [h, total_swap]
  apply Nat.le_trans (m := total (List.range U) (fun _ => r))
  · exact total_mono _ fun j _ => overlap xs M (evaluate j) grow ht
  · simp [total_const]

end Shift.Pareto
