import SpCover

/-!
The integer rank bound used in the size–depth trade-off.  This file
checks the double counting, type weighting, and arithmetic–geometric
mean steps.  It does not construct the circuit traversal.
-/
namespace Shift.Pareto

variable {ι τ : Type}

private theorem weighted_bound (events : List ι) (tags : List τ)
    (M : ι → Nat) (tag : ι → τ) (weight tuples : τ → Nat)
    (evaluate : τ → Nat → Nat) (ok : ι → Nat → Bool) {T r : Nat}
    (grow : events.Pairwise (fun i j => 2*M i ≤ M j)) (ht : T ≤ 2^r)
    (seen : ∀ i ∈ events, tag i ∈ tags)
    (adm : ∀ i ∈ events, ∀ j, j < tuples (tag i) → ok i j = true →
        evaluate (tag i) j ≤ M i ∧ M i < T*evaluate (tag i) j) :
    total events (fun i => weight (tag i) * rankCard (tuples (tag i)) (ok i))
      ≤ total tags (fun t => weight t * (tuples t * r)) := by
  let z (i : ι) (t : τ) := weight t * bandCard T (tuples t) (evaluate t) (M i)
  apply Nat.le_trans (m := total events (fun i => total tags (z i)))
  · apply total_mono
    intro i hi
    apply Nat.le_trans _ (total_term (seen i hi) (z i))
    exact Nat.mul_le_mul_left _ (rank_le_band _ _ (adm i hi))
  · rw [total_swap]
    apply total_mono
    intro t _
    dsimp [z]
    rw [total_scale]
    exact Nat.mul_le_mul_left _ (one_template _ _ _ _ grow ht)

private theorem prod_fuse (xs : List ι) (f g h : ι → Nat)
    (eq : ∀ x ∈ xs, f x * g x = h x) :
    (xs.map f).prod * (xs.map g).prod = (xs.map h).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← eq x (by simp), ← ih (fun u hu => eq u (by simp [hu]))]
    ac_rfl

/-- The templates in tags have at most m terminals and prefix lengths
at most D.  The hypothesis kraft is the finite prefix inequality in
integer units.  Terminal indices are base N, hence each tuple of a type
t has a fixed index below N^(arity t).  Different histories can impose
different legal subsets ok.  A tuple admitted at i must evaluate in the
indicated band under a common evaluator for its type.

Taking logarithms for nonempty admissible sets gives the saving
h log h, where h is events.length.  All estimates here are exact on
natural numbers, including the empty event list. -/
theorem rank_product (events : List ι) (tags : List τ)
    (M : ι → Nat) (tag : ι → τ) (bits arity : τ → Nat)
    (evaluate : τ → Nat → Nat) (ok : ι → Nat → Bool)
    {T r N D m : Nat} (hn : 0 < N)
    (grow : events.Pairwise (fun i j => 2*M i ≤ M j)) (ht : T ≤ 2^r)
    (seen : ∀ i ∈ events, tag i ∈ tags)
    (size : ∀ t ∈ tags, bits t ≤ D ∧ arity t ≤ m)
    (kraft : total tags (fun t => 2^(D-bits t)) ≤ 2^D)
    (adm : ∀ i ∈ events, ∀ j, j < N^arity (tag i) → ok i j = true →
        evaluate (tag i) j ≤ M i ∧ M i < T*evaluate (tag i) j) :
    events.length ^ events.length *
      (events.map fun i => rankCard (N^arity (tag i)) (ok i)).prod ≤
    r ^ events.length * (events.map fun i => 2^bits (tag i) * N^arity (tag i)).prod := by
  let C := 2^D * N^m
  let weight := fun t => 2^(D-bits t) * N^(m-arity t)
  let F := fun i => rankCard (N^arity (tag i)) (ok i)
  let base := fun i => 2^bits (tag i) * N^arity (tag i)
  let term := fun i => weight (tag i) * F i
  have point : ∀ t ∈ tags,
      weight t * (N^arity t * r) = (N^m*r) * 2^(D-bits t) := by
    intro t hm
    dsimp [weight]
    rw [Nat.mul_assoc, ← Nat.mul_assoc (N^(m-arity t)), Nat.pow_sub_mul_pow N (size t hm).2]
    ac_rfl
  have mass : total events term ≤ C*r := by
    apply Nat.le_trans (weighted_bound events tags M tag weight (fun t => N^arity t)
      evaluate ok grow ht seen adm)
    apply Nat.le_trans (m := total tags (fun t => (N^m*r) * 2^(D-bits t)))
    · exact total_mono _ fun t hm => Nat.le_of_eq (point t hm)
    · rw [total_scale]
      apply Nat.le_trans (Nat.mul_le_mul_left _ kraft)
      exact Nat.le_of_eq (by dsimp [C]; ac_rfl)
  have clear : (events.map term).prod * (events.map base).prod =
      C^events.length * (events.map F).prod := by
    rw [← prod_scale]
    apply prod_fuse
    intro i hi
    obtain ⟨ha, hb⟩ := size _ (seen i hi)
    dsimp [term, base, weight, C]
    calc
      _ = ((2^(D-bits (tag i)) * 2^bits (tag i)) *
            (N^(m-arity (tag i)) * N^arity (tag i))) * F i := by ac_rfl
      _ = _ := by rw [Nat.pow_sub_mul_pow _ ha, Nat.pow_sub_mul_pow _ hb]
  have g := Nat.mul_le_mul_right (events.map base).prod
    (Nat.le_trans (integer_mean events term) (Nat.pow_le_pow_left mass events.length))
  rw [Nat.mul_assoc, clear, Nat.mul_pow C r] at g
  apply Nat.le_of_mul_le_mul_left (c := C^events.length) _ (Nat.pow_pos
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hn)))
  change C^events.length * (events.length^events.length * (events.map F).prod) ≤
    C^events.length * (r^events.length * (events.map base).prod)
  rw [Nat.mul_left_comm, ← Nat.mul_assoc (C^events.length) (r^events.length)]
  exact g

#print axioms overlap
#print axioms one_template
#print axioms integer_mean
#print axioms rank_product
end Shift.Pareto
