import FgUniform

namespace FanIn.Sample
noncomputable section

variable {g d W a b q : Nat}

/-- Coefficient used before the collision count in the integer budget. -/
def charge (k R : Int) (q n c len : Nat) : Int :=
  (2*k+1)*(2*k+1) * ((n:Int)^c * ((len:Int) * (((q:Int)*R^4)*((q:Int)*R^4))))

theorem charge_nonneg (k R : Int) (q n c len : Nat) : 0 ≤ charge k R q n c len :=
  Int.mul_nonneg (sq_nonneg _) (Int.mul_nonneg
    (Int.pow_nonneg (Int.natCast_nonneg _))
    (Int.mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)))

/-- Finite conditional sampling theorem for actual staggered-window records.

Grid and Stage carry precisely the spacing, marginal and ordered-difference
tests. es is any finite list of legal assignments to at most four positions
including the empty assignment. m counts all records after c independent
translation lists of length n, before fixing the target. low and j budget
the number of residues rejected by the energy and work tests respectively.
The two numerical inequalities do not involve a collision count over records.
Every output target has a translate leading to a nonempty fiber with the
stated integer relative-accuracy bound. -/
theorem four_slots {ss : List (Stage g d W a b)} (h : Grid g d W a)
    {es : List (List Pin)} {n c : Nat} {k R m low j : Int}
    {slow : List (List Nat) → Nat → Prop}
    (hq : 0 < q) (hd : (g^d)^ss.length ∣ q)
    (hk : 0 < k) (hr : 1 ≤ R) (hm : 0 < m)
    (hR : ∀ s ∈ ss, (W:Int)*s.D ≤ R)
    (h₀ : [] ∈ es) (he : ∀ ps ∈ es, legal ss ps ∧ uses ps ≤ 4)
    (hs : ∀ zs ∈ draws q n c, number (List.range q) (slow zs) ≤ j)
    (mass : (n:Int)^c * (allRecords ss).length = m)
    (budget : charge k R q n c es.length * upper ss ≤ m*m*low * mult g d W ss.length)
    (cover : (q:Int)*(low+j)^n < (q:Int)^n) :
    ∃ zs ∈ draws q n c, ∃ ys ∈ samples (List.range q) n, ∀ t < q, ∃ y ∈ ys,
      ¬slow zs ((t+y)%q) ∧
      accurate q (allRecords ss) (evaluate (g^d)) es event (weight ss) k zs ((t+y)%q) := by
  apply sampler hq hk hm h₀ (by cases ss <;> rfl) rfl
    (fun e h' => event_mass (he e h').1)
    (fun e h' => weight_four (he e h').1 h.width hr hR (he e h').2)
    hs mass _ cover
  have hu := Int.mul_le_mul_of_nonneg_left (block_collision h ss hq hd)
    (charge_nonneg k R q n c es.length)
  apply Int.le_of_mul_le_mul_right _ (mult_pos h ss.length)
  apply Int.le_trans _ (Int.le_trans hu budget)
  apply Int.le_of_eq
  unfold charge collisionBudget
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

end
end FanIn.Sample
