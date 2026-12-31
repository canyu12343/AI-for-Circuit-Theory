import FgRisk

namespace FanIn.Sample
noncomputable section
variable {g d W a b q : Nat}

/-- Exact weighted energy estimate. The modulus need not be a power. -/
theorem record_energy {ss : List (Stage g d W a b)} (h : Grid g d W a)
    {es : List (List Pin)} {k R : Int} (n c : Nat)
    (hq : 0 < q) (hd : (g^d)^ss.length ∣ q)
    (hr : 1 ≤ R) (hR : ∀ s ∈ ss, (W:Int)*s.D ≤ R)
    (he : ∀ ps ∈ es, legal ss ps ∧ uses ps ≤ 4) :
    mult g d W ss.length * ((2*k+1)*(2*k+1) * ((n:Int)^c *
        energy q es (gap q (allRecords ss) (evaluate (g^d)) event (weight ss)))) ≤
      charge k R q n c es.length * upper ss := by
  have hc := gap_centered (code := evaluate (g^d)) hq
      (fun ps hp => event_mass (he ps hp).1)
  have hg := gap_energy hc (fun e h' => weight_four (he e h').1 h.width hr hR (he e h').2)
  have hz := Int.le_of_lt (mult_pos h ss.length)
  have he1 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_left hg (Int.pow_nonneg (Int.natCast_nonneg n) (m:=c)))
      (sq_nonneg (2*k+1))) hz
  have he2 := Int.mul_le_mul_of_nonneg_left (block_collision h ss hq hd)
    (charge_nonneg k R q n c es.length)
  apply Int.le_trans he1
  apply Int.le_trans _ he2
  apply Int.le_of_eq
  unfold charge
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Risk bound for the entire random construction, simultaneously over all
targets. Divide by the prefactors and by (q^n)^(c+1) for probabilities. -/
theorem four_slot_risk {ss : List (Stage g d W a b)} (h : Grid g d W a)
    {es : List (List Pin)} {n c : Nat} {k R m low j : Int}
    {slow : List (List Nat) → Nat → Prop}
    (hq : 0 < q) (hd : (g^d)^ss.length ∣ q)
    (hk : 0 < k) (hl : 0 ≤ low) (hj : 0 ≤ j) (hr : 1 ≤ R) (hm : 0 < m)
    (hR : ∀ s ∈ ss, (W:Int)*s.D ≤ R)
    (h₀ : [] ∈ es) (he : ∀ ps ∈ es, legal ss ps ∧ uses ps ≤ 4)
    (hs : ∀ zs ∈ draws q n c, number (List.range q) (slow zs) ≤ j)
    (mass : (n:Int)^c * (allRecords ss).length = m)
    : mult g d W ss.length * (m*m*low *
      risk q n c (allRecords ss) (evaluate (g^d)) es event (weight ss) k slow) ≤
      ((q:Int)^n)^c * ((q:Int)^n * (charge k R q n c es.length * upper ss) +
      mult g d W ss.length * (m*m*low * (q*(low+j)^n))) := by
  have ht := risk_energy (code := evaluate (g^d))
    hq hk hm hl hj h₀ (by cases ss <;> rfl) rfl
    (fun e h' => event_mass (he e h').1) hs mass
  have hc := record_energy (k:=k) h n c hq hd hr hR he
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left ht (Int.le_of_lt (mult_pos h ss.length)))
  rw [Int.mul_left_comm (mult g d W ss.length),Int.mul_add (mult g d W ss.length),
      Int.mul_left_comm (mult g d W ss.length)]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.pow_nonneg (Int.pow_nonneg (Int.natCast_nonneg _)))
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left hc
      (Int.pow_nonneg (Int.natCast_nonneg _))) (Int.le_refl _)
end
end FanIn.Sample
