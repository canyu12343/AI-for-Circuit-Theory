import FgPairs
namespace FanIn.Sample
noncomputable section

/-- A list of moduli, with repetitions, describing the lookahead to the next slot. -/
def potential (ks : List Nat) (x y : Nat) : Int :=
  tot ks fun k => (k : Int) * eqmod k x y

/-- Ordered pairs giving a prescribed congruence. -/
def matchesAt (xs : List Nat) (q x y : Nat) : Int :=
  pairs xs fun u v => eqmod q (x+u) (y+v)

def localBound (b : Nat) (ks xs : List Nat) (K : Int) : Prop :=
  ∀ x y k, k ∈ ks →
    (b : Int)*k * matchesAt xs (b*k) x y ≤
      (b : Int)*xs.length*((k : Int)*eqmod (b*k) x y) + K*potential ks x y

def stepCost (b : Nat) (ks xs : List Nat) (K : Int) : Int :=
  (b : Int)*xs.length + (ks.length : Int)*K

theorem potential_nonneg (ks : List Nat) (x y : Nat) : 0 ≤ potential ks x y :=
  tot_nonneg fun k _ => Int.mul_nonneg (Int.natCast_nonneg k) (eqmod_nonneg _ _ _)

theorem back_step (ks : List Nat) (b x y : Nat) :
    eqmod b x y * potential ks (x/b) (y/b) =
     tot ks (fun k => (k : Int) * eqmod (b*k) x y) := by
  unfold potential
  rw [← tot_lmul]
  apply tot_congr
  intro k _
  rw [eqmod_mul]
  grind

theorem transfer {b : Nat} {ks xs : List Nat} {K : Int}
    (h : localBound b ks xs K) (x y : Nat) :
    (b : Int) * pairs xs (fun u v => eqmod b (x+u) (y+v) *
       potential ks ((x+u)/b) ((y+v)/b)) ≤ stepCost b ks xs K * potential ks x y := by
  simp only [back_step, pairs_tot, pairs_lmul]
  rw [← tot_lmul, stepCost, Int.add_mul, Int.mul_assoc (ks.length : Int)]
  unfold potential
  rw [← tot_lmul, ← tot_const ks (K * _), ← tot_add]
  apply tot_mono
  intro k hk
  have hc := h x y k hk
  have h0 := eqmod_mono (Nat.dvd_mul_left k b) x y
  have h1 := Int.mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg k)
  have h2 := Int.mul_le_mul_of_nonneg_left h1
    (Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg xs.length))
  rw [← Int.mul_assoc]
  exact Int.le_trans hc (Int.add_le_add_right h2 _)

end
end FanIn.Sample
