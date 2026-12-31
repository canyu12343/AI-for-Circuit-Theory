import FgPositive

namespace FanIn.Sample
noncomputable section
variable {α β : Type}

/-- A charged exceptional set can absorb the entire cost of an unlucky trial.
The other trials pay only their deterministic combinatorial upper bound. -/
theorem split_charge {t a b r u : Int} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hr : r ≤ u) (small : a ≤ t → r ≤ b) :
    t*r ≤ u*a + t*b := by
  rcases Int.le_total a t with h|h
  · have he := Int.mul_le_mul_of_nonneg_left (small h) ht
    have hz := Int.mul_nonneg hu ha
    omega
  · have he := Int.mul_le_mul_of_nonneg_left hr ht
    have hg := Int.mul_le_mul_of_nonneg_left h hu
    rw [Int.mul_comm u t] at hg
    have hz := Int.mul_nonneg ht hb
    omega

theorem number_mono {xs : List α} {f g : α → Prop}
    (h : ∀ x ∈ xs, f x → g x) : number xs f ≤ number xs g := by
  apply tot_mono
  intro x hx
  by_cases hh : f x
  · rw [flag_true hh, flag_true (h x hx hh)]
    omega
  · rw [flag_false hh]
    apply flag_nonneg

def rejected (q : Nat) (xs : List α) (code : α → Nat) (es : List β)
    (test : β → α → Prop) (w : β → Int) (k : Int)
    (slow : List (List Nat) → Nat → Prop) (zs : List (List Nat)) (x : Nat) : Prop :=
    ¬(¬slow zs x ∧ accurate q xs code es test w k zs x)

theorem bad_trials {q n c : Nat} {xs : List α} {code : α → Nat}
    {es : List β} {test : β → α → Prop} {w : β → Int} {k m b j : Int} {e₀ : β}
    {slow : List (List Nat) → Nat → Prop} {zs : List (List Nat)}
    (hk : 0 < k) (hm : 0 < m)
    (h₀ : e₀ ∈ es) (hh : w e₀ = 1) (ha : test e₀ = fun _ => True)
    (hz : zs ∈ draws q n c)
    (hs : number (List.range q) (slow zs) ≤ j)
    (mass : (n : Int)^c * xs.length = m)
    (h : (2*k+1)*(2*k+1) * energy q es (smooth q (gap q xs code test w) zs) ≤ m*m*b) :
    number (List.range q) (rejected q xs code es test w k slow zs) ≤ b+j := by
  have hz' := valid_draw hz
  have hlen : (sums zs).length * (xs.length : Int) = m := by
    rw [sum_count zs (n := n) (fun l hl => (hz'.2 l hl).1),hz'.1,Int.natCast_pow,mass]
  apply Int.le_trans _ (count_bad hm (Int.le_refl _) hs h)
  apply number_mono
  intro x hx he
  apply Classical.byContradiction
  intro hd
  have hn := not_or.mp hd
  exact he ⟨hn.2,good_law (List.mem_range.mp hx) hk hm hlen h₀ hh ha hn.1⟩

/-- Number of complete palettes on which at least one target has no passing trial.
Palettes with repeated residues are counted with their full ordered multiplicities. -/
def risk (q n c : Nat) (xs : List α) (code : α → Nat) (es : List β)
    (test : β → α → Prop) (w : β → Int) (k : Int)
    (slow : List (List Nat) → Nat → Prop) : Int :=
  tot (draws q n c) (fun zs =>
    number (samples (List.range q) n)
      (uncovered q (rejected q xs code es test w k slow zs)))

theorem risk_energy {q n c : Nat} {xs : List α} {code : α → Nat}
    {es : List β} {test : β → α → Prop} {w : β → Int} {k m b j : Int} {e₀ : β}
    {slow : List (List Nat) → Nat → Prop}
    (hq : 0 < q) (hk : 0 < k) (hm : 0 < m) (hb : 0 ≤ b) (hj : 0 ≤ j)
    (h₀ : e₀ ∈ es) (hh : w e₀ = 1) (ha : test e₀ = fun _ => True)
    (hw : ∀ e ∈ es, w e * number xs (test e) = xs.length)
    (hs : ∀ zs ∈ draws q n c, number (List.range q) (slow zs) ≤ j)
    (mass : (n : Int)^c * xs.length = m) :
    m*m*b * risk q n c xs code es test w k slow ≤
      ((q:Int)^n)^c * ((q:Int)^n * ((2*k+1)*(2*k+1) *
        ((n:Int)^c * energy q es (gap q xs code test w))) +
      m*m*b * (q*(b+j)^n)) := by
  let f := gap q xs code test w
  have hc := gap_centered (code := code) hq hw
  have hv := smooth_energy hc n c
  have hlen : ((draws q n c).length:Int)=((q:Int)^n)^c := by
    rw [draws_length,Int.natCast_pow,Int.natCast_pow]
  have hstep (zs : List (List Nat)) (hz : zs ∈ draws q n c) :
      m*m*b * number (samples (List.range q) n)
        (uncovered q (rejected q xs code es test w k slow zs)) ≤
        (q:Int)^n * ((2*k+1)*(2*k+1)*energy q es (smooth q f zs)) +
        m*m*b * (q*(b+j)^n) := by
    refine split_charge (Int.mul_nonneg (sq_nonneg _) hb)
      (Int.mul_nonneg (sq_nonneg _) (energy_pos _ _ _))
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (Int.add_nonneg hb hj)))
      (Int.pow_nonneg (Int.natCast_nonneg _)) ?_ ?_
    · simpa using number_max (samples (List.range q) n)
         (uncovered q (rejected q xs code es test w k slow zs))
    · intro he
      have hr := bad_trials hk hm h₀ hh ha hz (hs zs hz) mass he
      exact Int.le_trans (uncovered_bound _ _ _) (Int.mul_le_mul_of_nonneg_left
        (pow_mono (number_nonneg _ _) hr n) (Int.natCast_nonneg _))
  unfold risk
  rw [← tot_lmul]
  apply Int.le_trans (tot_mono hstep)
  rw [tot_add, tot_const, hlen, tot_lmul, tot_lmul]
  unfold f
  rw [hv]
  apply Int.le_of_eq
  rw [Int.mul_add (((q:Int)^n)^c)]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

end
end FanIn.Sample
