import FgCollision

/-!
A finite, exact conditional representation theorem.

xs is the uniform list of records; code is their arithmetic contribution.
es can index all assignments on up to four slots, including the empty
assignment. w e is the reciprocal probability of that assignment. The
integer k is the reciprocal of the allowed relative error. The translates
drawn here are subtracted, so to use positive additions store their negatives
modulo q. A trial may be excluded via the separate predicate slow zs.

Hypotheses budget, mass and cover are inequalities on integers. The sharper
probability estimates use smooth_markov and uncovered_bound on the same
sample spaces. There are no assumptions on high digits.
-/
namespace FanIn.Sample
noncomputable section
variable {α β : Type}

theorem one_smooth {q : Nat} {es : List β} {f : β → Nat → Int}
    (h : centered q es f) (n c : Nat) (hq : 0 < q) :
    ∃ zs ∈ draws q n c, energy q es (smooth q f zs) ≤ (n : Int)^c * energy q es f := by
  let t := (n : Int)^c * energy q es f
  have hh := smooth_energy h n c
  have he : tot (draws q n c) (fun zs => energy q es (smooth q f zs)) =
      ((draws q n c).length : Int) * t := by
    rw [hh, draws_length, Int.natCast_pow, Int.natCast_pow, Int.mul_assoc]
  apply Classical.byContradiction
  intro hn
  have ht : tot (draws q n c) (fun _ => t+1) ≤
      tot (draws q n c) (fun zs => energy q es (smooth q f zs)) := by
    apply tot_mono
    intro zs hz
    have hne : ¬energy q es (smooth q f zs) ≤ t := fun h' => hn ⟨zs,hz,h'⟩
    omega
  have hpos : (0:Int) < (draws q n c).length := by
    rw [draws_length, Int.natCast_pos]
    exact Nat.pow_pos (Nat.pow_pos hq)
  rw [tot_const, he, Int.mul_add, Int.mul_one] at ht
  omega

def collisionBudget (q : Nat) (xs : List α) (code : α → Nat) (es : List β) (B : Int) : Int :=
  (es.length : Int) * (((q : Int)*B)*((q : Int)*B)*collisions q xs code)

/-- One set of c smoothing lists and a single final list cover all targets.
Every selected residue has a nonempty fiber and all relative errors at most 1/k. -/
theorem sampler {q n c : Nat} {xs : List α} {code : α → Nat}
    {es : List β} {test : β → α → Prop} {w : β → Int} {k B m b j : Int} {e₀ : β}
    {slow : List (List Nat) → Nat → Prop}
    (hq : 0 < q) (hk : 0 < k) (hm : 0 < m)
    (h₀ : e₀ ∈ es) (hh : w e₀ = 1) (ha : test e₀ = fun _ => True)
    (hw : ∀ e ∈ es, w e * number xs (test e) = xs.length)
    (hb : ∀ e ∈ es, 0 ≤ w e ∧ w e ≤ B)
    (hs : ∀ zs ∈ draws q n c, number (List.range q) (slow zs) ≤ j)
    (mass : (n : Int)^c * xs.length = m)
    (budget : (2*k+1)*(2*k+1) * ((n : Int)^c * collisionBudget q xs code es B) ≤ m*m*b)
    (cover : (q : Int) * (b+j)^n < (q : Int)^n) :
    ∃ zs ∈ draws q n c, ∃ ys ∈ samples (List.range q) n, ∀ t < q, ∃ y ∈ ys,
      ¬slow zs ((t+y)%q) ∧ accurate q xs code es test w k zs ((t+y)%q) := by
  have hc := gap_centered (code := code) hq hw
  obtain ⟨zs,hz,hsm⟩ := one_smooth hc n c hq
  have hu := Int.le_trans hsm (Int.mul_le_mul_of_nonneg_left (gap_energy hc hb)
    (Int.pow_nonneg (Int.natCast_nonneg n)))
  let bad := fun x => excessive es (smooth q (gap q xs code test w) zs) (2*k+1) m x ∨ slow zs x
  have hn : number (List.range q) bad ≤ b+j := count_bad hm hu (hs zs hz) budget
  have hp := pow_mono (number_nonneg _ _) hn n
  have hf := Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg q)) cover
  obtain ⟨ys,hy,hcov⟩ := cover_all hf
  refine ⟨zs,hz,ys,hy,?_⟩
  intro t ht
  obtain ⟨y,hmem,hg⟩ := hcov t ht
  have hz' := valid_draw hz
  have hlen : (sums zs).length * (xs.length : Int) = m := by
    rw [sum_count zs (n := n) (fun l hl => (hz'.2 l hl).1),hz'.1,Int.natCast_pow,mass]
  exact ⟨y,hmem,fun h => hg (Or.inr h),
    good_law (Nat.mod_lt _ hq) hk hm hlen h₀ hh ha (fun h => hg (Or.inl h))⟩

end
end FanIn.Sample
