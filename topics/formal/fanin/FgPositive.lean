import FgRecover

namespace FanIn.Sample
noncomputable section
variable {g d W a b q : Nat}

/-- One common family works at every target, in the arithmetic sign convention
of an addition circuit. Pin counts use full records, not distinct residues. -/
theorem positive_sampler {ss : List (Stage g d W a b)} (h : Grid g d W a)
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
      accurate q (allRecords ss) (evaluate (g^d)) es event (weight ss) k zs ((t+y)%q) ∧
      ∃ r ∈ allRecords ss, ∃ rs, produced q (ys::zs) rs ∧ rs.length=c+1 ∧
        (evaluate (g^d) r + rs.sum)%q=t := by
  obtain ⟨zs,hz,ys,hy,hcov⟩ :=
    four_slots h hq hd hk hr hm hR h₀ he hs mass budget cover
  refine ⟨zs,hz,ys,hy,?_⟩
  intro t ht
  obtain ⟨y,hm',hn,ha⟩ := hcov t ht
  exact ⟨y,hm',hn,ha,realize_target ht hz hy hm' ha⟩
end
end FanIn.Sample
