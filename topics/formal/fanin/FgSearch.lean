import FgWork
namespace FanIn.Sample
noncomputable section
variable {g d W a b q : Nat}

/-- Combined finite sampling theorem with an arithmetic search budget. -/
theorem capped_sampler {ss : List (Stage g d W a b)} (h : Grid g d W a)
    {es : List (List Pin)} {n c : Nat} {k R m low j : Int}
    {cap : Int}
    (hq : 0 < q) (hd : (g^d)^ss.length ∣ q)
    (hk : 0 < k) (hr : 1 ≤ R) (hm : 0 < m)
    (hR : ∀ s ∈ ss, (W:Int)*s.D ≤ R)
    (h₀ : [] ∈ es) (he : ∀ ps ∈ es, legal ss ps ∧ uses ps ≤ 4)
    (ht : 0 ≤ cap) (hw : work q n c ss < (cap+1)*(j+1))
    (mass : (n:Int)^c * (allRecords ss).length = m)
    (budget : charge k R q n c es.length * upper ss ≤ m*m*low * mult g d W ss.length)
    (cover : (q:Int)*(low+j)^n < (q:Int)^n) :
    ∃ zs ∈ draws q n c, ∃ ys ∈ samples (List.range q) n, ∀ t < q, ∃ y ∈ ys,
      visits ss (sums zs) ((t+y)%q) ≤ cap ∧
      accurate q (allRecords ss) (evaluate (g^d)) es event (weight ss) k zs ((t+y)%q) ∧
      ∃ r ∈ allRecords ss, ∃ rs, produced q (ys::zs) rs ∧ rs.length=c+1 ∧
        (evaluate (g^d) r + rs.sum)%q=t := by
  have hs := fun zs hz => over_bound ss h.base hd (zs := zs) hz ht hw
  obtain ⟨zs,hz,ys,hy,hcov⟩ :=
    positive_sampler (slow := over ss cap) h hq hd hk hr hm hR h₀ he hs mass budget cover
  refine ⟨zs,hz,ys,hy,?_⟩
  intro t h0
  obtain ⟨y,hy',hn,ha,hh⟩ := hcov t h0
  exact ⟨y,hy',Int.le_of_not_gt hn,ha,hh⟩

/-- How many ordered choices of the c+1 lists can fail for any target? -/
theorem capped_risk {ss : List (Stage g d W a b)} (h : Grid g d W a)
    {es : List (List Pin)} {n c : Nat} {k R m low j : Int}
    {cap : Int}
    (hq : 0 < q) (hd : (g^d)^ss.length ∣ q)
    (hk : 0 < k) (hl : 0 ≤ low) (hj : 0 ≤ j) (hr : 1 ≤ R) (hm : 0 < m)
    (hR : ∀ s ∈ ss, (W:Int)*s.D ≤ R)
    (h₀ : [] ∈ es) (he : ∀ ps ∈ es, legal ss ps ∧ uses ps ≤ 4)
    (ht : 0 ≤ cap) (hw : work q n c ss < (cap+1)*(j+1))
    (mass : (n:Int)^c * (allRecords ss).length = m)
    : mult g d W ss.length * (m*m*low *
      risk q n c (allRecords ss) (evaluate (g^d)) es event (weight ss) k (over ss cap)) ≤
      ((q:Int)^n)^c * ((q:Int)^n * (charge k R q n c es.length * upper ss) +
      mult g d W ss.length * (m*m*low * (q*(low+j)^n))) := by
  apply four_slot_risk h hq hd hk hl hj hr hm hR h₀ he _ mass
  exact fun _ hz => over_bound ss h.base hd hz ht hw
end
end FanIn.Sample
