import FmPreserve

/-!
Finite realization from a purely numerical mixed-window schedule. All
dictionary entries, their powers, high digits and side reductions are
paid for. No shift or scalar outside the unit is a primitive operation.
-/
namespace FanIn.Mixed
open FanIn.Tail

variable {g initial : Nat} {book : List Entry} {ls : List Layer}

/-- The raw graph simultaneously realizes the answer and every eligible
pool entry. The low-digit equalities belong to the Pool conclusions. -/
theorem realize (hg : 2≤g) (ok : ∀ e∈book, e.ok g)
    (first : Stock book 0 initial) (plan : Scheduled g book initial ls) :
    ∃ net, Circuit g net ∧ net.length≤seedCost book+charge ls ∧
      Ready net (seedTime book+delay ls) (finish initial ls) ∧
      Pools g net (seedTime book+delay ls) ls := by
  obtain ⟨start,c,cap,cover⟩ := seed hg ok
  obtain ⟨out,n,h,e,x,p⟩ := stack hg c (cover _ _ first).basic cover plan
  exact ⟨out,e.legal,by rw [e.cost]; omega,x,p⟩

/-- Ordinary g-addition chain, in strictly increasing order from the
unit through the prescribed endpoint. The complete candidate pools
remain available at the same deadline after deduplication. -/
theorem chain_with_pools (hg : 2≤g) (ok : ∀ e∈book, e.ok g)
    (first : Stock book 0 initial) (plan : Scheduled g book initial ls) :
    ∃ chain, chain.length≤seedCost book+charge ls ∧
      Strict g (seedTime book+delay ls) (finish initial ls) chain ∧
      Pools g chain (seedTime book+delay ls) ls := by
  obtain ⟨net,c,bound,h,pools⟩ := realize hg ok first plan
  obtain ⟨chain,small,legal,cut⟩ := normalize_keep c h
  exact ⟨chain,Nat.le_trans small bound,legal,plan.preserve hg pools cut⟩

theorem addition_chain (hg : 2≤g) (ok : ∀ e∈book, e.ok g)
    (first : Stock book 0 initial) (plan : Scheduled g book initial ls) :
    ∃ chain, chain.length≤seedCost book+charge ls ∧
      Strict g (seedTime book+delay ls) (finish initial ls) chain := by
  obtain ⟨chain,bound,legal,_⟩ := chain_with_pools hg ok first plan
  exact ⟨chain,bound,legal⟩

/-- Bound in aggregate slot/group form with arbitrary arity. -/
theorem size_depth (hg : 2≤g) (ok : ∀ e∈book, e.ok g)
    (first : Stock book 0 initial) (plan : Scheduled g book initial ls) :
    ∃ chain, (g-1)*chain.length+groups ls ≤
        (g-1)*(seedCost book+paths ls+preliminary ls)+positions ls ∧
      Strict g (seedTime book+paths ls+overhead ls) (finish initial ls) chain := by
  obtain ⟨chain,bound,legal⟩ := addition_chain hg ok first plan
  have paid := Nat.mul_le_mul_left (g-1) bound
  have tot := plan.size
  rw [Nat.mul_add] at paid tot
  rw [depth_account] at legal
  refine ⟨chain,?_,?_⟩
  · rw [Nat.mul_add,Nat.mul_add]
    omega
  · rw [Nat.add_assoc]
    exact legal

end FanIn.Mixed
