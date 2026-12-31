import SqPrice
import SqGridPorts
import SingleReview
namespace Single.Square.Sparse
variable (G : Sparse)
def Independent (vs : List Nat) :=
  (∀ v ∈ vs, v < G.m) ∧ vs.Pairwise (fun a b => a ≠ b ∧ ¬ G.Adj a b)

theorem equiv {vs : List Nat} : G.Independent vs ↔ G.web.Independent vs := by
  constructor
  · rintro ⟨ok,p⟩
    refine ⟨ok,p.imp_of_mem ?_⟩
    intro a b ha hb ab
    exact ⟨ab.1,fun h => ab.2 ((G.adj_iff (ok a ha) (ok b hb)).mp h)⟩
  · rintro ⟨ok,p⟩
    refine ⟨ok,p.imp_of_mem ?_⟩
    intro a b ha hb ab
    exact ⟨ab.1,fun h => ab.2 ((G.adj_iff (ok a ha) (ok b hb)).mpr h)⟩

theorem largest :
    ∃ vs, G.Independent vs ∧ ∀ w, G.Independent w → w.length ≤ vs.length := by
  have bound (vs : List Nat) (h : G.Independent vs) : vs.length ≤ G.m := by
    have nd : vs.Nodup := h.2.imp (fun q => q.1)
    have sub : vs ⊆ List.range G.m := fun _ m => List.mem_range.mpr (h.1 _ m)
    simpa using nd.length_le_of_subset sub
  suffices ∀ k, (∀ vs, G.Independent vs → vs.length ≤ k) →
      ∃ vs, G.Independent vs ∧ ∀ w, G.Independent w → w.length ≤ vs.length from this _ bound
  intro k
  induction k with
  | zero =>
    intro a
    exact ⟨[],⟨by simp,List.Pairwise.nil⟩,a⟩
  | succ k ih =>
    intro a
    by_cases e : ∃ vs, G.Independent vs ∧ vs.length = k+1
    · obtain ⟨w,b,eq⟩ := e
      exact ⟨w,b,by rw [eq]; exact a⟩
    apply ih
    intro w b
    have c := a w b
    have ne : w.length ≠ k+1 := fun h => e ⟨w,b,h⟩
    omega

/-- A single positive odd target, polynomially many binary digits, at most two
    occurrences of any positive gap. Both decision equivalences use the same t. -/
theorem two_copies (free : G.Free) :
    ∃ t : List Nat, t.length = 2^G.depth ∧ 4*G.m ≤ t.length ∧ t.length < 8*G.m ∧
      (0<ds t ∧ ds t % 2=1 ∧ ds t < dot (9*t.length^4+1)) ∧
      t.Pairwise (fun i j => i+2 ≤ j ∨ j+2 ≤ i) ∧ Twice t ∧
      (∀ n (c : Circuit n) (o : Nat), o≤n → c.value o = ds t → G.depth ≤ c.level o) ∧
      (∀ p, (∃ vs, G.Independent vs ∧ p ≤ vs.length) ↔
        ∃ n, 1+n+p ≤ t.length ∧ Solves t G.depth n) ∧
      (∀ p, (∃ vs, G.Independent vs ∧ p ≤ vs.length) ↔
        ∃ n, 1+n+p ≤ t.length ∧ Builds t G.depth n) ∧
      (∀ n, Solves t G.depth n → ∃ vs, G.Independent vs ∧ t.length ≤ 1+n+vs.length) ∧
      (∃ vs, G.Independent vs ∧ (∀ w, G.Independent w → w.length ≤ vs.length) ∧
        ∃ n, t.length = 1+n+vs.length ∧ Builds t G.depth n ∧
          ∀ j, Solves t G.depth j → n≤j) := by
  obtain ⟨t,F,r,sz,lo,hi,_⟩ := G.realize_graph free
  refine ⟨t,sz,lo,hi,r.binary_size,r.spaced,r.twice,?_,?_,?_,?_,?_⟩
  · intro n c o h eq
    exact c.minimum_depth h r.spaced sz eq
  · intro p
    simp only [G.equiv]
    exact r.decision (k:=(4*G.m-1).log2) sz p
  · intro p
    simp only [G.equiv]
    exact r.decision_sync (k:=(4*G.m-1).log2) sz p
  · intro n h
    obtain ⟨vs,v,c⟩ := r.floor sz h
    exact ⟨vs,G.equiv.mpr v,c⟩
  · obtain ⟨vs,ind,maxi⟩ := G.largest
    exact ⟨vs,ind,maxi,r.price (k:=(4*G.m-1).log2) sz (G.equiv.mp ind)
      (fun u h => maxi u (G.equiv.mpr h))⟩

#print axioms two_copies
#print axioms Web.Realized.floor
#print axioms Web.Realized.ceiling
#print axioms Web.Realized.twice
#print axioms Single.SimpleGraph.main
#print axioms Single.SimpleGraph.exact_cost
end Single.Square.Sparse
