import GcSlack
namespace Fixed.Tri
open Ratios Low Provide
variable {m i x x' y j k : Nat} {N : Net} {f : Nat → Nat}

theorem shrink (h0 : 0<c) (e : x+c=x' ∨ x'+c=x)
    (large : 4*B m<x) (hj : 2*c<j) (hk : 2*c<k)
    (sj : j<B m) (sk : k<B m) (diff : j+2*c≤k ∨ k+2*c≤j)
    (p : Mode x y j) (q : Mode x' y k) (bad : y≤2*x) :
    y+j=2*x ∧ y+k=2*x' ∧ (j+2*c=k ∨ k+2*c=j) := by
  unfold Mode at p q
  omega

structure Step (N : Net) (m i x x' y j k : Nat) : Prop where
  near : x+c=x' ∨ x'+c=x
  low : y≤2*x →
    y+d m j=2*x ∧ y+d m k=2*x' ∧ (d m j+2*c=d m k ∨ d m k+2*c=d m j) ∧
      Dyadic (N.X (i+1)) (F y)
  penalty : 4*x≤2*y+d m j+d m k+2*c

theorem step (g : N.Run Gate m) (ok : N.Has m) (a : Allocated N m f)
    (hi : i<m) (r : Width (N.X i) x) (s : Width (N.Y i) x') (t : Width (N.X (i+1)) y)
    (large : 4*B m<x) : Step N m i x x' y (f (2*i)) (f (2*i+1)) := by
  have e := linkGaps g ok a.names hi r s (by have := B₀_lt m;omega)
  have u : c<B m := by unfold c B Q;omega
  have b : 2*i<2*m := by omega
  have h : 2*i+1<2*m := by omega
  obtain ⟨j,hj,v⟩ := a.names.2.2.2 _ b
  obtain ⟨k,hk,w⟩ := a.names.2.2.2 _ h
  have m1 := test_mode (a.small _ b) hj (g.even _ hi) (a.matchUp _ b) r t v (by omega)
  have m2 := test_mode (a.small _ h) hk (g.odd _ hi) (a.matchUp _ h) s t w (by omega)
  have ne : f (2*i) ≠ f (2*i+1) := fun z =>
    Nat.ne_of_lt (Nat.lt_succ_self _) (a.inject _ b _ h z)
  have d := d_distinct m ne
  have l := shrink (by decide) e large (d_base _ _) (d_base _ _)
    (d_small (a.small _ b)) (d_small (a.small _ h)) d m1.1 m2.1
  refine ⟨e,fun p=>⟨(l p).1,(l p).2.1,(l p).2.2,m1.2 (l p).1⟩,?_⟩
  by_cases p : y≤2*x
  · have := l p;omega
  omega
end Fixed.Tri
