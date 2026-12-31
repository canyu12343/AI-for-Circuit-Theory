import GtSize
import GcAllocated

namespace Fixed.Tri.Sweep
open Build Ratios Low

variable {m w r l i j a x y : Nat} {N : Net} {f : Nat → Nat}

/-- The lower proof only needs nonnegative left exponents at the test
    roots. The other nodes may be permissive exact gates. -/
structure Audit (N : Net) (m w r : Nat) : Prop where
  run : N.Run Gate m
  has : N.Has m
  size : ∀ v, N.Hits m v → v.natAbs<2^w
  final : ∀ j<2*m, ∃ p q : Nat, q≤r ∧
    (EqAt p q (N.test j).left (N.test j).right (N.test j).last ∨
      EqAt p q (N.test j).right (N.test j).left (N.test j).last)

theorem audit (g : N.Run (Syntax l r) m) (ok : N.Has m)
    (size : ∀ v, N.Hits m v → v.natAbs<2^w) : Audit N m w r := by
  refine ⟨run_mono syntax_gate g,ok,size,?_⟩
  intro j hj
  rcases Nat.mod_two_eq_zero_or_one j with h|h
  · obtain ⟨i,rfl⟩ : ∃ i,j=2*i := ⟨j/2,by omega⟩
    obtain ⟨p,q,_,b,c⟩ := (g.even i (by omega)).2.2
    exact ⟨p,q,b,c⟩
  obtain ⟨i,rfl⟩ : ∃ i,j=2*i+1 := ⟨j/2,by omega⟩
  obtain ⟨p,q,_,b,c⟩ := (g.odd i (by omega)).2.2
  exact ⟨p,q,b,c⟩

theorem Audit.atX (g : Audit N m w r) (hi : i<m) :
    (N.X (i+1)).natAbs<2^w :=
  g.size _ (.inr (.inr (.inr (.inr (.inl ⟨i,hi,.inr (.inl rfl)⟩)))))

structure Result (x y d w r : Nat) : Prop where
  choice : Mode x y d
  win : y+d=2*x → y<w ∧ (w<2*x → x-d≤r)

theorem Audit.local_result (g : Audit N m w r) (a : Allocated N m f)
    (hj : j<2*m) (large : 3*B m<x)
    (u : Width (N.V j) x) (v : Width (N.X (j/2+1)) y) :
    Result x y (d m (f j)) w r := by
  obtain ⟨k,hk,e⟩ := a.names.2.2.2 j hj
  have test := g.run.edge hj
  have h := a.matchUp j hj
  have r0 := test_mode (a.small _ hj) hk test h u v e large
  refine ⟨r0.1,fun eq => ?_⟩
  have step := d_small (a.small _ hj)
  have fit := g.atX (i:=j/2) (by omega)
  have sm : (N.test j).left.natAbs<2^w :=
    g.size _ (.inr (.inr (.inr (.inr (.inr ⟨j,hj,.inl rfl⟩)))))
  exact ⟨width_lt (r0.2 eq) (by omega) fit,
    test_trade (a.small _ hj) hk large test h (g.final j hj) u v e eq sm⟩

theorem Audit.both (g : Audit N m w r) (v : Allocated N m f)
    (hi : i<m) (u : Width (N.X i) x) (z : Width (N.Y i) a)
    (endx : Width (N.X (i+1)) y) (big : 5*B m<x) :
    (x+c=a ∨ a+c=x) ∧ Result x y (d m (f (2*i))) w r ∧
    Result a y (d m (f (2*i+1))) w r := by
  have b0 := B₀_lt m
  have gap := linkGaps g.run g.has v.names hi u z (by omega)
  have c1 : c<B m := by unfold B c Q;omega
  refine ⟨gap,?_,?_⟩
  · exact g.local_result v (by omega) (by omega) (by rw [Net.Ve];exact u)
      (by rw [show 2*i/2=i by omega];exact endx)
  exact g.local_result v (by omega) (by omega) (by rw [Net.Vo];exact z)
    (by rw [show (2*i+1)/2=i by omega];exact endx)

#print axioms Audit.local_result
#print axioms Audit.both
end Fixed.Tri.Sweep
