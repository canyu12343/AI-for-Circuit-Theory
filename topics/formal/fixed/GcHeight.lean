import GcAllocated
namespace Fixed.Tri
open Ratios Low Build
open Probes (Block)

inductive Depth : Nat → Int → Prop
  | root {d} : Depth d 1
  | next {d x y z} : Depth d x → Depth d y → Gate x y z → Depth (d+1) z

variable {m i j t a : Nat} {v x y z : Int} {N : Net}

theorem Depth.few (g : Depth a v) : Short v (2^a) := by
  induction g with
  | root => exact Few.one.short (Nat.two_pow_pos _)
  | next _ _ g ha hb =>
    obtain ⟨k,u,h⟩:=ha
    obtain ⟨l,e,z⟩:=hb
    rw [Nat.pow_succ,Nat.mul_two]
    exact (Few.join g h z).short (by omega)

theorem minimum_depth (ht : t<4*m+15) (g : Depth a (C m t)) : 3≤a := by
  by_cases q : 3≤a
  · exact q
  have w:=Nat.pow_le_pow_right (n:=2) (by decide) (show a≤2 by omega)
  exact (notShort (cal_sp ht).far (by simp [cal];omega) rfl g.few).elim

theorem Depth.more (g : Depth a v) : Depth (a+1) v := by
  induction g with
  | root => exact .root
  | next _ _ q u r => exact .next u r q

theorem unitD (e : RealGate 1 1 v) : Depth 1 v := .next .root .root e.gate

theorem threeD {H : Block} {u : Int} (p : Test RealGate H x y z u)
    (a : Depth 1 x) (b : Depth 1 y) (c : Depth 1 z) (d : Depth 1 u)
    (hit : H.uses v) : Depth 3 v := by
  have l := Depth.next a b p.1.gate
  have r := Depth.next c d p.2.1.gate
  rcases hit with rfl|rfl|rfl
  · exact l.more
  · exact r.more
  exact Depth.next l r p.2.2.gate

theorem panelD {A : Panel} (p : A.Run RealGate x) (a : Depth 1 x)
    (hit : A.Hits v) : Depth 3 v := by
  have l := Depth.next a (unitD p.one) p.l.gate
  have q := Depth.next (unitD p.two) (unitD p.three) p.r.gate
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (unitD p.one).more.more
  · exact (unitD p.two).more.more
  · exact (unitD p.three).more.more
  · exact l.more
  · exact q.more
  exact Depth.next l q p.o.gate

theorem height (g : N.Run RealGate m) (hit : N.Hits m v) : Depth 3 v := by
  have R := Depth.next (unitD (g.source 0 (by omega))) (unitD (g.source 1 (by omega))) g.shared.gate
  have X (i) (l : i≤m) : Depth 1 (N.X i) := by
    cases i with
    | zero => rw [g.beginX];exact unitD (g.source _ (by omega))
    | succ i => exact unitD (g.newX i l)
  rcases hit with rfl|rfl|⟨i,hi,rfl⟩|⟨i,hi,h⟩|⟨i,hi,h⟩|⟨j,hj,h⟩
  · exact .root
  · exact R.more
  · exact (unitD (g.source _ hi)).more.more
  · exact panelD (g.install _ hi) (unitD (g.source _ (op_range hi))) h
  · have y := unitD (g.newY _ hi)
    have l := Depth.next (X i (by omega)) y (g.pair _ hi).gate
    rcases h with rfl|rfl|rfl|rfl
    · exact y.more.more
    · exact (X _ hi).more.more
    · exact l.more
    exact Depth.next R l (g.lock _ hi).gate
  rcases Nat.mod_two_eq_zero_or_one j with p|p
  · obtain ⟨i,rfl⟩ : ∃ i, j=2*i := ⟨j/2,by omega⟩
    exact threeD (g.even i (by omega)) (X i (by omega)) (X i (by omega))
      (X _ (by omega)) (unitD (g.source _ (by omega))) h
  obtain ⟨i,rfl⟩ : ∃ i, j=2*i+1 := ⟨j/2,by omega⟩
  have y := unitD (g.newY i (by omega))
  exact threeD (g.odd i (by omega)) y y (X _ (by omega)) (unitD (g.source _ (by omega))) h

end Fixed.Tri
