import GtRow
import GpTightMenu

namespace Fixed.Tri.Sweep
open Ratios

variable {m w r l i j a x y : Nat} {N : Net} {f : Nat → Nat}

private theorem force_pair {d e : Nat} (large : 5*B m<x)
    (p : Mode x y d) (q : Mode a y e)
    (g : x+c=a ∨ a+c=x) (gap : d+2*c≤e ∨ e+2*c≤d)
    (left : 2*c<d) (right : 2*c<e) (u : d<B m) (v : e<B m)
    (small : y<2*x) : y+d=2*x ∧ y+e=2*a := by
  have e0 : 0<c := by decide
  unfold Mode at p q
  omega

/-- A sharp score bound for the last choice is sufficient. No
    assertion about the signs or the order of the earlier pairs is
    used here. -/
def LastScore (m i x : Nat) (f : Nat → Nat) :=
  optimal m i ≤ x ∧
  optimal m i + d m (f (2*i)) ≤ x + d m 0 ∧
  optimal m i + d m (f (2*i+1)) ≤ x + d m 0

def Frontier (m w r : Nat) : Prop :=
  optimal m m+1≤w ∧
  (w<2*optimal m (m-1) → optimal m (m-1)-d m 0≤r) ∧
  (w<2*(optimal m (m-1)-c) → optimal m (m-1)-d m 0+c≤r)

theorem Audit.frontier (g : Audit N m w r) (v : Allocated N m f)
    (last : i+1=m) (u : Width (N.X i) x)
    (z : Width (N.Y i) a) (t : Width (N.X (i+1)) y)
    (score : LastScore m i x f) : Frontier m w r := by
  have p := Provide.first_le m i
  unfold start at p
  have bn := B_pos m
  obtain ⟨s,s1,s2⟩ := score
  have big : 5*B m<x := by omega
  obtain ⟨h,b,c0⟩ := g.both v (by omega) u z t big
  have hi : 2*i<2*m := by omega
  have hj : 2*i+1<2*m := by omega
  have smallA := v.small _ hi
  have smallB := v.small _ hj
  have ne : f (2*i)≠f (2*i+1) := fun eq => by
    have := v.inject _ hi _ hj eq
    omega
  have me : 0<m := by omega
  have first := Tight.bottom me
  have d0 := d_pos m 0
  have c1 : 0<c := by decide
  have g1 := d_base m (f (2*i))
  have g2 := d_base m (f (2*i+1))
  have iso := d_distinct m ne
  have d1 := d_small smallA
  have d2 := d_small smallB
  unfold Frontier
  rw [show m-1=i by omega] at first ⊢
  by_cases sw : w<2*optimal m i
  · have py : 0<y := by
      have v1 := b.choice
      unfold Mode at v1
      omega
    have fit := width_le t py (g.atX (by omega))
    obtain ⟨a1,a2⟩ := force_pair big b.choice c0.choice h iso g1 g2 d1 d2 (by omega)
    obtain ⟨f1,w1⟩ := b.win a1
    have w2 := (c0.win a2).2
    have d3 := w1 (by omega)
    refine ⟨by omega,by omega,fun hsmall => ?_⟩
    have d4 := w2 (by omega)
    omega
  omega

#print axioms Audit.frontier
end Fixed.Tri.Sweep
