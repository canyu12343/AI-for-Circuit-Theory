import FgLine
namespace Fixed.Low
open Ratios

variable {i j k : Axis} {p q u v s t a b c h r : Shift} {n : Nat}

private theorem counts (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    let w := atoms i j k p q u v s t a b c h r n
    Chunk.count i w ≤ 3 ∧ Chunk.count j w ≤ 3 ∧ Chunk.count k w ≤ 3 := by
  simp only [atoms,Chunk.count,Chunk.hit,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Option.some.injEq]
  grind

private theorem limits (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (zero : Chunk.total (atoms i j k p q u v s t a b c h r n)=0) :
    -2970 ≤ ((p.n:Int)-q.n) + (s.n-t.n: Int) - (u.n-v.n:Int) ∧
    ((p.n:Int)-q.n) + (s.n-t.n: Int) - (u.n-v.n:Int) ≤ 2970 := by
  have len : (atoms i j k p q u v s t a b c h r n).length≤9 := Nat.le_refl 9
  have ha := Chunk.gap len zero (counts ij ik jk).1
    (s:=a.times p) (t:=b.times u) (by simp [atoms]) (by simp [atoms])
  have hb := Chunk.gap len zero (counts ij ik jk).2.1
    (s:=a.times q) (t:=c.times s) (by simp [atoms]) (by simp [atoms])
  have hc := Chunk.gap len zero (counts ij ik jk).2.2
    (s:=b.times v) (t:=c.times t) (by simp [atoms]) (by simp [atoms])
  simp only [Shift.n_times] at ha hb hc
  omega

/-- The directed ratio equation at any successful test has bounded
    error even when the test produces an arbitrary requested tag. -/
theorem triangle {x y z e f g : Int}
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (h : Line x y z) (d : Direction i j x e) (w : Direction i k y f)
    (m : Direction j k z g) :
    -2970 ≤ e+g-f ∧ e+g-f≤2970 := by
  obtain ⟨n,H⟩ := h
  obtain ⟨p,q,rfl,h1⟩ := d.read
  obtain ⟨u,v,rfl,h2⟩ := w.read
  obtain ⟨s,t,rfl,h3⟩ := m.read
  obtain ⟨a,b,c,l,r,eq⟩ := H _ _ _ h1 h2 h3
  exact limits ij ik jk (atoms_eq eq)

#print axioms triangle
end Fixed.Low
