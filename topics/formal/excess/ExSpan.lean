import ExArc

/-! Two incidence vectors, or an incidence vector and one external parent. -/

namespace Excess

variable {n : Nat} {c k : Nat} {s : List (Fin n)}
  {u v : Node n} {f g : Word n} {G : Graph n} {a b : Rat}

/-- No missing edge is in the two-edge span without a path of length at
    most two. The proof reads at most three coordinates of the equality. -/
private theorem via_internal_left (sym : Symmetric G)
    (uv : u ≠ v) (fi : Internal G c f) (gi : Internal G c g)
    (e : ∀ p, arc u v p = a * f p + b * g p) (fu : f u ≠ 0) : Via G u v := by
  obtain ⟨z, zu, _, uz, form⟩ := incident sym fi fu
  by_cases zv : z = v
  · exact Or.inl (zv ▸ uz)
  have gv : g v ≠ 0 := by
    intro bad
    have h := e v
    rw [arc_right uv, form v, arc_out (Ne.symm uv) (Ne.symm zv), bad] at h
    grind
  obtain ⟨t, _, _, vt, other⟩ := incident sym gi gv
  by_cases tu : t = u
  · exact Or.inl (sym (tu ▸ vt))
  have h := e u
  rw [arc_left uv, other u, arc_out uv (Ne.symm tu)] at h
  by_cases zt : z = t
  · exact Or.inr ⟨z, uz, sym (zt.symm ▸ vt)⟩
  have m := e z
  rw [arc_out zu zv, form z, arc_right (Ne.symm zu), other z, arc_out zv zt] at m
  grind

theorem via_internal (sym : Symmetric G) (uv : u ≠ v)
    (fi : Internal G c f) (gi : Internal G c g)
    (e : ∀ p, arc u v p = a * f p + b * g p) : Via G u v := by
  by_cases fu : f u ≠ 0
  · exact via_internal_left sym uv fi gi e fu
  · have gu : g u ≠ 0 := by
      intro h
      have q := e u
      rw [arc_left uv, h] at q
      grind
    exact via_internal_left (a := b) (b := a) sym uv gi fi
      (fun p => (e p).trans (Rat.add_comm _ _)) gu

/-- After subtracting the local parent, the external vector can supply
    only the pure input that connects this private endpoint to ground. -/
theorem via_external (sym : Symmetric G) (gi : ∀ i ∈ s, G (.index i) .ground)
    (uv : Node.point (n := n) c k ≠ v) (endv : EndHere c v)
    (fi : Internal G c f) (shield : Shield s c g)
    (e : ∀ p, arc (.point c k) v p = a * f p + b * g p) :
    Via G (.point c k) v := by
  have one : a * f (.point c k) = 1 := by
    have r := e (.point c k)
    rw [arc_left uv, shield.1 k] at r
    grind
  have fu : f (.point c k) ≠ 0 := by intro h; rw [h] at one; grind
  obtain ⟨z, _, lz, uz, form⟩ := incident sym fi fu
  by_cases zv : z = v
  · exact Or.inl (zv ▸ uz)
  have residual : ∀ p, b * g p = arc z v p := by
    intro p
    have r := e p
    rw [form p, ← Rat.mul_assoc, one, Rat.one_mul] at r
    rw [← arc_sum (.point c k) v z p]
    grind
  have vg : v = .ground := by
    rcases endv with h | ⟨j, rfl⟩
    · exact h
    · have t := residual (.point c j)
      rw [arc_right zv, shield.1 j] at t
      grind
  subst v
  rcases lz with (h | ⟨j, rfl⟩) | ⟨i, rfl⟩
  · exact False.elim (zv h)
  · have t := residual (.point c j)
    rw [arc_left zv, shield.1 j] at t
    grind
  · exact Or.inr ⟨.index i, uz, gi i (shield.2 i b residual)⟩

theorem via_span (sym : Symmetric G) (gi : ∀ i ∈ s, G (.index i) .ground)
    (uv : Node.point (n := n) c k ≠ v) (endv : EndHere c v)
    (ad1 : Admitted s G c f) (ad2 : Admitted s G c g)
    (e : ∀ p, arc (.point c k) v p = a * f p + b * g p) :
    Via G (.point c k) v := by
  rcases ad1 with fi | sf <;> rcases ad2 with gj | sg
  · exact via_internal sym uv fi gj e
  · exact via_external sym gi uv endv fi sg e
  · exact via_external (a := b) (b := a) sym gi uv endv gj sf
      (fun p => (e p).trans (Rat.add_comm _ _))
  · have h := e (.point c k)
    rw [arc_left uv, sf.1 k, sg.1 k] at h
    grind

end Excess
