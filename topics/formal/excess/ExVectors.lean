import ExTable
import ExSpan

/-! Semantic consequences of the explicit incidence encoding. -/

namespace Excess

variable {n : Nat} {b : Board n} {E : Table n} {c d x z a t : Nat}
  {s : List (Fin n)} {f g : Word n}

theorem Positions.away (pos : Positions b E) (ox : Ordinary b x)
    (far : b.touch x ≠ some c) : Away c (word E x) := by
  intro k
  obtain ⟨u, v⟩ := pos.outside ox far k
  exact arc_out u v

theorem Positions.no_index (pos : Positions b E) (ox : Ordinary b x)
    {i : Fin n} (h : b.index x ≠ some i) : word E x (.index i) = 0 :=
  arc_out (fun e => h (pos.tagged ox (Or.inl e.symm)))
    (fun e => h (pos.tagged ox (Or.inr e.symm)))

private theorem arc_end {u v w : Node n} (r : Rat) (h : r * arc u v w ≠ 0) :
    u = w ∨ v = w := by
  by_cases a : u = w
  · exact Or.inl a
  by_cases b : v = w
  · exact Or.inr b
  · rw [arc_out (Ne.symm a) (Ne.symm b)] at h
    grind

theorem Positions.shield (pos : Positions b E) (ox : Ordinary b x)
    (far : b.touch x ≠ some c) : Shield s c (word E x) := by
  refine ⟨pos.away ox far, ?_⟩
  intro i r e
  have ne : Node.index i ≠ Node.ground := by simp
  have left := e (.index i)
  have right := e .ground
  rw [arc_left ne] at left
  rw [arc_right ne] at right
  unfold word at left right
  have u := arc_end (u := (E x).src) (v := (E x).dst) (w := .index i) r
    (by rw [left]; grind)
  have v := arc_end (u := (E x).src) (v := (E x).dst) (w := .ground) r
    (by rw [right]; grind)
  exfalso
  apply pos.notInput ox i
  unfold View
  grind

theorem Positions.admitted (pos : Positions b E) (ox : Ordinary b x)
    (rx : Ready b s c x) : Admitted s (live b E s c) c (word E x) := by
  by_cases loc : b.touch x = some c
  · obtain ⟨hu, hv⟩ := pos.localEnds ox loc
    exact Or.inl ⟨(E x).src, (E x).dst, hu, hv,
      ⟨Ready b s c x, .ordinary ox loc (Or.inl ⟨rfl, rfl⟩), rx⟩, rfl⟩
  · exact Or.inr (pos.shield ox loc)

/-- The only possible pure input direction of ANY linear combination of
    the two reference words is the index carried by the ordinary parent.
    A different projection may choose different coefficients. -/
theorem reference_shield (lay : Layout b) (pos : Positions b E)
    (ht : b.copy t = some d) (oa : Ordinary b a)
    (neq : d ≠ c) (loc : b.touch a ≠ some c) (idx : Allowed s (b.index a))
    (p q : Rat) :
    Shield s c (fun w => p * word E t w + q * word E a w) := by
  have ot : Ordinary b t := List.mem_cons_of_mem 1 (lay.requested ht)
  have far : b.touch t ≠ some c := by rw [lay.location ht]; simp [neq]
  constructor
  · intro j
    have it := pos.away ot far j
    have ia := pos.away oa loc j
    dsimp only
    rw [it, ia]
    grind
  · intro i r e
    by_cases h : b.index a = some i
    · exact idx i h
    have m := e (.index i)
    have none : b.index t ≠ some i := by simp [lay.untagged ht]
    dsimp only at m
    rw [pos.no_index ot none, pos.no_index oa h, arc_left (by simp)] at m
    grind

/-- Rational two-parent span implication. There are no restrictions on
    either scalar and no linear independence of parents is assumed. -/
theorem two_parent (lay : Layout b) (pos : Positions b E) (tri : Triangles b E)
    (no : ¬ b.accepts s) (hz : b.copy z = some c)
    (af : Admitted s (live b E s c) c f) (ag : Admitted s (live b E s c) c g)
    (p q : Rat) (e : ∀ w, word E z w = p * f w + q * g w) :
    b.marked s z := by
  apply via_mark lay pos tri no hz
  obtain ⟨k, left, right, neq⟩ := pos.signal hz
  unfold word at e
  rw [left] at e ⊢
  exact via_span live_sym live_selected neq right af ag e

end Excess
