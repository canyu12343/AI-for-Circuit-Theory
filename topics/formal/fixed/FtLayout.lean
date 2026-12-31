import FtTriangle

namespace Fixed.Ratios
namespace Pair

theorem link.switch {P Q R : Pair} (h : P.link Q R) : P.link R Q := by
  obtain ⟨x,y,z,hp,hq,hr⟩ := h
  have swapTouch : ∀ {p q r : Pair} {a b c}, touch p q r a b c → touch p r q a c b := by
    intro p q r a b c hh i e hi
    rcases hh i e hi with h1 | h1 | h1
    · exact .inr (.inl h1)
    · exact .inl h1
    · exact .inr (.inr h1.symm)
  exact ⟨x,z,y,swapTouch hp,swapTouch hr,swapTouch hq⟩

theorem link.flipSecond {P Q R : Pair} (h : P.link Q R) : P.link Q.rev R := h.turn.flipFirst.turn.turn

theorem link.flipThird {P Q R : Pair} (h : P.link Q R) : P.link Q R.rev := h.turn.turn.flipFirst.turn

def oriented (P : Pair) (a b : Axis) (k : Int) : Prop :=
  P = mk a b k ∨ P.rev = mk a b k

theorem orientEdge {P : Pair} {a b : Axis} (h : P.edge a b) :
    ∃ k, P.oriented a b k := by
  cases P with
  | mk i j t =>
    rcases h with ⟨x,y⟩|⟨x,y⟩
    · exact ⟨t,.inl (by change i = a at x; change j = b at y; rw [x,y])⟩
    · exact ⟨-t,.inr (by change i = b at x; change j = a at y; simp [rev,x,y])⟩

theorem orientAbs {P : Pair} {a b : Axis} {k : Int} (h : P.oriented a b k) :
    k.natAbs = P.exp.natAbs := by
  rcases h with h|h
  · subst P; rfl
  · have hh : P.rev.exp = k := congrArg Pair.exp h
    rw [←hh]
    exact Int.natAbs_neg _

theorem other {P : Pair} {a b : Axis} {k : Int} (h : P.oriented a b k) :
    P.oriented b a (-k) := by
  rcases h with h|h
  · exact .inr (by rw [h];rfl)
  · have rr : P.rev.rev = P := by simp [rev]
    exact .inl (by rw [←rr,h];rfl)

theorem orientLink {P Q R : Pair} {a b c : Axis} {k l t : Int}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hp : P.oriented a b k) (hq : Q.oriented a c l) (hr : R.oriented b c t)
    (h : P.link Q R) : l = k + t := by
  apply triangle ab ac bc
  rcases hp with hp|hp <;> rcases hq with hq|hq <;> rcases hr with hr|hr <;>
    rw [←hp,←hq,←hr]
  · exact h
  · exact h.flipThird
  · exact h.flipSecond
  · exact h.flipSecond.flipThird
  · exact h.flipFirst
  · exact h.flipFirst.flipThird
  · exact h.flipFirst.flipSecond
  · exact h.flipFirst.flipSecond.flipThird

end Pair

/-- The sequence of projected tests. The pair slots need not be assigned
    to their expected endpoints, even as unordered pairs. -/
structure Layout (m : Nat) where
  a : Axis
  b : Axis
  c : Axis
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  u : Pair
  v : Pair
  w : Pair
  inventory : u.exp.natAbs + v.exp.natAbs + w.exp.natAbs = 1
  x : Nat → Pair
  y : Nat → Int
  z : Nat → Int
  init : x 0 = u
  step : ∀ i < m, (x (i+1)).edge a (if i%2=0 then c else b)
  first : ∀ i < m, (x i).link ⟨a,(if i%2=0 then c else b),y i⟩ w
  second : ∀ i < m, (Pair.mk a (if i%2=0 then c else b) (y i)).link
    ⟨(if i%2=0 then b else c),(if i%2=0 then c else b),z i⟩ (if i%2=0 then u else v)
  third : ∀ i < m, (x i).link ⟨(if i%2=0 then b else c),(if i%2=0 then c else b),z i⟩ (x (i+1))

namespace Layout

variable {m : Nat} (L : Layout m)

theorem start (hm : 2 ≤ m) : L.u.edge L.a L.b ∧ L.v.edge L.a L.c ∧ L.w.edge L.b L.c := by
  have U := Pair.incidence L.ab L.ac L.bc (show
      (Pair.mk L.a L.c (L.y 0)).link ⟨L.b,L.c,L.z 0⟩ L.u from L.second 0 (by omega))
  have V := Pair.incidence L.ac L.ab L.bc.symm (show
      (Pair.mk L.a L.b (L.y 1)).link ⟨L.c,L.b,L.z 1⟩ L.v from L.second 1 (by omega))
  have W := L.first 0 (by omega)
  rw [L.init] at W
  obtain ⟨k,uk⟩ := Pair.orientEdge U
  have orig : (Pair.mk L.a L.b k).link ⟨L.a,L.c,L.y 0⟩ L.w := by
    rcases uk with h|h
    · rw [←h]; exact W
    · rw [←h]; exact W.flipFirst
  exact ⟨U,V,Pair.incidence L.bc L.ab.symm L.ac.symm orig.flipFirst.flipSecond⟩

end Layout
end Fixed.Ratios
