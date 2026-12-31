import ExInteger

/-!
Bounded tests refer to the underlying positive odd representatives. The
zero last word in Test4 is used to encode a three-word test.
-/

namespace Excess.Short

def Test4 (w z t a f : Nat) : Prop :=
  ∃ (i : Nat) (p q r : Pulse), i < limit w ∧ p.exp < limit w ∧
    q.exp < limit w ∧ r.exp < limit w ∧
    (z : Int)*2^i = p.value*t + q.value*a + r.value*f

def Test6 (w x y z : Nat) : Prop :=
  ∃ p q r s t u : Pulse, p.exp < limit w ∧ q.exp < limit w ∧
    r.exp < limit w ∧ s.exp < limit w ∧ t.exp < limit w ∧ u.exp < limit w ∧
    p ≠ q ∧ r ≠ s ∧ t ≠ u ∧
    (p.value-q.value)*x + (r.value-s.value)*y + (t.value-u.value)*z = 0

variable {w x y z t a f : Nat}

theorem short_four (hz : z < 2^w) (ht : t < 2^w) (ha : a < 2^w)
    (hf : f < 2^w) (rel : Four z t a f) : Test4 w z t a f := by
  obtain ⟨d, p, q, r, eq⟩ := four_list rel
  have small : Small w (fourTerms z t a f d p q r) := by
    simp only [Small, fourTerms, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨hz, p.size (by simpa using ht), q.size (by simpa using ha),
      r.size (by simpa using hf)⟩
  obtain ⟨g, bound, _, newEq⟩ := compress (by simp [fourTerms]) small eq
  simp [Below, fourTerms, Pulse.term] at bound
  exact ⟨g d, p.atShift g, q.atShift g, r.atShift g, bound.1, bound.2.1,
    bound.2.2.1, bound.2.2.2, (four_eq ..).mp newEq⟩

theorem short_three (hz : z < 2^w) (ha : a < 2^w) (hf : f < 2^w)
    (rel : Mix z a f) : Test4 w z a f 0 := by
  obtain ⟨p, q, hp, hq, eq⟩ := rel
  have hw : 0 < 2^w := Nat.pow_pos (by decide)
  exact short_four hz ha hf hw ⟨p, q, 1, hp, hq, dyadic_one,
    by simpa [Rat.add_zero] using eq⟩

theorem short_six (hx : x < 2^w) (hy : y < 2^w) (hz : z < 2^w)
    (rel : Six x y z) : Test6 w x y z := by
  obtain ⟨p, q, r, s, t, u, pq, rs, tu, eq⟩ := six_list rel
  have small : Small w (sixTerms x y z p q r s t u) := by
    simp only [Small, sixTerms, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨p.size (by simpa using hx), q.size (by simpa using hx),
      r.size (by simpa using hy), s.size (by simpa using hy),
      t.size (by simpa using hz), u.size (by simpa using hz)⟩
  obtain ⟨g, bound, safe, newEq⟩ := compress (by simp [sixTerms]) small eq
  simp [Below, sixTerms, Pulse.term] at bound
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bound
  refine ⟨p.atShift g, q.atShift g, r.atShift g, s.atShift g, t.atShift g, u.atShift g,
    b1, b2, b3, b4, b5, b6, ?_, ?_, ?_, (six_eq ..).mp newEq⟩
  · exact Pulse.preserve (x := x) (y := -(x : Int)) pq safe
      (by simp [sixTerms]) (by simp [sixTerms])
  · exact Pulse.preserve (x := y) (y := -(y : Int)) rs safe
      (by simp [sixTerms]) (by simp [sixTerms])
  · exact Pulse.preserve (x := z) (y := -(z : Int)) tu safe
      (by simp [sixTerms]) (by simp [sixTerms])

end Excess.Short
