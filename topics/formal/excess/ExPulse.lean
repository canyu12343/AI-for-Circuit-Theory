import ExCompact
import ExPadded

/-! Common denominator for a bounded number of signed dyadic coefficients. -/

namespace Excess.Short

structure Pulse where
  sign : Int
  exp : Nat
  ok : Pad.Sign sign

def Pulse.value (p : Pulse) := p.sign * 2^p.exp
def Pulse.atShift (p : Pulse) (f : Nat → Nat) : Pulse := ⟨p.sign, f p.exp, p.ok⟩
def Pulse.term (p : Pulse) (x : Int) : Term := ⟨p.sign * x, p.exp⟩

variable {a b : Rat} {k w : Nat} {p q : Pulse} {f : Nat → Nat} {ts : List Term}

theorem Pulse.size {x : Int} (p : Pulse) (h : x.natAbs < 2^w) :
    (p.term x).value.natAbs < 2^w := by
  have s := p.ok
  unfold term
  rcases s with s | s <;> simpa [s] using h

theorem Pulse.preserve {x y : Int} (neq : p ≠ q) (safe : Faithful f ts)
    (px : p.term x ∈ ts) (qy : q.term y ∈ ts) : p.atShift f ≠ q.atShift f := by
  intro e
  have same : f p.exp = f q.exp := congrArg Pulse.exp e
  have signs := congrArg Pulse.sign e
  change p.sign = q.sign at signs
  have exactE : p.exp = q.exp := by
    by_cases k : p.exp = q.exp
    · exact k
    · exact False.elim (safe _ px _ qy k same)
  apply neq
  cases p
  cases q
  simp only [Pulse.mk.injEq]
  exact ⟨signs, exactE⟩

def Scaled (a : Rat) (k : Nat) (p : Pulse) : Prop := (p.value : Rat) = a * 2^k

theorem scale_from (h : Dyadic a) : ∃ d : Nat, ∀ k, d ≤ k → ∃ p, Scaled a k p := by
  obtain ⟨u, d, hu⟩ := h
  refine ⟨d, ?_⟩
  intro k le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  have e : a * 2^(d+m) = (a * 2^d)*2^m := by grind
  rcases hu with h | h
  · refine ⟨⟨1, u + m, Or.inl rfl⟩, ?_⟩
    simp only [Scaled, Pulse.value, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    rw [e, h]
    grind
  · refine ⟨⟨-1, u + m, Or.inr rfl⟩, ?_⟩
    simp only [Scaled, Pulse.value, Rat.intCast_mul, Rat.intCast_pow,
      Rat.intCast_ofNat, Rat.intCast_neg]
    rw [e, h]
    grind

theorem scaled_ne (ha : Scaled a k p) (hb : Scaled b k q) (ne : a ≠ b) :
    p ≠ q := by
  intro same
  subst q
  have eq := Eq.trans (Eq.symm ha) hb
  have z : (a - b) * 2^k = 0 := by grind
  have pos := power_pos k
  rcases Rat.mul_eq_zero.mp z with h | h <;> grind

def fourTerms (z t a f d : Nat) (p q r : Pulse) : List Term :=
  [⟨z, d⟩, p.term (-t), q.term (-a), r.term (-f)]

def sixTerms (x y z : Nat) (p q r s t u : Pulse) : List Term :=
  [p.term x, q.term (-x), r.term y, s.term (-y), t.term z, u.term (-z)]

theorem four_eq (z t a f d : Nat) (p q r : Pulse) :
    total id (fourTerms z t a f d p q r) = 0 ↔
      (z : Int)*2^d = p.value*t + q.value*a + r.value*f := by
  simp only [total, fourTerms, id_eq, Pulse.term, Pulse.value]
  grind

theorem six_eq (x y z : Nat) (p q r s t u : Pulse) :
    total id (sixTerms x y z p q r s t u) = 0 ↔
      (p.value-q.value)*x + (r.value-s.value)*y + (t.value-u.value)*z = 0 := by
  simp only [total, sixTerms, id_eq, Pulse.term, Pulse.value]
  grind

end Excess.Short
