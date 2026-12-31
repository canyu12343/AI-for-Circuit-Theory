import ExExtract
import ExRows
import ExVectors

/-!
Arithmetic interface for the two different integer encodings. The inputs
to these conditions are ordinary labels only. In particular there is no
hypothesis on the size, construction, or representation of a helper.
-/

namespace Excess

variable {n : Nat} {b : Board n} {E : Table n} {l : Program}

def Span2 (E : Table n) (z a f : Nat) : Prop :=
  ∃ p q : Rat, ∀ w, word E z w = p * word E a w + q * word E f w

def Span3 (E : Table n) (z t a f : Nat) : Prop :=
  ∃ p q r : Rat, ∀ w,
    word E z w = (p * word E t w + q * word E a w) + r * word E f w

/-- The three arithmetic claims to discharge at a concrete encoding.
    Three and four refer to the number of word occurrences. A four-word
    relation can have repeated ordinary words, including the root. -/
structure Separation (b : Board n) (E : Table n) : Prop where
  three : ∀ {c z a f}, b.copy z = some c → Ordinary b a → Ordinary b f →
    z ≠ a → z ≠ f → Mix z a f → Span2 E z a f
  four : ∀ {c d z t a f}, b.copy z = some c → b.copy t = some d →
    d ≠ c → Ordinary b a → b.touch a ≠ some c → Ordinary b f →
    z ≠ f → Four z t a f → Span3 E z t a f
  six : ∀ {x y z c d e}, b.copy x = some c → b.copy y = some d →
    b.copy z = some e → c ≠ d → c ≠ e → d ≠ e → ¬ Six x y z

private theorem distinct_copy {c d x y : Nat} (a : b.copy x = some c)
    (k : b.copy y = some d) (ne : c ≠ d) : x ≠ y := by
  intro eq
  subst x
  exact ne (Option.some.inj (a.symm.trans k))

/-- Includes the case h = j. The only use of oddness is the proof that
    each determinant coefficient is nonzero. -/
theorem pair_limit (lay : Layout b) (sep : Separation b E) (ok : Legal l) :
    PairLimit b l := by
  intro h j u v w p q r
  by_cases uv : u = v
  · exact Or.inl uv
  by_cases uw : u = w
  · exact Or.inr (Or.inl uw)
  by_cases vw : v = w
  · exact Or.inr (Or.inr vw)
  obtain ⟨x, cx, gx⟩ := p
  obtain ⟨y, cy, gy⟩ := q
  obtain ⟨z, cz, gz⟩ := r
  exfalso
  apply sep.six cx cy cz uv uw vw
  exact pair_identity (lay.odd (lay.requested cx)) (lay.odd (lay.requested cy))
    (lay.odd (lay.requested cz)) (distinct_copy cx cy uv)
    (distinct_copy cx cz uw) (distinct_copy cy cz vw) (gx.eqn ok) (gy.eqn ok) (gz.eqn ok)

private theorem fresh {s : List (Fin n)} {c z f : Nat} (cz : b.copy z = some c)
    (bad : ¬ b.marked s z) (ok : Ready b s c f) : z ≠ f := by
  intro e
  subst f
  exact bad (ok cz)

/-- The purely local propagation rules now follow from the incidence
    table, its triangle types, and short scalar separation. -/
theorem local_rules (lay : Layout b) (pos : Positions b E)
    (tri : Triangles b E) (sep : Separation b E) : LocalRules b := by
  constructor
  · intro s c z a f no cz bad oa of' ra rf gate
    obtain ⟨p, q, eq⟩ := sep.three cz oa of' (fresh cz bad ra) (fresh cz bad rf) gate
    exact bad (two_parent lay pos tri no cz
      (pos.admitted oa ra) (pos.admitted of' rf) p q eq)
  · intro s c z h f d t a no cz bad of' rf main ct oa ref away far idx
    obtain ⟨p, q, r, eq⟩ := sep.four cz ct away oa far of' (fresh cz bad rf)
      (reference_identity main ref)
    have shield := reference_shield lay pos ct oa away far idx p q
    apply bad
    apply two_parent lay pos tri no cz (Or.inr shield) (pos.admitted of' rf) 1 r
    intro v
    rw [Rat.one_mul]
    exact eq v

end Excess
