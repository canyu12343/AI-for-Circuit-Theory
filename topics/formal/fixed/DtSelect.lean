import DtNet

namespace Fixed.Two
open Build Ratios

abbrev Pair := Nat × Nat

def dist (e : Pair) := delta e.1 e.2

def hi (e : Pair) := max e.1 e.2
def lo (e : Pair) := min e.1 e.2

def Proposed (P : Plan) (A : Labels) (X : Nat → Tip) (t : Int) :=
  (∃ i, i≤P.n ∧ (X i).val=t) ∨
  (∃ j, j<P.m ∧ A.last j=t ∧ Gate (X (P.left j)).val (X (P.right j)).val t)

def change (X : Nat → Tip) (f : Nat → Nat) (p : Positive f) :=
  fun i => (X i).move f p

/-- The reserved edge for one request. A zero edge requires no budget.
    The source and sink witnesses of a charged edge are saved as well. -/
structure Reserved (P : Plan) (A : Labels) (X : Nat → Tip) (w : Nat)
    (t : Int) (e : Pair) : Prop where
  pay : dist e ≤ q w t
  placed : 0<dist e → w+2<hi e ∧ 2<lo e ∧
    ∃ j, j<P.m ∧ A.last j=t ∧ e=((X (P.left j)).n,(X (P.right j)).n)
  covers : ∀ (f : Nat → Nat) (p : Positive f), (∀ i, i≤w+2 → f i=i) →
    Keep f e.1 e.2 → Proposed P A (change X f p) t

variable {P : Plan} {A : Labels} {X : Nat → Tip} {ts : List Int} {w : Nat} {t : Int}

theorem reserve (a : Normal P A X) (g : Run P A Gate) (ask : Ask w t) (h : Hit P A t) :
    ∃ e, Reserved P A X w t e := by
  rcases a.restore g ask h with ⟨i,b,e⟩|⟨j,b,e,r⟩
  · refine ⟨(0,0),Nat.zero_le _,by intro u;exact (Nat.lt_irrefl 0 u).elim,?_⟩
    have z := (X i).binary
    rw [e] at z
    have k := z.bound ask
    intro f p s _
    exact .inl ⟨i,b,((X i).stay p (s _ (by omega))).trans e⟩
  by_cases big : w+2<(X (P.left j)).n ∨ w+2<(X (P.right j)).n
  · obtain ⟨_,z,stable⟩ := Tip.stable r ask big
    have k := z.bound ask
    refine ⟨((X (P.left j)).n,(X (P.right j)).n),q_max z k,?_,?_⟩
    · intro _
      refine ⟨?_,?_,j,b,e,rfl⟩
      · simp only [hi]
        omega
      simp only [lo]
      unfold delta at k
      omega
    intro f p _ u
    exact .inr ⟨j,b,e,stable f p u⟩
  refine ⟨(0,0),Nat.zero_le _,by intro u;exact (Nat.lt_irrefl 0 u).elim,?_⟩
  intro f p s _
  refine .inr ⟨j,b,e,?_⟩
  unfold change
  rw [Tip.stay _ p (s _ (by omega)),Tip.stay _ p (s _ (by omega))]
  exact r

theorem reserve_all (a : Normal P A X) (g : Run P A Gate) (ask : ∀ t∈ts, Ask w t)
    (h : Covers P A ts) : ∃ E : Int → Pair, ∀ t∈ts, Reserved P A X w t (E t) := by
  classical
  have v : ∀ t, ∃ e, t∈ts → Reserved P A X w t e := by
    intro t
    by_cases z : t∈ts
    · obtain ⟨e,p⟩ := reserve a g (ask t z) (h t z)
      exact ⟨e,fun _ => p⟩
    exact ⟨(0,0),fun m => (z m).elim⟩
  exact ⟨fun t => Classical.choose (v t),fun t => Classical.choose_spec (v t)⟩

#print axioms reserve_all
end Fixed.Two
