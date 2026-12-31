import DtTop

namespace Fixed.Two
open Build Ratios

variable {P : Plan} {A : Labels} {X : Nat → Tip} {ts us : List Int}
  {w d : Nat} {t : Int} {e : Pair} {E : Int → Pair}

/-- One physical realization of all the proposed outputs. Every assigned
    terminal refers to its own old value, so two different targets can
    never claim the same terminal. The others get spare operations. -/
theorem finish (ask : ∀ t∈ts, Ask w t) (root : (X 0).val=1) (wd : w+2≤d)
    (cap : ∀ i, i≤P.n → (X i).n≤d) (hit : ∀ t∈ts, Proposed P A X t) :
    Feasible P (Safe d) ts := by
  classical
  have fill : ∀ j, ∃ z, j<P.m →
      Safe d (X (P.left j)).val (X (P.right j)).val z ∧
      (A.last j∈ts → Gate (X (P.left j)).val (X (P.right j)).val (A.last j) → z=A.last j) := by
    intro j
    by_cases valid : j<P.m
    case neg => exact ⟨1,fun h => (valid h).elim⟩
    have x := (X (P.left j)).odd
    have y := (X (P.right j)).odd
    have sx := (X (P.left j)).cap (cap _ (P.valid j valid).1)
    have sy := (X (P.right j)).cap (cap _ (P.valid j valid).2)
    by_cases use : A.last j∈ts ∧ Gate (X (P.left j)).val (X (P.right j)).val (A.last j)
    · exact ⟨A.last j,fun _ => ⟨safe_hit x y sx sy (ask _ use.1) wd use.2,fun _ _ => rfl⟩⟩
    obtain ⟨z,e⟩ := spare x y sx sy (by omega)
    exact ⟨z,fun _ => ⟨e,fun a b => (use ⟨a,b⟩).elim⟩⟩
  let out : Labels := ⟨fun i => (X i).val,fun j => Classical.choose (fill j)⟩
  refine ⟨out,⟨root,fun i _ b => (X i).safe (cap i b),
    fun j m => (Classical.choose_spec (fill j) m).1⟩,?_⟩
  intro t ht
  rcases hit t ht with h|⟨j,b,e,p⟩
  · exact .inl h
  subst t
  exact .inr ⟨j,b,(Classical.choose_spec (fill j) b).2 ht p⟩

/-- Exact data-dependent bound certified by the compression. -/
theorem compress (ask : ∀ t∈ts, Ask w t) (a : Normal P A X)
    (r : ∀ t∈ts, Reserved P A X w t (E t)) (h : Trim E ts us) :
    Feasible P (Safe (w+2+charge w us)) ts := by
  let b := w+2
  let s := base b (us.map E)
  let f := sq s
  have p : Positive f := sq.positive (b:=b) (by unfold b;omega) _
  have small : ∀ i, i≤w+2 → f i=i := fun _ l => sq.small l
  have cap : s.length≤w+2+charge w us := by
    unfold s b charge
    rw [sq.cost]
    exact Nat.add_le_add_left (charge_mono (fun t m => (r t (h.sub m)).pay)) _
  have u : (change X f p 0).val=1 := by
    unfold change
    rw [a.root,Tip.stay _ p (small _ (by change 1≤w+2;omega)),Tip.unit]
  refine finish (P:=P) (A:=A) (X:=change X f p) ask u (by omega) ?_ ?_
  · exact fun i _ => Nat.le_trans (sq.bounded s (X i).n) cap
  exact fun t m => (r t m).covers f p small (h.keep b m)

theorem build (ask : ∀ t∈ts, Ask w t) (g : Feasible P Gate ts) :
    ∃ us, us.Nodup ∧ us ⊆ ts ∧ us.length≤P.capacity ∧
      Feasible P (Safe (w+2+charge w us)) ts := by
  obtain ⟨A,r,c⟩ := g
  obtain ⟨X,a⟩ := r.normalize
  obtain ⟨E,u⟩ := reserve_all a r ask c
  obtain ⟨us,h⟩ := trim E ts
  exact ⟨us,h.clean,h.sub,h.size a u,compress ask a u h⟩

#print axioms build
end Fixed.Two
