import Std
/- Difference valuations and sparse additive covers. Only Lean's bundled Std is used. -/
namespace Gap

def At (x y : Int) (p : Nat) : Prop := ∃ z : Int, x-y = 2^p * (2*z+1)

theorem At.symm {x y : Int} {p : Nat} (h : At x y p) : At y x p := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z-1, by grind⟩

theorem At.ne {x y : Int} {p : Nat} (h : At x y p) : x ≠ y := by
  obtain ⟨z, hz⟩ := h
  have nz : (2:Int)^p * (2*z+1) ≠ 0 := Int.mul_ne_zero
    (by have hp : 0 < (2:Int)^p := Int.pow_pos (by decide); omega) (by omega)
  omega

theorem At.fork {x y z : Int} {p q : Nat} (h : At x y p) (k : At x z q)
    (lt : p < q) : At y z p := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Int.pow_succ, Int.pow_add] at hb
  exact ⟨2^d * (2*b+1) - a - 1, by grind⟩

theorem At.unique {x y : Int} {p q : Nat} (h : At x y p) (k : At x y q) : p = q := by
  have a : ¬p < q := fun lt => (h.fork k lt).ne rfl
  have b : ¬q < p := fun lt => (k.fork h lt).ne rfl
  omega

def Covers (s : List Int) (labels : List Nat) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ p, At x y p → p ∈ labels

/-- On m points, at most m-1 distinct valuations of nonzero differences.
When x is inserted, any two different new valuations force the smaller
one to be already present among differences of the old points. -/
theorem sparse (s : List Int) : ∃ labels, Covers s labels ∧ labels.length ≤ s.length - 1 := by
  induction s with
  | nil => exact ⟨[], by simp [Covers], by simp⟩
  | cons x s ih =>
    obtain ⟨l, cov, hlen⟩ := ih
    have extend : ∀ u : List Nat, (∀ p ∈ l, p ∈ u) →
        (∀ y ∈ s, ∀ p, At x y p → p ∈ u) → Covers (x::s) u := by
      intro u sub head a ha b hb p hp
      rcases List.mem_cons.mp ha with rfl | ha0
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact False.elim (hp.ne rfl)
        · exact head b hb p hp
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact head a ha0 p hp.symm
        · exact sub p (cov a ha0 b hb p hp)
    by_cases ex : ∃ y ∈ s, ∃ p, At x y p ∧ p ∉ l
    · obtain ⟨y, hy, p, hp, miss⟩ := ex
      refine ⟨p::l, extend _ (fun _ hc => List.mem_cons.mpr (.inr hc)) ?_, ?_⟩
      · intro z hz q hq
        apply List.mem_cons.mpr
        by_cases eq : q = p
        · exact Or.inl eq
        · have hn : ¬p < q := fun lt => miss (cov y hy z hz p (hp.fork hq lt))
          exact Or.inr (cov z hz y hy q (hq.fork hp (by omega)))
      · have hs := List.length_pos_of_mem hy
        simp only [List.length_cons]
        omega
    · refine ⟨l, extend _ (by simp) ?_, by simp only [List.length_cons]; omega⟩
      intro y hy p hp
      exact Classical.byContradiction fun hn => ex ⟨y,hy,p,hp,hn⟩

theorem At.pow {x y : Int} {p : Nat} (h : x-y = 2^p) : At x y p :=
  ⟨0, by simpa using h⟩

/-- Distinct powers of two in a sumset. -/
theorem power_sumset (u v : List Int) : ∃ labels : List Nat,
    labels.length ≤ u.length + v.length - 1 ∧
    ∀ x ∈ u, ∀ y ∈ v, ∀ p : Nat, x+y = 2^p → p ∈ labels := by
  obtain ⟨l,hc,hl⟩ := sparse (u ++ v.map (-·))
  refine ⟨l,by simpa using hl,?_⟩
  intro x hx y hy p hp
  exact hc x (List.mem_append.mpr (.inl hx)) (-y)
    (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,hy,rfl⟩))) p
    (At.pow (by simpa using hp))

#print axioms sparse
#print axioms power_sumset

end Gap
