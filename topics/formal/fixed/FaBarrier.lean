import FaSplit

namespace Fixed

/-- Move a seven-position window past its first obstruction. Each move
    permanently discards one witness and costs only seven positions. -/
theorem vacant {α : Type} (f : α → Int) (a : Int) (xs : List α) :
    ∃ b : Int, a ≤ b ∧ b ≤ a + 7 * xs.length ∧
      ∀ x ∈ xs, f x ≤ b ∨ b + 8 ≤ f x := by
  by_cases h : ∃ x ∈ xs, a < f x ∧ f x < a+8
  · obtain ⟨x,m,lt,gt⟩ := h
    obtain ⟨s,t,e⟩ := List.mem_iff_append.mp m
    subst xs
    obtain ⟨b,bb,ba,g⟩ := vacant f (a+7) (s++t)
    simp only [List.length_append,List.length_cons] at ba ⊢
    refine ⟨b, by omega, by omega, ?_⟩
    intro y my
    simp only [List.mem_append,List.mem_cons] at my
    rcases my with l|rfl|r
    · exact g y (by simp [l])
    · left; omega
    exact g y (by simp [r])
  refine ⟨a, by omega, by omega, ?_⟩
  intro x m
  have : ¬(a < f x ∧ f x < a+8) := fun e => h ⟨x,m,e⟩
  omega
termination_by xs.length
decreasing_by simp [e]

variable {k : Int} {l r : List Term} {x : Term}

/-- Cut on the two sides of a chosen exponent. The extracted zero
    includes *all occurrences* passing one common Boolean predicate. -/
theorem neighborhood (proper : Proper k l) (short : l.length ≤ 128)
    (zero : score k l = 0) (x : Term) :
    ∃ p : Term → Bool, p x = true ∧ (∀ y, p y = true → near x y) ∧
      score k (l.filter p) = 0 := by
  obtain ⟨hi,xh,hc,hg⟩ := vacant Term.exp x.exp l
  obtain ⟨lo,xl,lc,lg⟩ := vacant (fun t => -t.exp) (-x.exp) l
  let u := fun t : Term => decide (t.exp ≤ hi)
  let v := fun t : Term => decide (t.exp < -lo)
  have first := filtered_split (a:=hi) proper short zero u
    (fun t _ h => of_decide_eq_true h)
    (fun t m h => by have := hg t m; simp [u] at h; omega)
  have second := filtered_split (a:=-lo-8) (proper_filter proper u)
    (Nat.le_trans (List.length_filter_le u l) short) first.1 v
    (fun t m h => by have := lg t (List.mem_filter.mp m).1; simp [v] at h; omega)
    (fun t _ h => by simp [v] at h; omega)
  refine ⟨fun y => !v y && u y, ?_, ?_, ?_⟩
  · simp [u,v]; omega
  · intro y m
    simp [u,v] at m
    unfold near
    omega
  rw [← List.filter_filter]
  exact second.2

/-- Barrier lemma. The two lists may interleave arbitrarily on the
    exponent axis, provided each cross-distance exceeds 896. -/
theorem barrier {l r : List Term} (proper : Proper k (l++r)) (short : (l++r).length ≤ 128)
    (zero : score k (l++r) = 0)
    (far : ∀ x ∈ l, ∀ y ∈ r, ¬near x y) : score k l = 0 ∧ score k r = 0 := by
  cases e0 : l with
  | nil => simpa [e0] using zero
  | cons x xs =>
    rw [e0] at proper short zero far
    obtain ⟨p,px,adj,hp⟩ := neighborhood proper short zero x
    have no : ∀ y ∈ r, p y = false := by
      intro y m
      cases h : p y with
      | false => rfl
      | true => exact (far x (by simp) y m (adj y h)).elim
    let q := fun y => !p y
    have qr : r.filter q = r :=
      List.filter_eq_self.mpr (fun y m => by simp [q,no y m])
    have qx : q x = false := by simp [q,px]
    have u := score_filter k p (x::xs++r)
    change score k (x::xs++r) = _ + score k ((x::xs++r).filter q) at u
    rw [zero,hp] at u
    have e : score k ((x::xs++r).filter q) = 0 := by omega
    rw [List.filter_append,qr,List.filter_cons,qx] at e
    simp only [Bool.false_eq_true,↓reduceIte] at e
    have ss : (xs.filter q ++ r).length ≤ 128 := by
      have := List.length_filter_le q xs
      simp only [List.length_append,List.length_cons] at short ⊢
      omega
    have a := proper_append.mp proper
    have f := barrier (proper_append.mpr
      ⟨proper_filter (proper_cons.mp a.1).2 q,a.2⟩) ss e
      (fun t m => far t (List.mem_cons_of_mem _ (List.mem_filter.mp m).1))
    rw [score_append,f.2] at zero
    exact ⟨by omega,f.2⟩
termination_by l.length
decreasing_by
  have := List.length_filter_le q xs
  simp [e0]
  exact Nat.lt_succ_of_le this

theorem uniform_score (k : Int) (b : Bool) (l : List Term)
    (h : ∀ y ∈ l, y.pos = b) :
    (if b then 0 ≤ score k l else score k l ≤ 0) ∧
    (score k l = 0 → l = []) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hy := ih (fun y m => h y (by simp [m]))
    have d : (0:Int) < 2 ^ (x.exp+k).toNat := Int.pow_pos (by decide)
    cases b <;> simp [Term.eval,hx] at hy ⊢ <;> omega

/-- Every summand in a short exact zero has a nearby opposite sign. -/
theorem opposite (proper : Proper k l) (short : l.length ≤ 128)
    (zero : score k l = 0) (mem : x ∈ l) :
    ∃ y ∈ l, near x y ∧ x.pos ≠ y.pos := by
  obtain ⟨p,px,a,h⟩ := neighborhood proper short zero x
  by_cases u : ∃ y ∈ l, near x y ∧ x.pos ≠ y.pos
  · exact u
  have same : ∀ y ∈ l.filter p, y.pos = x.pos := by
    intro y m
    obtain ⟨m,b⟩ := List.mem_filter.mp m
    by_cases e : y.pos = x.pos
    · exact e
    exact (u ⟨y,m,a y b,Ne.symm e⟩).elim
  have e := (uniform_score k x.pos _ same).2 h
  have : x ∈ l.filter p := List.mem_filter.mpr ⟨mem,px⟩
  simp [e] at this

#print axioms barrier
#print axioms opposite
end Fixed
