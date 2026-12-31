import FaExpand
import FaBarrier

namespace Fixed.Four

variable {k : Int} {l a b : List Token} {c : Fin 3}

theorem canceled_length (nonempty : a ≠ []) (zero : score k (coeffs a) = 0) :
    2 ≤ a.length := by
  cases a with
  | nil => exact (nonempty rfl).elim
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [coeffs,List.map_cons,List.map_nil,score_cons,score_nil,Int.add_zero] at zero
      exact (Term.ne_eval_zero k x.2 zero).elim
    | cons => simp

theorem deleted_color (same : ∀ t ∈ a, t.1 = c) (zero : score k (coeffs a) = 0)
    (d : Fin 3) : score k (coeffs (single d a)) = 0 := by
  by_cases dc : d=c
  · have e : single d a = a := List.filter_eq_self.mpr (by
      intro t m
      simp [dc,same t m])
    exact e.symm ▸ zero
  have e : single d a = [] := filter_nil (by
    intro t m
    simp [same t m,Ne.symm dc])
  simp [e,coeffs]

theorem keep_color (h : (a++b).Perm l) (same : ∀ t ∈ a, t.1=c)
    (zero : score k (coeffs a) = 0) (d : Fin 3) :
    score k (coeffs (single d b)) = score k (coeffs (single d l)) := by
  have e : score k (coeffs (single d (a++b))) = score k (coeffs (single d l)) :=
    score_perm ((h.filter (fun t : Token => t.1 == d)).map Prod.snd)
  have j : single d (a++b) = single d a ++ single d b := List.filter_append _ _
  rw [j,coeffs_append,score_append,deleted_color same zero,Int.zero_add] at e
  exact e

namespace Book
variable (B : Book)

/-- Erase entire cancelling subfamilies of one colour. The remaining
    list need only be a permutation of a sublist. Per-colour coefficients
    are unchanged as exact integers, including those of absent colours. -/
theorem reduce {k : Int} {l : List Token}
    (proper : Proper k (coeffs l)) (zero : score k (B.expand l) = 0) :
    ∃ r : List Token, r ⊆ l ∧ Reduced k r ∧ score k (B.expand r) = 0 ∧
      (r=l ∨ r.length+2 ≤ l.length) ∧
      ∀ c, score k (coeffs (single c r)) = score k (coeffs (single c l)) := by
  by_cases removable : ∃ (a b : List Token) (c : Fin 3),
      (a++b).Perm l ∧ a ≠ [] ∧ (∀ t ∈ a, t.1=c) ∧ score k (coeffs a)=0
  · obtain ⟨a,b,c,h,ne,same,z⟩ := removable
    have la := canceled_length ne z
    have eq := h.length_eq
    rw [List.length_append] at eq
    have sa : a ⊆ l := fun _ m => h.subset (List.mem_append.mpr (Or.inl m))
    have sb : b ⊆ l := fun _ m => h.subset (List.mem_append.mpr (Or.inr m))
    have za := (B.color_iff (proper_coeffs proper sa) same).mpr z
    have zb := (B.score_expand_perm k h).trans zero
    rw [expand_append,score_append,za,Int.zero_add] at zb
    obtain ⟨r,sr,red,zr,lr,keep⟩ := reduce (proper_coeffs proper sb) zb
    refine ⟨r,sr.trans sb,red,zr,Or.inr ?_,fun d => (keep d).trans (keep_color h same z d)⟩
    rcases lr with rfl | h' <;> omega
  refine ⟨l,fun _ m => m,?_,zero,Or.inl rfl,fun _ => rfl⟩
  intro a b c h ne same z
  exact removable ⟨a,b,c,h,ne,same,z⟩
termination_by l.length
decreasing_by
  have q := h.length_eq
  rw [List.length_append] at q
  omega

#print axioms reduce
end Book
end Fixed.Four
