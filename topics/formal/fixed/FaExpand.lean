import FaScale
import FrBasis

namespace Fixed

/-- Value of an address word with nonnegative positions and coefficient +1. -/
def weight (w : List Int) : Int := (w.map (fun i => (2:Int)^i.toNat)).sum

theorem weight_nonneg (w : List Int) : 0 ≤ weight w := by
  induction w with
  | nil => simp [weight]
  | cons x xs ih =>
    have p : (0:Int)<2^x.toNat := Int.pow_pos (by decide)
    simp [weight] at ih ⊢
    omega

theorem weight_pos {w : List Int} (h : w ≠ []) : 0 < weight w := by
  cases w with
  | nil => exact (h rfl).elim
  | cons x xs =>
    have p : (0:Int)<2^x.toNat := Int.pow_pos (by decide)
    have u := weight_nonneg xs
    simp [weight] at u ⊢
    omega

theorem eval_addr_mul {k i : Int} {c : Term} (p : 0 ≤ c.exp+k) (a : 0 ≤ i) :
    (c.atAddr i).eval k = c.eval k * 2^i.toNat := by
  simp only [Term.eval, Term.atAddr]
  rw [show (c.exp+i+k).toNat=(c.exp+k).toNat+i.toNat by omega,Int.pow_add]
  by_cases h : c.pos = true <;> simp [h,Int.neg_mul]

theorem word_mul {k : Int} {c : Term} {w : List Int}
    (p : 0 ≤ c.exp+k) (a : ∀ i ∈ w, 0 ≤ i) :
    score k (Word.mk c w).terms = c.eval k * weight w := by
  induction w with
  | nil => simp [Word.terms,weight]
  | cons i is ih =>
    have e := ih (fun j m => a j (by simp [m]))
    change score k (c.atAddr i :: (Word.mk c is).terms) = _
    rw [score_cons,e,eval_addr_mul p (a i (by simp))]
    simp [weight, Int.mul_add]

namespace Four

variable {k : Int} {l r : List Token} {c : Fin 3}

@[simp] theorem coeffs_append : coeffs (l ++ r) = coeffs l ++ coeffs r := by
  simp [coeffs]

theorem coeffs_mem {t : Token} (m : t ∈ l) : t.2 ∈ coeffs l :=
  List.mem_map.mpr ⟨t,m,rfl⟩

theorem coeffs_subset (s : l ⊆ r) : coeffs l ⊆ coeffs r := by
  intro x m
  obtain ⟨t,mt,e⟩ := List.mem_map.mp m
  exact e ▸ coeffs_mem (s mt)

theorem proper_coeffs (p : Proper k (coeffs r)) (s : l ⊆ r) :
    Proper k (coeffs l) := fun _ m => p _ (coeffs_subset s m)

namespace Book

variable (B : Book)

@[simp] theorem expand_append : B.expand (l++r) = B.expand l ++ B.expand r := by
  simp [expand]

theorem expand_length (l : List Token) : (B.expand l).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change ((B.word t).terms ++ B.expand l).length = _
    simp only [List.length_append,ih,word,Word.terms,List.length_map,B.len,List.length_cons]
    omega

theorem expand_proper (p : Proper k (coeffs l)) : Proper k (B.expand l) := by
  intro x m
  obtain ⟨t,mt,xt⟩ := List.mem_flatMap.mp m
  obtain ⟨i,mi,e⟩ := List.mem_map.mp xt
  have a := B.nonneg t.1 i mi
  have b := p _ (coeffs_mem mt)
  rw [← e]
  simp only [word,Term.atAddr]
  omega

theorem score_expand_perm (k : Int) (h : l.Perm r) :
    score k (B.expand l) = score k (B.expand r) := by
  induction h with
  | nil => rfl
  | cons _ _ ih =>
    simp only [expand, List.flatMap_cons,score_append] at ih ⊢
    rw [ih]
  | swap => simp only [expand, List.flatMap_cons,score_append]; omega
  | trans _ _ ih it => exact ih.trans it

theorem score_color (p : Proper k (coeffs l)) (same : ∀ t ∈ l, t.1=c) :
    score k (B.expand l) = score k (coeffs l) * weight (B.words c) := by
  induction l with
  | nil => simp [expand,coeffs]
  | cons t ts ih =>
    have a := p _ (coeffs_mem (t:=t) (by simp))
    have b := ih (proper_cons.mp p).2 (fun x m => same x (by simp [m]))
    change score k ((Word.mk t.2 (B.words t.1)).terms ++ B.expand ts) =
      score k (t.2::coeffs ts) * _
    rw [score_append,b,word_mul a (B.nonneg t.1),same t (by simp),score_cons,Int.add_mul]

theorem color_iff (p : Proper k (coeffs l)) (same : ∀ t ∈ l, t.1=c) :
    score k (B.expand l) = 0 ↔ score k (coeffs l) = 0 := by
  have h := weight_pos (w:=B.words c) (by
    intro e
    have := B.len c
    simp [e] at this)
  rw [B.score_color p same,Int.mul_eq_zero]
  omega

#print axioms color_iff
end Book
end Four
end Fixed
