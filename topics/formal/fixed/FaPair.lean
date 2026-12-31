import FaAddress

namespace Fixed

variable {k : Int} {x y : Term} {l : List Term}

theorem eval_cancel (k : Int) (eq : x.exp = y.exp) (neg : x.pos ≠ y.pos) :
    x.eval k + y.eval k = 0 := by
  cases e : x.pos <;> cases f : y.pos <;> simp [Term.eval,e,f,eq] at neg ⊢ <;> omega

theorem cancel_eval (px : 0 ≤ x.exp+k) (py : 0 ≤ y.exp+k)
    (eq : x.eval k + y.eval k = 0) : x.exp = y.exp ∧ x.pos ≠ y.pos := by
  have a : (0:Int) < 2 ^ (x.exp+k).toNat := Int.pow_pos (by decide)
  have b : (0:Int) < 2 ^ (y.exp+k).toNat := Int.pow_pos (by decide)
  have h : (2:Int) ^ (x.exp+k).toNat = 2 ^ (y.exp+k).toNat ∧ x.pos ≠ y.pos := by
    cases e : x.pos <;> cases f : y.pos <;> simp [Term.eval,e,f] at eq ⊢ <;> omega
  refine ⟨?_,h.2⟩
  by_cases lt : x.exp < y.exp
  · have u : (2:Int) ^ (x.exp+k).toNat < 2 ^ (y.exp+k).toNat :=
      Int.pow_lt_pow_of_lt (by decide) (by omega)
    omega
  by_cases gt : y.exp < x.exp
  · have u : (2:Int) ^ (y.exp+k).toNat < 2 ^ (x.exp+k).toNat :=
      Int.pow_lt_pow_of_lt (by decide) (by omega)
    omega
  omega

/-- If a chosen term has at most one possible partner, the latter
    cancels it exactly. No separation of that partner is assumed. -/
theorem pair_anchor (proper : Proper k (x::y::l)) (short : (x::y::l).length ≤ 128)
    (zero : score k (x::y::l) = 0) (far : ∀ z ∈ l, ¬near x z) :
    x.exp = y.exp ∧ x.pos ≠ y.pos := by
  obtain ⟨p,px,adj,s⟩ := neighborhood proper short zero x
  have e : l.filter p = [] := filter_nil (by
    intro z m
    cases h : p z with
    | true => exact (far z m (adj z h)).elim
    | false => rfl)
  cases h : p y with
  | false =>
    simp [px,h,e] at s
    exact (Term.ne_eval_zero k x s).elim
  | true =>
    simp [px,h,e] at s
    exact cancel_eval (proper x (by simp)) (proper y (by simp)) s

theorem cancel_words (k : Int) (ss : List Int) (eq : x.exp = y.exp)
    (neg : x.pos ≠ y.pos) :
    score k (Word.mk x ss).terms + score k (Word.mk y ss).terms = 0 := by
  induction ss with
  | nil => simp [Word.terms]
  | cons i is ih =>
    have e := eval_cancel (x:=x.atAddr i) (y:=y.atAddr i) k
      (by simp [Term.atAddr,eq]) neg
    simp only [Word.terms,List.map_cons,score_cons] at ih ⊢
    omega

def twoWords (p : List Int) (a b : Term) (tail : List Term) : List Term :=
  (Word.mk a p).terms ++ ((Word.mk b p).terms ++ tail)

theorem twoWords_perm {i : Int} {p : List Int} (m : i ∈ p)
    (a b : Term) (tail : List Term) :
    (twoWords p a b tail).Perm
      (a.atAddr i :: b.atAddr i :: twoWords (p.erase i) a b tail) := by
  have pa := (List.perm_cons_erase m).map a.atAddr
  have pb := (List.perm_cons_erase m).map b.atAddr
  have both := pa.append (pb.append_right tail)
  refine both.trans ?_
  exact (List.perm_middle (l₁:=(p.erase i).map a.atAddr)
    (l₂:=(p.erase i).map b.atAddr ++ tail) (a:=b.atAddr i)).cons (a.atAddr i)

theorem pivot_at {a b : Term} {p : List Int} {i : Int} {tail : List Term}
    (m : i ∈ p) (proper : Proper k (twoWords p a b tail))
    (short : (twoWords p a b tail).length ≤ 128)
    (zero : score k (twoWords p a b tail)=0)
    (far : ∀ z ∈ twoWords (p.erase i) a b tail, ¬near (a.atAddr i) z) :
    a.exp=b.exp ∧ a.pos≠b.pos ∧ score k tail=0 := by
  have perm := twoWords_perm m a b tail
  obtain ⟨eq,neg⟩ := pair_anchor ((proper_perm perm).mp proper)
    (by rw [←perm.length_eq]; exact short) ((score_perm perm).symm.trans zero) far
  change a.exp+i=b.exp+i at eq
  change a.pos≠b.pos at neg
  have e : a.exp=b.exp := by omega
  have d := cancel_words k p e neg
  simp only [twoWords,score_append] at zero
  exact ⟨e,neg,by omega⟩

#print axioms pivot_at
end Fixed
