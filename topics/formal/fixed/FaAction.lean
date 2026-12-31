import FaScale

namespace Fixed

/-- Numeric multiplication by a signed power of two. -/
def times (b : Bool) (d : Nat) (z : Int) : Int :=
  if b then 2^d * z else -(2^d * z)

/-- Apply the same sign and exponent translation to every term or word. -/
def shiftTerm (b : Bool) (j : Int) (x : Term) : Term := ⟨b == x.pos, x.exp+j⟩

def shiftWord (b : Bool) (j : Int) (w : Word) : Word :=
  ⟨shiftTerm b j w.coef, w.addr⟩

variable {k : Int} {l : List Term} {b : Bool} {j : Int}

theorem terms_shift (b : Bool) (j : Int) (w : Word) :
    (shiftWord b j w).terms = w.terms.map (shiftTerm b j) := by
  simp only [Word.terms,shiftWord,List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Term.atAddr,shiftTerm]
  omega

theorem words_shift (b : Bool) (j : Int) (ws : List Word) :
    (ws.map (shiftWord b j)).flatMap Word.terms =
      (ws.flatMap Word.terms).map (shiftTerm b j) := by
  rw [List.flatMap_map,List.map_flatMap]
  simp only [terms_shift]

theorem proper_shift (h : Int) (b : Bool) (j : Int) (l : List Term) :
    Proper h (l.map (shiftTerm b j)) ↔ Proper (j+h) l := by
  simp [Proper,shiftTerm,Int.add_assoc]

theorem eval_shift (h : Int) (b : Bool) (j : Int) (x : Term) :
    (shiftTerm b j x).eval h =
      if b then x.eval (j+h) else -x.eval (j+h) := by
  cases b <;> cases p : x.pos <;> simp [Term.eval,shiftTerm,p,Int.add_assoc]

theorem score_shift (h : Int) (b : Bool) (j : Int) (l : List Term) :
    score h (l.map (shiftTerm b j)) =
      if b then score (j+h) l else -score (j+h) l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,score_cons,eval_shift,ih,score_cons]
    cases b <;> simp [Int.neg_add]

theorem times_collect {d f m e : Nat} {v : Int} (b : Bool)
    (h : d+f=m+e) : times b d (2^f*v) = 2^m*times b e v := by
  cases b <;> simp only [times,Bool.false_eq_true,↓reduceIte,Int.mul_neg,
    ←Int.mul_assoc,←Int.pow_add,h]

theorem shift_repr {h j : Int} {d : Nat} (b : Bool) (proper : Proper k l)
    (e : j+h=k+d) :
    Proper h (l.map (shiftTerm b j)) ∧
      score h (l.map (shiftTerm b j)) = times b d (score k l) := by
  rw [proper_shift,score_shift,e,score_raise proper]
  exact ⟨proper_raise proper (by omega),rfl⟩

theorem shift_scaled {h j : Int} {d f m e : Nat} {v : Int} (b : Bool)
    (proper : Proper k l) (repr : score k l=2^f*v)
    (eq : j+h=k+d) (mass : d+f=m+e) :
    Proper h (l.map (shiftTerm b j)) ∧
      score h (l.map (shiftTerm b j)) = 2^m*times b e v := by
  obtain ⟨p,s⟩ := shift_repr b proper eq
  exact ⟨p,by rw [s,repr,times_collect b mass]⟩

theorem times_neg (b : Bool) (d : Nat) (z : Int) :
    times (!b) d z = -times b d z := by
  cases b <;> simp [times]

/-- A divided odd integer cannot lose a further factor of two. -/
theorem odd_scale {c v : Int} {s t : Nat} (odd : ¬ (2:Int) ∣ c)
    (h : 2^s*c = 2^t*v) : ∃ d : Nat, v=2^d*c := by
  by_cases le : t ≤ s
  · have p : (0:Int) < 2^t := Int.pow_pos (by decide)
    refine ⟨s-t,Int.eq_of_mul_eq_mul_left (by omega : (2:Int)^t ≠ 0) ?_⟩
    rw [← Int.mul_assoc,← Int.pow_add,show t+(s-t)=s by omega]
    exact h.symm
  have p : (0:Int) < 2^s := Int.pow_pos (by decide)
  have e : c = 2*(2^(t-s-1)*v) := by
    apply Int.eq_of_mul_eq_mul_left (by omega : (2:Int)^s≠0)
    rw [←Int.mul_assoc,←Int.mul_assoc,←Int.pow_succ,←Int.pow_add,
      show s.succ+(t-s-1)=t by omega]
    exact h
  exact (odd ⟨_,e⟩).elim

theorem odd_signed {c v : Int} {s t : Nat} {b : Bool} (odd : ¬ (2:Int) ∣ c)
    (h : times true s c=times b t v) : ∃ d : Nat, v=times b d c := by
  cases b with
  | true => exact odd_scale odd h
  | false =>
    change 2^s*c = -(2^t*v) at h
    rw [←Int.mul_neg] at h
    obtain ⟨d,hd⟩ := odd_scale odd h
    exact ⟨d,by simp [times]; omega⟩

#print axioms shift_scaled
#print axioms odd_signed
end Fixed
