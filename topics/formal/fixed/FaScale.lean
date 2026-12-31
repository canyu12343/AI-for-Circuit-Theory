import FaBase

namespace Fixed

variable {k h i : Int} {l : List Term}

theorem eval_raise {x : Term} (p : 0 ≤ x.exp+k) (d : Nat) :
    x.eval (k+d) = 2^d * x.eval k := by
  have e : (x.exp + (k+d)).toNat = d+(x.exp+k).toNat := by omega
  unfold Term.eval
  rw [e, Int.pow_add]
  split
  · rfl
  exact (Int.mul_neg _ _).symm

theorem proper_raise (p : Proper k l) (le : k ≤ h) : Proper h l := by
  intro x m
  have := p x m
  omega

theorem score_raise (p : Proper k l) (d : Nat) :
    score (k+d) l = 2^d * score k l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have a := proper_cons.mp p
    rw [score_cons, score_cons, eval_raise a.1, ih a.2, Int.mul_add]

theorem score_raise_iff (p : Proper k l) (le : k ≤ h) :
    score h l = 0 ↔ score k l = 0 := by
  have h0 : (0:Int) < 2 ^ (h-k).toNat := Int.pow_pos (by decide)
  have e := score_raise p (h-k).toNat
  rw [show k+((h-k).toNat:Int)=h by omega] at e
  rw [e, Int.mul_eq_zero]
  omega

theorem same_zero (p : Proper k l) (q : Proper h l) :
    score h l = 0 ↔ score k l = 0 := by
  by_cases le : k≤h
  · exact score_raise_iff p le
  exact (score_raise_iff q (by omega : h≤k)).symm

theorem score_atAddr (h i : Int) (l : List Term) :
    score h (l.map (fun x => x.atAddr i)) = score (i+h) l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, score_cons, ih]
    simp [Term.eval,Term.atAddr,Int.add_assoc]

theorem proper_atAddr :
    Proper h (l.map (fun x => x.atAddr i)) ↔ Proper (i+h) l := by
  simp [Proper,Term.atAddr,Int.add_assoc]

/-- A word's address shift and an independent clearing exponent do not
    affect whether its coefficient list is a true zero. -/
theorem scale_iff (p : Proper k l)
    (q : Proper h (l.map (fun x => x.atAddr i))) :
    score h (l.map (fun x => x.atAddr i)) = 0 ↔ score k l = 0 := by
  rw [score_atAddr]
  exact same_zero p (proper_atAddr.mp q)

#print axioms scale_iff
end Fixed
