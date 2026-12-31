import GtSpin

namespace Fixed.Tri.Sweep
open Ratios Build

variable {a b c : Shift} {x y z t : Int} {n p : Nat}

theorem divides (a : Shift) (x : Int) (h : n≤a.n) :
    (2:Int)^n ∣ a.weight*x := by
  have k : (2:Int)^n∣2^a.n := by
    exact ⟨2^(a.n-n),by rw [←Int.pow_add,Nat.add_sub_of_le h]⟩
  apply Int.dvd_mul_of_dvd_left
  unfold Shift.weight
  split
  · exact k
  exact Int.dvd_neg.mpr k

theorem nondiv (a : Shift) (h : Odd x) : ¬(2:Int)^(a.n+1) ∣ a.weight*x := by
  intro bad
  have k : (2:Int)^(a.n+1) ∣ 2^a.n*x := by
    unfold Shift.weight at bad
    split at bad
    · exact bad
    rw [Int.neg_mul] at bad
    exact Int.dvd_neg.mp bad
  obtain ⟨u,hu⟩ := k
  rw [Int.pow_succ,Int.mul_assoc] at hu
  have p : 0<(2:Int)^a.n := Int.pow_pos (by decide)
  exact h.odd ⟨u,Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p) hu⟩

/-- The unique least exponent cannot have an odd coefficient. -/
private theorem not_least (h : Odd x)
    (eq : a.weight*x + b.weight*y + c.weight*z = 2^n*t)
    (ab : a.n<b.n) (ac : a.n<c.n) (an : a.n<n) : False := by
  have r : (2:Int)^(a.n+1)∣2^n*t := divides ⟨true,n⟩ t an
  have q := Int.dvd_sub (Int.dvd_sub r (divides c z ac)) (divides b y ab)
  apply nondiv a h
  rw [←eq,Int.add_sub_cancel,Int.add_sub_cancel] at q
  exact q

theorem align (ox : Odd x) (oy : Odd y) (ot : Odd t)
    (eq : c.weight*z+(a.weight*x+b.weight*y)=2^n*t)
    (ab : a.n≠b.n) (bn : b.n≠n) : (c.n≤a.n ∨ n≤a.n) ∧ (n<a.n → c.n≤n) := by
  have e1 : a.weight*x+b.weight*y+c.weight*z=2^n*t := by
    rw [Int.add_comm _ (c.weight*z)]
    exact eq
  have e2 : b.weight*y+a.weight*x+c.weight*z=2^n*t := by
    rw [Int.add_comm (b.weight*y)]
    exact e1
  constructor
  · by_cases c1 : c.n≤a.n
    · exact .inl c1
    by_cases a1 : n≤a.n
    · exact .inr a1
    rcases Nat.lt_or_ge a.n b.n with p|p
    · exact (not_least ox e1 p (by omega) (by omega)).elim
    exact (not_least oy e2 (by omega) (by omega) (by omega)).elim
  intro q
  by_cases l : c.n≤n
  · exact l
  by_cases f : b.n<n
  · exact (not_least oy e2 (by omega) (by omega) f).elim
  have k : (2:Int)^(n+1)∣2^n*t := by
    rw [←eq]
    exact Int.dvd_add (divides c z (by omega))
      (Int.dvd_add (divides a x q) (divides b y (by omega)))
  exact (nondiv ⟨true,n⟩ ot k).elim

#print axioms align
end Fixed.Tri.Sweep
