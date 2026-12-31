import FgSigned
import FuShifts

namespace Fixed.Two
open Build Ratios
variable {x y z : Int} {i j k n w : Nat}

/-- Positive odd nonunit request of at most w magnitude bits. -/
structure Ask (w : Nat) (x : Int) : Prop where
  odd : Odd x
  big : 1<x
  fit : x<2^w

theorem Ask.one (h : Ask w x) : 1≤w := by
  have b:=h.big
  have f:=h.fit
  by_cases u : w=0
  · rw [u,Int.pow_zero] at f
    omega
  omega

/-- Either sign of a power, with its exponent remembered. -/
def Atom (i : Nat) (x : Int) : Prop := x=2^i ∨ x= -(2^i)

theorem pos (i : Nat) : (0:Int)<2^i := Int.pow_pos (by decide)

theorem monotone (h : i≤j) : (2:Int)^i≤2^j := by
  have a := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide) h)
  rw [Int.natCast_pow,Int.natCast_pow] at a
  exact a

theorem twice (h : i<j) : 2*(2:Int)^i≤2^j := by
  have z:=monotone (show i+1≤j from h)
  rw [Int.pow_succ,Int.mul_comm] at z
  exact z

theorem four (h : i+2≤j) : 4*(2:Int)^i≤2^j := by
  have z:=monotone h
  rw [Int.pow_add,Int.mul_comm] at z
  exact z

theorem eight (h : i+3≤j) : 8*(2:Int)^i≤2^j := by
  have z:=monotone h
  rw [Int.pow_add,Int.mul_comm] at z
  exact z

theorem sixteen (h : i+4≤j) : 16*(2:Int)^i≤2^j := by
  have z:=monotone h
  rw [Int.pow_add,Int.mul_comm] at z
  exact z

theorem raised (n : Nat) (h : Ask w x) : 0<(2:Int)^n*x ∧ (2:Int)^n*x<2^(n+w) := by
  rw [Int.pow_add]
  exact ⟨Int.mul_pos (pos n) h.odd.pos,Int.mul_lt_mul_of_pos_left h.fit (pos n)⟩

theorem multiple (x : Int) (h : i≤j) : (2:Int)^i ∣ 2^j*x :=
  ⟨2^(j-i)*x,by rw [←Int.mul_assoc,←Int.pow_add,Nat.add_sub_of_le h]⟩

theorem odd_low (n : Nat) (h : Odd x) : ¬(2:Int)^(n+1)∣2^n*x := by
  rintro ⟨y,e⟩
  rw [Int.pow_succ,Int.mul_assoc] at e
  exact h.odd ⟨y,Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (pos n)) e⟩

theorem only_zero (d : (2:Int)^i∣x) (lo : -2^i<x) (hi : x<2^i) : x=0 := by
  rcases Int.lt_trichotomy x 0 with h|h|h
  · have := Int.le_of_dvd (show 0< -x by omega) (Int.dvd_neg.mpr d)
    omega
  · exact h
  have := Int.le_of_dvd h d
  omega

theorem Atom.fromShift (s : Shift) : Atom s.n s.weight := by
  unfold Atom Shift.weight
  split <;> simp

theorem Atom.scale (a : Atom i x) (k : Nat) : Atom (i+k) (x*2^k) := by
  unfold Atom
  rcases a with rfl|rfl
  · exact .inl (Int.pow_add _ _ _).symm
  exact .inr (by rw [Int.neg_mul, Int.pow_add])

theorem Atom.bounds (a : Atom i x) : -(2^i)≤x ∧ x≤2^i := by
  have := pos i
  unfold Atom at a
  omega

theorem Atom.div (a : Atom i x) (g : k≤i) : (2:Int)^k∣x := by
  have d : (2:Int)^k ∣ 2^i := by simpa using multiple 1 g
  rcases a with rfl|rfl
  · exact d
  exact Int.dvd_neg.mpr d

theorem Atom.odd (a : Atom i x) : ¬(2:Int)^(i+1)∣x := by
  have d : ¬(2:Int)^(i+1)∣2^i := by simpa using odd_low i Odd.one
  rcases a with rfl|rfl
  · exact d
  exact fun h => d (Int.dvd_neg.mp h)

theorem Atom.not_target (a : Atom i y) (h : Ask w x) (n : Nat) : y≠2^n*x := by
  intro e
  by_cases z : i<n
  · exact a.odd (e.symm ▸ multiple x z)
  by_cases p : n<i
  · exact odd_low n h.odd (e ▸ a.div p)
  have m := Int.mul_lt_mul_of_pos_left h.big (pos n)
  rw [Int.mul_one] at m
  have q := a.bounds
  rw [show i=n by omega] at q
  omega

theorem Atom.nonzero (a : Atom i x) : x≠0 := by
  have := pos i
  unfold Atom at a
  omega

theorem Atom.opp (a : Atom i x) (b : Atom j y) (e : x+y=0) : i=j := by
  by_cases z : i<j
  · exact (a.odd (by rw [show x= -y by omega];exact Int.dvd_neg.mpr (b.div z))).elim
  by_cases p : j<i
  · exact (b.odd (by rw [show y= -x by omega];exact Int.dvd_neg.mpr (a.div p))).elim
  omega

theorem Atom.first (a : Atom i y) (b : Atom j z) (h : Ask w x)
    (e : y+z=2^n*x) (g : i<j) : i=n := by
  by_cases p : i<n
  · have f := Int.dvd_sub (multiple x p) (b.div g)
    rw [←e,Int.add_sub_cancel] at f
    exact (a.odd f).elim
  by_cases q : n<i
  · exact (odd_low n h.odd (by rw [←e];exact Int.dvd_add (a.div q) (b.div (by omega)))).elim
  omega

#print axioms Atom.first
end Fixed.Two
