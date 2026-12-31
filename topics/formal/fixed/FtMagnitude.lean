import FtGrowth

namespace Fixed.Ratios
variable {x a b : Int} {i j k w : Nat}

/-- If the smaller exponent is unique, an exact division cannot
    remove even one further factor of two. -/
theorem divideLow (hb : b%2=1) (hj : j < i)
    (eq : x*2^k = a*2^i + b*2^j) : k ≤ j := by
  apply Classical.byContradiction
  intro hg
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i by omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
  rw [hd,hr,Nat.add_right_comm,Nat.add_right_comm j 1 d,Nat.add_assoc j r,Nat.add_assoc j d,Int.pow_add 2 j,
      Int.pow_add 2 j d.succ,Int.mul_left_comm x,Int.mul_left_comm a,Int.mul_comm b,
      ←Int.mul_add] at eq
  have ne : (2:Int)^j ≠ 0 := Int.pow_ne_zero (by decide)
  have sub := congrArg (fun t : Int => t / 2^j) eq
  change (2:Int)^j * _ / (2:Int)^j = _ at sub
  rw [Int.mul_ediv_cancel_left _ ne,Int.mul_ediv_cancel_left _ ne] at sub
  simp only [Int.pow_succ, ←Int.mul_assoc] at sub
  omega

theorem gapSide (ha : a%2=1) (hb : b%2=1) (hx : x.natAbs < 2^w)
    (hw : b.natAbs < 2^w) (eq : x*2^k = a*2^i + b*2^j) :
    i ≤ j+w := by
  by_cases lt : j < i
  · have low := divideLow hb lt eq
    have eq' : a*2^i = x*2^k - b*2^j := by omega
    have abs := Int.natAbs_sub_le (x*2^k) (b*2^j)
    rw [←eq'] at abs
    simp only [Int.natAbs_mul,Int.natAbs_pow] at abs
    change a.natAbs * 2^i ≤ x.natAbs * 2^k + b.natAbs * 2^j at abs
    have h1 : 2^i ≤ a.natAbs * 2^i := Nat.le_mul_of_pos_left _ (by omega)
    have h2 := Nat.mul_le_mul_left x.natAbs (Nat.pow_le_pow_right (n:=2) (by decide) low)
    have h3 := Nat.mul_lt_mul_of_pos_right hx (show 0 < 2^j by exact Nat.pow_pos (by decide))
    have h4 := Nat.mul_lt_mul_of_pos_right hw (show 0 < 2^j by exact Nat.pow_pos (by decide))
    apply Classical.byContradiction
    intro leg
    have hi := Nat.pow_le_pow_right (n:=2) (by decide) (show w+j+1 ≤ i by omega)
    rw [Nat.pow_succ,Nat.pow_add] at hi
    omega
  · omega

/-- The physical integer x is the signed linear combination corresponding
    to the ratio e, after clearing all denominators. The positive odd letter
    types (possibly signed here) and their initial valuations are bounded by B.
    No oddness is imposed on the physical gate. -/
def Encodes (x e : Int) (B : Nat) :=
  ∃ (a b : Int) (va vb i j k : Nat), a%2=1 ∧ b%2=1 ∧ a.natAbs<2^B ∧ b.natAbs<2^B ∧
    va ≤ B ∧ vb ≤ B ∧ x*2^k = a*2^i + b*2^j ∧ e+va-vb = (i:Int)-j

theorem exponent_bound {e : Int} {B : Nat} (rep : Encodes x e B) (hx : x.natAbs < 2^w) :
    e.natAbs ≤ max w B + B := by
  obtain ⟨A,C,va,vb,r,s,t,ha,hc,wa,wc,hva,hvb,eq,ee⟩ := rep
  have ga := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_left w B)
  have gb := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_right w B)
  have one := gapSide ha hc (Nat.lt_of_lt_of_le hx ga) (Nat.lt_of_lt_of_le wc gb) eq
  rw [Int.add_comm] at eq
  have two := gapSide hc ha (Nat.lt_of_lt_of_le hx ga) (Nat.lt_of_lt_of_le wa gb) eq
  omega

theorem Layout.word {m B : Nat} (L : Layout m) (hm : 2 ≤ m)
    (rep : Encodes x (L.x m).exp B) (hw : x.natAbs < 2^w) :
    2^m ≤ 3*(max w B + B)+4 := by
  have he := L.exponential hm
  have hh := exponent_bound rep hw
  omega

end Fixed.Ratios
