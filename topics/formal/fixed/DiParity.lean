import Std

namespace Fixed.Quad
namespace Local

variable {a b c i j k : Nat} {x y z : Int}

def Pole (x : Int) : Prop := x = 1 ∨ x = -1

def Power (i : Nat) (x : Int) : Prop := x = 2^i ∨ x = -(2^i)

def Binom (i : Nat) (x : Int) : Prop :=
  ∃ h l : Int, Power i h ∧ Pole l ∧ x = h+l

def Placed (a i : Nat) (x : Int) : Prop :=
  ∃ p : Int, Binom i p ∧ x = 2^a*p

theorem pos (a : Nat) : (0 : Int) < 2^a := Int.pow_pos (by decide)

theorem mono (h : i ≤ j) : (2 : Int)^i ≤ 2^j := by
  rcases Nat.eq_or_lt_of_le h with rfl|lt
  · exact Int.le_refl _
  exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) lt)

theorem div_pow (x : Int) (h : i ≤ j) : (2 : Int)^i ∣ 2^j*x :=
  ⟨2^(j-i)*x, by rw [←Int.mul_assoc, ←Int.pow_add, Nat.add_sub_of_le h]⟩

theorem Power.dvd (h : Power i x) (le : j ≤ i) : (2 : Int)^j ∣ x := by
  have d : (2 : Int)^j ∣ 2^i := by simpa only [Int.mul_one] using div_pow 1 le
  rcases h with rfl|rfl
  · exact d
  · exact Int.dvd_neg.mpr d

theorem Power.eight (h : Power i x) (hi : 2 < i) : (8 : Int) ∣ x :=
  h.dvd (j:=3) hi

theorem Power.coeff (h : Power i x) : ∃ s : Int, Pole s ∧ x=2^i*s := by
  rcases h with rfl|rfl
  · exact ⟨1,.inl rfl,(Int.mul_one _).symm⟩
  · exact ⟨-1,.inr rfl,by rw [Int.mul_neg,Int.mul_one]⟩

theorem Power.scale (h : Power i x) (a : Nat) : Power (a+i) (2^a*x) := by
  rcases h with rfl|rfl
  · exact .inl (Int.pow_add _ _ _).symm
  · exact .inr (by rw [Int.mul_neg,Int.pow_add])

theorem Pole.pow (h : Pole x) (a : Nat) : Power a (2^a*x) := by
  rcases h with rfl|rfl
  · exact .inl (Int.mul_one _)
  · exact .inr (by rw [Int.mul_neg,Int.mul_one])

theorem Pole.odd (h : Pole x) : x%2=1 := by unfold Pole at h; omega

theorem Binom.odd (h : Binom i x) (hi : 0 < i) : x%2=1 := by
  obtain ⟨p,l,g,f,rfl⟩ := h
  have ed : (2:Int) ∣ p := g.dvd (j:=1) hi
  have := f.odd
  omega

theorem even_scaled (x : Int) (hi : 0<i) : (2^i*x)%2=0 := by
  have d : (2:Int) ∣ 2^i*x := div_pow x (i:=1) hi
  omega

theorem factor (le : a≤b) (x : Int) : 2^b*x=2^a*(2^(b-a)*x) := by
  rw [←Int.mul_assoc,←Int.pow_add,Nat.add_sub_of_le le]

theorem strip3 (ab : a≤b) (ac : a≤c)
    (e : 2^a*x+2^b*y+2^c*z=0) :
    x+2^(b-a)*y+2^(c-a)*z=0 := by
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (pos a))
  rw [Int.mul_add,Int.mul_add,Int.mul_zero,←factor ab,←factor ac]
  exact e

theorem strip2 (ab : a≤b) (e : 2^a*x+2^b*y=0) : x+2^(b-a)*y=0 := by
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (pos a))
  rw [Int.mul_add,Int.mul_zero,←factor ab]
  exact e

theorem tie2 (hx : x%2=1) (hy : y%2=1)
    (e : 2^a*x+2^b*y=0) : a=b ∧ x+y=0 := by
  rcases Nat.lt_trichotomy a b with ab|ab|ab
  · have q := strip2 (Nat.le_of_lt ab) e
    have p := even_scaled y (show 0<b-a by omega)
    omega
  · subst b
    have q := strip2 (Nat.le_refl _) e
    exact ⟨rfl,by simpa only [Nat.sub_self,Int.pow_zero,Int.one_mul] using q⟩
  have q := strip2 (Nat.le_of_lt ab) (show 2^b*y+2^a*x=0 by omega)
  have p := even_scaled x (show 0<a-b by omega)
  omega

private theorem firstTie (ab : a≤b) (ac : a≤c)
    (hx : x%2=1) (hy : y%2=1) (hz : z%2=1)
    (e : 2^a*x+2^b*y+2^c*z=0) :
    (a=b ∧ a<c ∧ x+y+2^(c-a)*z=0) ∨
    (a=c ∧ a<b ∧ x+z+2^(b-a)*y=0) := by
  have q := strip3 ab ac e
  rcases Nat.eq_or_lt_of_le ab with rfl|lt
  · rw [Nat.sub_self,Int.pow_zero,Int.one_mul] at q
    rcases Nat.eq_or_lt_of_le ac with rfl|ac
    · rw [Nat.sub_self,Int.pow_zero,Int.one_mul] at q
      omega
    exact .inl ⟨rfl,ac,q⟩
  have py := even_scaled y (show 0<b-a by omega)
  rcases Nat.eq_or_lt_of_le ac with rfl|lt'
  · rw [Nat.sub_self,Int.pow_zero,Int.one_mul] at q
    exact .inr ⟨rfl,lt,by omega⟩
  have pz := even_scaled z (show 0<c-a by omega)
  omega

/-- Three shifted odd summands can sum to zero only when the two
    smallest exponents tie. Return the equation after factoring them. -/
theorem tie3 (hx : x%2=1) (hy : y%2=1) (hz : z%2=1)
    (e : 2^a*x+2^b*y+2^c*z=0) :
    (a=b ∧ a<c ∧ x+y+2^(c-a)*z=0) ∨
    (a=c ∧ a<b ∧ x+z+2^(b-a)*y=0) ∨
    (b=c ∧ b<a ∧ y+z+2^(a-b)*x=0) := by
  by_cases h : a≤b ∧ a≤c
  · rcases firstTie h.1 h.2 hx hy hz e with p|p
    · exact .inl p
    exact .inr (.inl p)
  by_cases g : b≤c
  · have ba : b<a := by omega
    have e' : 2^b*y+2^c*z+2^a*x=0 := by omega
    rcases firstTie g (Nat.le_of_lt ba) hy hz hx e' with p|p
    · exact .inr (.inr p)
    · omega
  have ca : c<a := by omega
  have cb : c<b := by omega
  have e' : 2^c*z+2^a*x+2^b*y=0 := by omega
  rcases firstTie (Nat.le_of_lt ca) (Nat.le_of_lt cb) hz hx hy e' with p|p <;> omega

end Local
end Fixed.Quad
