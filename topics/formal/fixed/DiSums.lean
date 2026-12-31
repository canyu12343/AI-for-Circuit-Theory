import DiParity

namespace Fixed.Quad.Local

variable {a b c i j k : Nat} {x y z : Int}

theorem pole_sum (hx : Pole x) (hy : Pole y) (hz : Pole z)
    (e : x+y+2^k*z=0) : k≤1 := by
  apply Classical.byContradiction
  intro h
  have q : (4:Int) ≤ 2^k := mono (i:=2) (by omega)
  have f := hz.pow k
  unfold Power at f
  unfold Pole at hx hy
  omega

theorem Power.three (hx : Power i x) (hy : Power j y) (hz : Power k z)
    (e : x+y+z=0) : i≤j+1 ∧ j≤i+1 ∧ j≤k+1 ∧ k≤j+1 ∧ i≤k+1 ∧ k≤i+1 := by
  obtain ⟨s,p,rfl⟩ := hx.coeff
  obtain ⟨t,q,rfl⟩ := hy.coeff
  obtain ⟨u,r,rfl⟩ := hz.coeff
  rcases tie3 p.odd q.odd r.odd e with ⟨_,_,f⟩|⟨_,_,f⟩|⟨_,_,f⟩
  · have := pole_sum p q r f
    omega
  · have := pole_sum p r q f
    omega
  · have := pole_sum q r p f
    omega

theorem Power.near_exact (hx : Power i x) (hy : Power j y) (hi : 2<i)
    (lo : -2≤x+y) (up : x+y≤2) : i=j := by
  have ei : (8:Int) ≤ 2^i := mono (i:=3) hi
  have ej := pos j
  unfold Power at hx hy
  rcases Nat.lt_trichotomy i j with s|s|s
  · have q := mono (show i+1≤j from s)
    rw [Int.pow_succ] at q
    omega
  · exact s
  have q := mono (show j+1≤i from s)
  rw [Int.pow_succ] at q
  omega

theorem Power.near_one (hx : Power i x) (hy : Power j y) (hi : 2<i) (hj : 2<j)
    (lo : -12≤x+y) (up : x+y≤12) : i≤j+1 ∧ j≤i+1 := by
  have ei : (8:Int) ≤ 2^i := mono (i:=3) hi
  have ej : (8:Int) ≤ 2^j := mono (i:=3) hj
  unfold Power at hx hy
  by_cases s : j+2≤i
  · have q := mono s
    rw [Int.pow_add,show (2:Int)^2=4 by decide] at q
    omega
  by_cases t : i+2≤j
  · have q := mono t
    rw [Int.pow_add,show (2:Int)^2=4 by decide] at q
    omega
  omega

theorem Binom.large (h : Binom i x) (hi : 2<i) : 7≤x ∨ x≤ -7 := by
  obtain ⟨p,l,g,f,rfl⟩ := h
  have e : (8:Int) ≤ 2^i := mono (i:=3) hi
  unfold Power at g
  unfold Pole at f
  omega

theorem Binom.scale_large (h : Binom i x) (hi : 2<i) (k : Nat) :
    7≤2^k*x ∨ 2^k*x≤ -7 := by
  have e : (1:Int) ≤ 2^k := pos k
  rcases h.large hi with t|t
  · exact .inl (by
      have q := Int.mul_le_mul_of_nonneg_left t (Int.le_of_lt (pos k))
      omega)
  exact .inr (by
    have q := Int.mul_le_mul_of_nonneg_left t (Int.le_of_lt (pos k))
    omega)

theorem sum_small (hx : Pole x) (hy : Pole y) (hz : Binom i z) (hi : 2<i)
    (e : x+z+2^k*y=0) : i=k := by
  obtain ⟨p,l,g,f,rfl⟩ := hz
  have h := hy.pow k
  unfold Pole at hx f
  exact g.near_exact h hi (by omega) (by omega)

/-- Once the two low signs cancel, the remaining monomials
    must occupy exactly the two exponents of the third word. -/
theorem cancelled (hx : Power i x) (hy : Power j y) (hz : Binom k z)
    (hk : 2<k) (e : x+y+2^a*z=0) :
    (i=a ∧ j=a+k) ∨ (j=a ∧ i=a+k) := by
  obtain ⟨s,p,rfl⟩ := hx.coeff
  obtain ⟨t,q,rfl⟩ := hy.coeff
  rcases tie3 p.odd q.odd (hz.odd (by omega)) e with
      ⟨_,_,f⟩|⟨_,_,f⟩|⟨_,_,f⟩
  · have := hz.scale_large hk (a-i)
    unfold Pole at p q
    omega
  · have := sum_small p q hz hk f
    omega
  · have := sum_small q p hz hk f
    omega

/-- Same-sign low terms make a carry. Reduction modulo eight pins
    the third low term to that very position with the opposite sign. -/
theorem carried (x y : Int) (hx : Pole x) (hy : Pole y) (ne : x+y≠0)
    (h : 0<k) (div : (8:Int) ∣ x+y+2^k*z) (hz : Pole z) :
    k=1 ∧ x+y+2^k*z=0 := by
  unfold Pole at hx hy
  by_cases g : 3≤k
  · have d : (8:Int) ∣ 2^k*z := div_pow z (i:=3) g
    omega
  have q : k=1 ∨ k=2 := by omega
  have p := hz.pow k
  unfold Power at p
  rcases q with rfl|rfl
  · rw [Int.pow_one] at p
    omega
  rw [show (2:Int)^2=4 by decide] at p
  omega

end Fixed.Quad.Local
