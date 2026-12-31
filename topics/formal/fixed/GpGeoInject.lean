import GpGeoScale

namespace Fixed.Tri.Geo
variable {m t u x y n : Nat} {a b f g : Tier}

private def Basic (m t x : Nat) :=
  x<4*Q ∨ x=start m ∨ x=h m ((t-15)/2)

private theorem basic (s : Spot m t 0 x) : Basic m t x := by
  rcases s with rfl|⟨_,rfl⟩
  · rw [coord_zero]
    exact .inl (by decide)
  unfold p owner
  split
  · exact .inl (show g₁<4*Q by decide)
  split
  · exact .inl (show g₂<4*Q by decide)
  split
  · exact .inr (.inl rfl)
  have eq : seed m ((t-15)/2+3) = h m ((t-15)/2) := by simp [seed]
  exact .inr (.inr eq)

private theorem reversed (hu : u<4*m+15) (hx : Basic m t x) (hy : Basic m u y)
    (ht : t<u) (lt : 0<b.val)
    (e : 4*b.val*t*Q+y=4*b.val*u*Q+x) : False := by
  have mn : 4*(u-t)*Q ≤ 4*b.val*(u-t)*Q :=
    Nat.mul_le_mul_right Q (Nat.mul_le_mul_right (u-t) (by omega))
  have mx : 4*b.val*(u-t)*Q ≤ 24*(u-t)*Q :=
    Nat.mul_le_mul_right Q (Nat.mul_le_mul_right (u-t) (by omega))
  have diff : x + 4*b.val*(u-t)*Q = y := by
    rw [Nat.mul_sub,Nat.sub_mul]
    have := Nat.mul_le_mul_right Q (Nat.mul_le_mul_left (4*b.val) (Nat.le_of_lt ht))
    omega
  have lo : x+4*(u-t)*Q≤y := by omega
  have hi : y≤x+24*(u-t)*Q := by omega
  clear mn mx diff e
  unfold Basic h start B Q at hx hy
  unfold Q at lo hi
  rcases hx with f|f|f <;> rcases hy with g|g|g <;> omega

theorem inject (ht : t<4*m+15) (hu : u<4*m+15)
    (s : Spot m t a x) (v : Spot m u a y) (h : a<b)
    (eq : coordinate m t b+y=coordinate m u b+x) : t=u := by
  have e : 4*b.val*t*Q+y=4*b.val*u*Q+x := by
    unfold coordinate at eq
    omega
  by_cases z : a=0
  · subst a
    have lt : 0<b.val := h
    rcases Nat.lt_trichotomy t u with r|r|r
    · exact (reversed hu (basic s) (basic v) r lt e).elim
    · exact r
    exact (reversed ht (basic v) (basic s) r lt e.symm).elim
  have px := unique_site s z
  have py := unique_site v z
  have e' : (4*b.val-4*a.val)*t*Q=(4*b.val-4*a.val)*u*Q := by
    unfold coordinate at px py
    rw [Nat.sub_mul,Nat.sub_mul,Nat.sub_mul,Nat.sub_mul]
    omega
  have p : a.val<b.val := h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<4*b.val-4*a.val)
    (Nat.eq_of_mul_eq_mul_right (by decide : 0<Q) e')

private theorem center {i j : Nat} (a : i*(4*start m)≤n+start m)
    (b : n≤j*(4*start m)+start m) : i≤j := by
  by_cases e : j<i
  · have p := Nat.mul_le_mul_right (4*start m) e
    rw [Nat.succ_mul] at p
    have := start_pos m
    omega
  omega

theorem indices (ht : t<4*m+15) (hu : u<4*m+15)
    (s : Spot m t a x) (v : Spot m t b (x+n)) (h : a<b)
    (q : Spot m u f y) (r : Spot m u g (y+n)) (k : f<g) : a=f ∧ b=g := by
  have x := range ht s v h
  have y := range hu q r k
  exact key h k (Nat.le_antisymm (center x.1 y.2.1) (center y.1 x.2.1))

end Fixed.Tri.Geo
