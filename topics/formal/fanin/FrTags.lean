import FrLift

/-! Separation of label and offset within one block. -/
namespace FanIn.Separation

variable {g h p i j k u v x y : Nat}

private theorem base_form (hg : 3 ≤ g) :
    ∃ v, (g-1)^(2*g) = 1+v ∧ g*g ∣ v ∧ 0<v ∧ v < g^(2*g) := by
  have a : (g-1)^2 = 1+g*(g-2) := by
    obtain ⟨n,hn⟩ : ∃ n, g = n+2 := ⟨g-2, by omega⟩
    rw [hn, show n+2-1=n+1 by omega, show n+2-2=n by omega]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega
  obtain ⟨t, ht⟩ := linear_power a g
  rw [← Nat.pow_mul] at ht
  have big := Nat.pow_lt_pow_right (show 1<g-1 by omega) (show 0 < 2*g by omega)
  have small := Nat.pow_lt_pow_left (show g-1 < g by omega) (show 2*g ≠ 0 by omega)
  rw [Nat.pow_zero, ht] at big
  rw [ht] at small
  refine ⟨_, ht, ?_, by omega, by omega⟩
  refine ⟨(g-2)*(1+t), ?_⟩
  simp only [Nat.mul_add, Nat.mul_one]
  ac_rfl

private theorem base_coprime (hg : 3 ≤ g) : g.Coprime (g-1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h := Nat.gcd_add_self_left (g-1) 1
  rw [show 1+(g-1)=g by omega, Nat.gcd_one_left] at h
  exact h

private theorem tag_ne (hg : 3 ≤ g) (space : g^(2*g)*p ≤ g^k)
    (lt : i < j) (hj : j < p)
    (eq : (g-1)^i + g^k*x = (g-1)^j + g^k*y) : False := by
  have dv : g^k ∣ ((g-1)^j - (g-1)^i) := by
    refine ⟨x-y, ?_⟩
    rw [Nat.mul_sub]
    omega
  let d := j-i
  have ex : (g-1)^j = (g-1)^i * (g-1)^d := by
    rw [← Nat.pow_add, show i+d=j by dsimp [d]; omega]
  have dv' : g^k ∣ (g-1)^i * ((g-1)^d-1) := by
    rwa [Nat.mul_sub, Nat.mul_one, ← ex]
  have cp : (g^k).Coprime ((g-1)^i) := ((base_coprime hg).pow_left k).pow_right i
  obtain ⟨t, ht⟩ := cp.dvd_of_dvd_mul_left dv'
  have pos := Nat.pow_pos (n := d) (show 0 < g-1 by omega)
  have lo : (g-1)^d = 1+g^k*t := by omega
  obtain ⟨b, hb, db, pb, sb⟩ := base_form hg
  have dvd := gap_product (d := d) (k := k) (by omega : 0<g) hb db ⟨t,lo⟩
  have pd : 0 < d := by dsimp [d]; omega
  have ge := Nat.le_of_dvd (Nat.mul_pos pb pd) dvd
  have bd := Nat.mul_lt_mul_of_pos_right sb pd
  have be := Nat.mul_le_mul_left (g^(2*g)) (show d ≤ p by dsimp [d]; omega)
  omega

theorem tag_injective (hg : 3 ≤ g) (space : g^(2*g)*p ≤ g^k)
    (hi : i < p) (hj : j < p)
    (eq : (g-1)^i + g^k*x = (g-1)^j + g^k*y) : i=j := by
  rcases Nat.lt_trichotomy i j with l|e|r
  · exact False.elim (tag_ne hg space l hj eq)
  · exact e
  · exact False.elim (tag_ne hg space r hi eq.symm)

private theorem offset_ne (hg : 3 ≤ g) (hk : 0 < k) (lt : u < v)
    (eq : g^u * ((g-1)^i+g^k*x) = g^v * ((g-1)^j+g^k*y)) : False := by
  have dp := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow g lt) ((g-1)^j+g^k*y)
  rw [← eq, Nat.pow_succ] at dp
  have dd := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega : 0<g)) dp
  have dl : g ∣ (g-1)^i := (Nat.dvd_add_iff_left
    (Nat.dvd_mul_right_of_dvd (show g ∣ g^k from by simpa using (Nat.pow_dvd_pow g hk)) x)).mpr dd
  have one : g ∣ 1 := by
    apply ((base_coprime hg).pow_right i).dvd_of_dvd_mul_left
    simpa using dl
  have := Nat.dvd_one.mp one
  omega

/-- The bottom term fixes its label and its offset, and therefore the
residual payload, even though the coefficient can overlap later terms. -/
theorem recover (hg : 3 ≤ g) (space : g^(2*g)*p ≤ g^k) (hk : 0 < k)
    (hi : i < p) (hj : j < p)
    (eq : g^u * ((g-1)^i+g^k*x) = g^v * ((g-1)^j+g^k*y)) :
    i=j ∧ u=v ∧ x=y := by
  have same : u=v := by
    rcases Nat.lt_trichotomy u v with l|e|r
    · exact False.elim (offset_ne hg hk l eq)
    · exact e
    · exact False.elim (offset_ne hg hk r eq.symm)
  subst v
  have tags := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0<g)) eq
  have ii := tag_injective hg space hi hj tags
  subst j
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0<g))
    (Nat.add_left_cancel tags)⟩

end FanIn.Separation
