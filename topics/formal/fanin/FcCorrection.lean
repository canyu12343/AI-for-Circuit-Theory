import FcGap
namespace FanIn

/-- Normalizing m and w as floors in base g, every sufficiently large
    n has a strictly increasing g-addition chain with endpoint exactly n
    and length c at most m + (19/20) m/((g-1)(w+1)).
    In particular the bound has a fixed savings over the proposed
    second term even with w rounded UP in the denominator. -/
theorem correction {g : Nat} (hg : 3 ≤ g) :
    ∃ N, ∀ n : Nat, N ≤ n →
      ∃ m w c : Nat, g^m ≤ n ∧ n < g^(m+1) ∧ g^w ≤ m ∧ m < g^(w+1) ∧
        Builds g n c ∧ 20*(g-1)*(w+1)*(c-m) ≤ 19*m := by
  refine ⟨g^(g^(start g+18)),fun n hn => ?_⟩
  have hg0 : 0 < g := by omega
  have hgt : 1 < g := by omega
  obtain ⟨m,lo,hi⟩ := some_power (by omega : 2 ≤ g)
    (Nat.lt_of_lt_of_le (Nat.pow_pos hg0) hn)
  have hm : g^(start g+18) ≤ m :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hgt).mp (Nat.lt_of_le_of_lt hn hi))
  obtain ⟨w,wl,wh⟩ := some_power (by omega : 2 ≤ g)
    (Nat.lt_of_lt_of_le (Nat.pow_pos hg0) hm)
  have hw : start g+18 ≤ w :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hgt).mp (Nat.lt_of_le_of_lt hm wh))
  obtain ⟨c,hc,he⟩ := strict_improvement hg (by omega : start g ≤ w) wl
    (Nat.lt_of_lt_of_le (Nat.pow_pos hg0) lo) hi
  refine ⟨m,w,c,lo,hi,wl,wh,hc,?_⟩
  let u := (g-1)*(c-m)
  have hl : 10*w*u ≤ 9*m := by
    rw [show 10*w*u=10*(g-1)*w*(c-m) by unfold u; ac_rfl]
    exact he
  rw [Nat.mul_assoc] at hl
  have hh := Nat.mul_le_mul_right u (by omega : 18 ≤ w)
  rw [show 20*(g-1)*(w+1)*(c-m)=20*(w*u+u) by
    rw [show w*u+u=(w+1)*u by rw [Nat.add_mul,Nat.one_mul]]; unfold u; ac_rfl]
  omega

theorem ternary {n m w : Nat} (large : cutoff (reserve 3 8 2 5) ≤ w)
    (hm : 3^w ≤ m) (hn : 0 < n) (size : n < 3^(m+1)) :
    ∃ c, Builds 3 n c ∧ 5*w*(c-m) ≤ 2*m :=
  rate (a:=3) (b:=8) (by decide) (by unfold Slope; decide) (by decide) large hm hn size

end FanIn

#print axioms FanIn.radix_bound
#print axioms FanIn.rate
#print axioms FanIn.ternary
#print axioms FanIn.correction
