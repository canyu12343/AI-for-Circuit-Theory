import FgOff

namespace FanIn.Sample
noncomputable section
variable {p c x y : Nat}

theorem cancel_add_mod (hp : 0 < p) (h : (x+c)%p = (y+c)%p) : x%p = y%p := by
  have he := eqmod_cancel (x:=x) (y:=y) hp c
  unfold eqmod at he
  by_cases hh : x%p=y%p
  · exact hh
  · simp [h,hh] at he

theorem cancel_mul_aux (hp : 0 < p) (hc : p.Coprime c)
    (h : (c*x)%p = (c*y)%p) (hxy : x ≤ y) : x%p=y%p := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [Nat.mul_add, Nat.add_comm (c*x)] at h
  have hv : (0+c*x)%p = (c*v+c*x)%p := by simpa using h
  have hz : c*v%p=0 := by simpa using (cancel_add_mod hp hv).symm
  have hd := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hz)
  obtain ⟨s,hs⟩ := hd
  rw [hs, Nat.add_mul_mod_self_left]

theorem cancel_mul_mod (hp : 0 < p) (hc : p.Coprime c)
    (h : (c*x)%p = (c*y)%p) : x%p=y%p := by
  rcases Nat.le_total x y with ha|ha
  · exact cancel_mul_aux hp hc h ha
  · exact (cancel_mul_aux hp hc h.symm ha).symm

theorem unit_shift (hp : 0 < p) (hc : p.Coprime c) (x y : Nat) :
    ∃ r s : Nat, ∀ a b : Nat,
      eqmod p (x+c*a) (y+c*b) ≤ eqmod p (r+a) (s+b) := by
  by_cases he : ∃ u v : Nat, (x+c*u)%p=(y+c*v)%p
  · obtain ⟨u,v,hu⟩ := he
    refine ⟨v,u,?_⟩
    intro a b
    by_cases h : (x+c*a)%p=(y+c*b)%p
    · have heq : ((y+c*v)+(x+c*a))%p = ((x+c*u)+(y+c*b))%p := by
        rw [Nat.add_mod, Nat.add_mod (x+c*u), hu, h]
      rw [show y+c*v+(x+c*a)=c*(v+a)+(x+y) by grind,
          show x+c*u+(y+c*b)=c*(u+b)+(x+y) by grind] at heq
      have hb := cancel_mul_mod hp hc (cancel_add_mod hp heq)
      simp [eqmod,h,hb]
    · unfold eqmod
      rw [flag_false h]
      exact flag_nonneg _
  · refine ⟨0,0,?_⟩
    intro a b
    have h : (x+c*a)%p ≠ (y+c*b)%p := fun heq => he ⟨a,b,heq⟩
    unfold eqmod
    rw [flag_false h]
    exact flag_nonneg _

theorem pow_unit {g v : Nat} (hg : 0 < g) (hv : 0<v) (a : Nat) :
    (g^a).Coprime (g^v-1) := by
  have hu : (g^v).Coprime (g^v-1) := by
    unfold Nat.Coprime
    rw [Nat.gcd_self_sub_right (show 1 ≤ g^v from Nat.pow_pos hg)]
    exact Nat.coprime_one_right _
  have h := Nat.pow_dvd_pow g (show 1 ≤ v from hv)
  rw [Nat.pow_one] at h
  apply Nat.Coprime.pow_left
  unfold Nat.Coprime
  have he : Nat.gcd g (g^v-1) ∣ Nat.gcd (g^v) (g^v-1) :=
    Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) h) (Nat.gcd_dvd_right _ _)
  unfold Nat.Coprime at hu
  rw [hu] at he
  exact Nat.eq_one_of_dvd_one he

end
end FanIn.Sample
