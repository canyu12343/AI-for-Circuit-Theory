import ExPulse

/-! From scalar identities to short lists of integer terms. -/

namespace Excess.Short

variable {x y z t a f : Nat}

theorem four_list (h : Four z t a f) :
    ∃ d p q r, total id (fourTerms z t a f d p q r) = 0 := by
  obtain ⟨p, q, r, hp, hq, hr, eq⟩ := h
  obtain ⟨i, si⟩ := scale_from hp
  obtain ⟨j, sj⟩ := scale_from hq
  obtain ⟨k, sk⟩ := scale_from hr
  let d := i+j+k
  obtain ⟨u, hu⟩ := si d (by unfold d; omega)
  obtain ⟨v, hv⟩ := sj d (by unfold d; omega)
  obtain ⟨w, hw⟩ := sk d (by unfold d; omega)
  refine ⟨d, u, v, w, (four_eq ..).mpr ?_⟩
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_pow,
    Rat.intCast_natCast, Rat.intCast_ofNat]
  unfold Scaled at hu hv hw
  rw [hu, hv, hw, eq]
  grind

theorem six_list (h : Six x y z) :
    ∃ p q r s t u : Pulse, p ≠ q ∧ r ≠ s ∧ t ≠ u ∧
      total id (sixTerms x y z p q r s t u) = 0 := by
  obtain ⟨p, q, r, s, t, u, hp, hq, hr, hs, ht, hu, pq, rs, tu, eq⟩ := h
  obtain ⟨i, si⟩ := scale_from hp
  obtain ⟨j, sj⟩ := scale_from hq
  obtain ⟨k, sk⟩ := scale_from hr
  obtain ⟨l, sl⟩ := scale_from hs
  obtain ⟨m, sm⟩ := scale_from ht
  obtain ⟨n, sn⟩ := scale_from hu
  let d := i+j+k+l+m+n
  obtain ⟨p', ep⟩ := si d (by unfold d; omega)
  obtain ⟨q', eq'⟩ := sj d (by unfold d; omega)
  obtain ⟨r', er⟩ := sk d (by unfold d; omega)
  obtain ⟨s', es⟩ := sl d (by unfold d; omega)
  obtain ⟨t', et⟩ := sm d (by unfold d; omega)
  obtain ⟨u', eu⟩ := sn d (by unfold d; omega)
  refine ⟨p', q', r', s', t', u', scaled_ne ep eq' pq, scaled_ne er es rs,
    scaled_ne et eu tu, (six_eq ..).mpr ?_⟩
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub,
    Rat.intCast_natCast, Rat.intCast_ofNat]
  unfold Scaled at ep eq' er es et eu
  rw [ep, eq', er, es, et, eu]
  calc
    _ = ((p-q)*x + (r-s)*y + (t-u)*z) * 2^d := by grind
    _ = _ := by rw [eq]; simp

end Excess.Short
