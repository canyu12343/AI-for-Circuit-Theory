import ExRows
import ExCongr

/-!
Clear all dyadic denominators, remove multiples of the modulus, and
recover signed dyadic identities. The surviving words need not form an
interval of shifts. A deleted word becomes the numerical value zero.
-/

namespace Excess.Pad

variable {w z t a f : Nat}

def Sign (i : Int) : Prop := i = 1 ∨ i = -1

def SmallOrPad (w x : Nat) : Prop := x < 2^w ∨ modulus w ∣ x

def cut (w x : Nat) := if x < 2^w then x else 0

theorem cut_small (h : z < 2^w) : cut w z = z := ite_eq_left h

theorem cut_pad (h : modulus w ≤ z) : cut w z = 0 := by
  have he := modulus_big w
  exact ite_eq_right (by omega)

private theorem cut_bound (w z : Nat) : cut w z < 2^w := by
  have h := Nat.pow_pos (n := w) (by decide : 0 < 2)
  unfold cut
  split <;> omega

private theorem cut_sign (w z : Nat) {s : Int} (hs : Sign s) :
    (s * (cut w z : Int)).natAbs < 2^w := by
  rcases hs with rfl | rfl <;> simpa using cut_bound w z

private theorem cut_congr (h : SmallOrPad w z) : Congr w (z : Int) (cut w z : Int) := by
  by_cases hz : z < 2^w
  · rw [cut_small hz]
    rfl
  have dv : modulus w ∣ z := h.resolve_left hz
  unfold Congr cut
  rw [ite_eq_right hz, Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr dv)]
  simp

private theorem sign_rep {p : Rat} (h : Dyadic p) :
    ∃ (u v : Nat) (i : Int), Sign i ∧ p * 2^v = (i : Rat) * 2^u := by
  obtain ⟨u, v, h⟩ := h
  rcases h with h | h
  · exact ⟨u, v, 1, Or.inl rfl, by rw [h]; simp [Rat.one_mul]⟩
  · exact ⟨u, v, -1, Or.inr rfl, by rw [h]; simp; grind⟩

private theorem sign_power {s : Int} (h : Sign s) (a : Nat) :
    Dyadic ((s : Rat) * 2^a) := by
  rcases h with rfl | rfl
  · simpa [Rat.one_mul] using dyadic_pow a
  · have e : ((-1 : Int) : Rat) * 2^a = -(2^a) := by simp; grind
    rw [e]
    exact (dyadic_pow a).neg

private theorem clear (h : Four z t a f) :
    ∃ (s u v : Int) (i j k l : Nat), Sign s ∧ Sign u ∧ Sign v ∧
      (z : Int) * 2^i = s * t * 2^j + u * a * 2^k + v * f * 2^l := by
  obtain ⟨p, q, r, hp, hq, hr, eq⟩ := h
  obtain ⟨p1, p2, s, hs, sp⟩ := sign_rep hp
  obtain ⟨q1, q2, u, hu, uq⟩ := sign_rep hq
  obtain ⟨r1, r2, v, hv, vr⟩ := sign_rep hr
  refine ⟨s, u, v, p2+q2+r2, p1+q2+r2, q1+p2+r2, r1+p2+q2, hs, hu, hv, ?_⟩
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast,
    Rat.intCast_pow, Rat.intCast_ofNat]
  calc
    (z : Rat) * 2^(p2+q2+r2) =
        (p * 2^p2) * t * 2^(q2+r2) + (q * 2^q2) * a * 2^(p2+r2) +
        (r * 2^r2) * f * 2^(p2+q2) := by rw [eq]; grind
    _ = _ := by rw [sp, uq, vr]; grind

private theorem recover {s u v : Int} {i j k l : Nat}
    (hs : Sign s) (hu : Sign u) (hv : Sign v)
    (eq : (z : Int) * 2^i = s * t * 2^j + u * a * 2^k + v * f * 2^l) :
    Four z t a f := by
  have e := Rat.intCast_inj.mpr eq
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast,
    Rat.intCast_pow, Rat.intCast_ofNat] at e
  have d := (dyadic_pow i).inv
  have iv := Rat.inv_mul_cancel (2^i) (dyadic_pow i).ne_zero
  refine ⟨_, _, _, d.mul (sign_power hs j), d.mul (sign_power hu k),
    d.mul (sign_power hv l), ?_⟩
  calc
    (z : Rat) = (2^i)⁻¹ * (z * 2^i) := by grind
    _ = _ := by rw [e]; grind

theorem cut_four (hz : SmallOrPad w z) (ht : SmallOrPad w t)
    (ha : SmallOrPad w a) (hf : SmallOrPad w f) (h : Four z t a f) :
    Four (cut w z) (cut w t) (cut w a) (cut w f) := by
  obtain ⟨s, u, v, i, j, k, l, hs, hu, hv, eq⟩ := clear h
  have m := (cut_congr hz).mul (Congr.refl w (2^i))
  have n := ((Congr.refl w s).mul (cut_congr ht)).mul (Congr.refl w (2^j))
  have o := ((Congr.refl w u).mul (cut_congr ha)).mul (Congr.refl w (2^k))
  have p := ((Congr.refl w v).mul (cut_congr hf)).mul (Congr.refl w (2^l))
  rw [eq] at m
  have zsmall : (cut w z : Int).natAbs < 2^w := by simpa using cut_bound w z
  obtain ⟨_, _, _, _, lifted⟩ := rotation_lift zsmall (cut_sign w t hs)
    (cut_sign w a hu) (cut_sign w f hv) (m.symm.trans ((n.add o).add p))
  exact recover hs hu hv lifted

theorem cut_mix (hz : SmallOrPad w z) (ha : SmallOrPad w a)
    (hf : SmallOrPad w f) (h : Mix z a f) : Mix (cut w z) (cut w a) (cut w f) := by
  obtain ⟨p, q, hp, hq, he⟩ := h
  have zp : 0 < 2^w := Nat.pow_pos (by decide)
  have id : Four z a f 0 := ⟨p, q, 1, hp, hq, dyadic_one, by simp [Rat.add_zero]; exact he⟩
  obtain ⟨u, v, r, hu, hv, _, eq⟩ := cut_four hz ha hf (.inl zp) id
  rw [cut_small zp] at eq
  exact ⟨u, v, hu, hv, by simpa [Rat.add_zero] using eq⟩

end Excess.Pad
