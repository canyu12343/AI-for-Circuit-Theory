import ExPeriod

/-!
A four-term signed congruence gives a genuine four-term integer equality
after a common rotation and reduction of the individual offsets.
-/

namespace Excess.Pad

def Congr (w : Nat) (a b : Int) : Prop :=
  a % (modulus w : Int) = b % (modulus w : Int)

variable {w : Nat} {a b c d : Int}

theorem Congr.refl (w : Nat) (x : Int) : Congr w x x := rfl
theorem Congr.symm (p : Congr w a b) : Congr w b a := Eq.symm p
theorem Congr.trans (p : Congr w a b) (q : Congr w b c) : Congr w a c := Eq.trans p q

theorem Congr.add (p : Congr w a b) (q : Congr w c d) : Congr w (a+c) (b+d) := by
  unfold Congr at *
  rw [Int.add_emod, Int.add_emod b d, p, q]

theorem Congr.mul (p : Congr w a b) (q : Congr w c d) : Congr w (a*c) (b*d) := by
  unfold Congr at *
  rw [Int.mul_emod, Int.mul_emod b d, p, q]

theorem Congr.pow (p : Congr w a b) (e : Nat) : Congr w (a^e) (b^e) := by
  induction e with
  | zero => simp [Congr]
  | succ e ih => rw [Int.pow_succ, Int.pow_succ]; exact ih.mul p

private theorem congr_one (w : Nat) : Congr w (2^(period w)) 1 := by
  have eq : (2 : Nat)^period w = 1 + modulus w := by
    have p := Nat.pow_pos (n := period w) (by decide : 0 < 2)
    unfold modulus
    omega
  have cast : (2 : Int)^period w = 1 + (modulus w : Int) := by exact_mod_cast eq
  unfold Congr
  rw [cast, Int.add_emod_right]

theorem reduce_power (w e : Nat) : Congr w (2^e) (2^(e % period w)) := by
  have factor : (2 : Int)^e =
      2^(e % period w) * (2^period w)^(e / period w) := by
    rw [← Int.pow_mul, ← Int.pow_add, Nat.mod_add_div]
  rw [factor]
  have h := (congr_one w).pow (e / period w)
  rw [Int.one_pow] at h
  simpa using (Congr.refl w (2^(e % period w))).mul h

private theorem roll_term (w : Nat) (x : Int) (a r : Nat) :
    Congr w (x * 2^a * 2^r) (x * 2^((a+r) % period w)) := by
  rw [Int.mul_assoc, ← Int.pow_add]
  exact (Congr.refl w x).mul (reduce_power w _)

private theorem term_small {e : Nat} (ha : a.natAbs < 2^w)
    (he : e < 15 * (w+10)) : 8 * (a * 2^e).natAbs < 2^(period w) := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 + (w+e) ≤ period w by unfold period; omega)
  rw [Nat.pow_add, Nat.pow_add] at bound
  have lt := Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (n := e) (by decide : 0 < 2))
  rw [Int.natAbs_mul, Int.natAbs_pow]
  change 8 * (a.natAbs * 2^e) < 2^(period w)
  omega

private theorem signed_eq (h : Congr w a (b+c+d))
    (ha : 8 * a.natAbs < 2^(period w)) (hb : 8 * b.natAbs < 2^(period w))
    (hc : 8 * c.natAbs < 2^(period w)) (hd : 8 * d.natAbs < 2^(period w)) :
    a = b+c+d := by
  have dvd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  have m := Int.natAbs_sub_le a (b+c+d)
  have t := Int.natAbs_add_le (b+c) d
  have u := Int.natAbs_add_le b c
  have big := modulus_big w
  have p : 0 < 2^w := Nat.pow_pos (by decide)
  have lt : (a-(b+c+d)).natAbs < (modulus w : Int).natAbs := by
    rw [Int.natAbs_natCast]
    unfold modulus at big ⊢
    omega
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd lt
  omega

theorem rotation_lift {i j k l : Nat} (ha : a.natAbs < 2^w) (hb : b.natAbs < 2^w)
    (hc : c.natAbs < 2^w) (hd : d.natAbs < 2^w)
    (h : Congr w (a * 2^i) (b * 2^j + c * 2^k + d * 2^l)) :
    ∃ e f g t : Nat, a * 2^e = b * 2^f + c * 2^g + d * 2^t := by
  obtain ⟨r, ri, rj, rk, rl⟩ := rotation w i j k l
  have eq := h.mul (Congr.refl w (2^r))
  rw [Int.add_mul, Int.add_mul] at eq
  have final := ((roll_term w a i r).symm.trans eq).trans
    (((roll_term w b j r).add (roll_term w c k r)).add (roll_term w d l r))
  exact ⟨_, _, _, _, signed_eq final (term_small ha ri) (term_small hb rj)
    (term_small hc rk) (term_small hd rl)⟩

end Excess.Pad
