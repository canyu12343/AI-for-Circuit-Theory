import Std

/-!
Five candidate rotations suffice to avoid a common forbidden window for
four offsets. This is a discrete version of the circular-gap argument.
-/

namespace Excess.Pad

def period (w : Nat) := 16 * (w + 10)
def modulus (w : Nat) := 2^(period w) - 1

theorem period_pos (w : Nat) : 0 < period w := by unfold period; omega

theorem modulus_big (w : Nat) : 2^w < modulus w := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show w + 2 ≤ period w by unfold period; omega)
  rw [Nat.pow_add] at h
  have p : 0 < 2^w := Nat.pow_pos (by decide)
  unfold modulus
  omega

theorem modulus_pos (w : Nat) : 0 < modulus w := by
  exact Nat.lt_trans (Nat.pow_pos (by decide : 0 < 2)) (modulus_big w)

theorem modulus_odd (w : Nat) : modulus w % 2 = 1 := by
  have h : period w = (period w - 1) + 1 := by have := period_pos w; omega
  unfold modulus
  rw [h, Nat.pow_succ]
  have hp := Nat.pow_pos (n := period w - 1) (by decide : 0 < 2)
  omega

private def Bad (w e k : Nat) :=
  15 * (w + 10) ≤ e % period w + k * (w + 10) ∧
  e % period w + k * (w + 10) < period w

private theorem blocked {w e i j : Nat} (a : Bad w e i) (b : Bad w e j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have d := Nat.mul_le_mul_right (w + 10) (show i + 1 ≤ j by omega)
    rw [Nat.succ_mul] at d
    unfold Bad period at a b
    omega
  · exact h
  · have d := Nat.mul_le_mul_right (w + 10) (show j + 1 ≤ i by omega)
    rw [Nat.succ_mul] at d
    unfold Bad period at a b
    omega

private theorem blocker (w e : Nat) :
    ∃ i, ∀ k : Nat, k < 5 → k ≠ i →
      (e + k * (w + 10)) % period w < 15 * (w + 10) := by
  have one : ∃ i, ∀ k, Bad w e k → k = i := by
    by_cases h : ∃ i, Bad w e i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun _ hk => blocked hk hi⟩
    · exact ⟨0, fun k hk => False.elim (h ⟨k, hk⟩)⟩
  obtain ⟨i, hi⟩ := one
  refine ⟨i, ?_⟩
  intro k hk neq
  have clear : ¬ Bad w e k := fun h => neq (hi k h)
  have r := Nat.mod_lt e (period_pos w)
  have t := Nat.mul_le_mul_right (w + 10) (show k ≤ 4 by omega)
  rw [← Nat.mod_add_mod]
  by_cases lo : e % period w + k * (w + 10) < period w
  · rw [Nat.mod_eq_of_lt lo]
    unfold Bad at clear
    omega
  · have eq : e % period w + k * (w + 10) =
        (e % period w + k * (w + 10) - period w) + period w := by omega
    have gap : e % period w + k * (w + 10) - period w < 15 * (w + 10) := by
      unfold period at *
      omega
    rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans gap
      (show 15 * (w + 10) < period w by unfold period; omega))]
    exact gap

private theorem fifth (p q r s : Nat) :
    ∃ k, k < 5 ∧ k ≠ p ∧ k ≠ q ∧ k ≠ r ∧ k ≠ s := by
  by_cases e : ∃ k, k < 5 ∧ k ≠ p ∧ k ≠ q ∧ k ≠ r ∧ k ≠ s
  · exact e
  have sub : List.range 5 ⊆ [p, q, r, s] := by
    intro k hk
    have lt := List.mem_range.mp hk
    by_cases h : k ∈ [p, q, r, s]
    · exact h
    · simp at h
      exact False.elim (e ⟨k, lt, by grind⟩)
  have bound := List.nodup_range.length_le_of_subset sub
  simp at bound

theorem rotation (w a b c d : Nat) :
    ∃ r, (a + r) % period w < 15 * (w + 10) ∧
      (b + r) % period w < 15 * (w + 10) ∧
      (c + r) % period w < 15 * (w + 10) ∧
      (d + r) % period w < 15 * (w + 10) := by
  obtain ⟨aa, ha⟩ := blocker w a
  obtain ⟨bb, hb⟩ := blocker w b
  obtain ⟨cc, hc⟩ := blocker w c
  obtain ⟨dd, hd⟩ := blocker w d
  obtain ⟨k, hk, ka, kb, kc, kd⟩ := fifth aa bb cc dd
  exact ⟨k * (w + 10), ha k hk ka, hb k hk kb, hc k hk kc, hd k hk kd⟩

end Excess.Pad
