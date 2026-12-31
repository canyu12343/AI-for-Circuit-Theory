import ExPadded

/-!
An explicit family of additional targets. Every added label has a legal
derivation from earlier labels in this same list, starting at the root.
-/

namespace Excess.Pad

def multiple (w i : Nat) := (2*i+1) * modulus w
def extra (w a : Nat) := (List.range (2^a)).map (multiple w)
def capacity (w a : Nat) := a + 1 + period w

/-- For a positive rational epsilon = u / v, this is the ceiling of
    v * (period w + 1) / u. The plus one removes a rounding loss. -/
def exponent (w u v : Nat) := (v * (period w + 1) + u - 1) / u

variable {w a i j x : Nat}

theorem multiple_strict (lt : i < j) : multiple w i < multiple w j :=
  Nat.mul_lt_mul_of_pos_right (by omega) (modulus_pos w)

theorem mem_extra : x ∈ extra w a ↔ ∃ i < 2^a, multiple w i = x := by
  simp [extra]

theorem extra_length (w a : Nat) : (extra w a).length = 2^a := by simp [extra]

theorem extra_padding (w a : Nat) : Padding w (extra w a) := by
  constructor
  · unfold extra List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_range (n := 2^a))
    intro i j ne eq
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (Nat.ne_of_lt (multiple_strict h)) eq
    · exact ne h
    · exact (Nat.ne_of_lt (multiple_strict h)) eq.symm
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_extra.mp hx
    rw [multiple, Nat.mul_mod, modulus_odd]
    omega
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_extra.mp hx
    exact ⟨2*i+1, Nat.mul_comm _ _⟩

theorem extra_fits (hx : x ∈ extra w a) : x < 2^capacity w a := by
  obtain ⟨i, h, rfl⟩ := mem_extra.mp hx
  have hi : 2*i+1 < 2^(a+1) := by rw [Nat.pow_succ]; omega
  have m : modulus w ≤ 2^(period w) := Nat.sub_le _ _
  rw [capacity, Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi (modulus_pos w))
    (Nat.mul_le_mul_left _ m)

private theorem factor_odd (j : Nat) (pos : 0 < j) : ∃ p i : Nat, j = 2^p * (2*i+1) := by
  by_cases h : j % 2 = 1
  · exact ⟨0, j/2, by rw [Nat.pow_zero, Nat.one_mul]; omega⟩
  · have h2 : 0 < j/2 := by omega
    have lt := Nat.div_lt_self pos (by decide : 1 < 2)
    obtain ⟨p, i, hp⟩ := factor_odd (j/2) h2
    refine ⟨p+1, i, ?_⟩
    calc
      j = 2*(j/2) := by omega
      _ = 2^(p+1)*(2*i+1) := by rw [hp, Nat.pow_succ]; grind
termination_by j

theorem first (w : Nat) : Mix (multiple w 0) 1 1 := by
  apply normalized_mix (p := period w) (r := 0)
  right; left
  simp [multiple, modulus]
  have p := Nat.pow_pos (n := period w) (by decide : 0 < 2)
  omega

theorem previous (pos : 0 < j) :
    ∃ i < j, Mix (multiple w j) (multiple w i) (multiple w 0) := by
  obtain ⟨p, i, eq⟩ := factor_odd j pos
  have big := Nat.le_mul_of_pos_left (2*i+1) (Nat.pow_pos (n := p) (by decide : 0 < 2))
  refine ⟨i, by omega, ?_⟩
  apply normalized_mix (p := p+1) (r := 0)
  left
  unfold multiple
  rw [eq, Nat.pow_succ]
  grind

theorem ceil_bound (w u v : Nat) (hu : 0 < u) :
    v * (period w + 1) ≤ u * exponent w u v := by
  unfold exponent
  have eq := Nat.div_add_mod (v * (period w + 1) + u - 1) u
  have r := Nat.mod_lt (v * (period w + 1) + u - 1) hu
  omega

/-- This bound uses the floor of the logarithm. Its integer form thus
    implies the real upper bound (1 + u/v) log₂ s for u,v positive. -/
theorem width_bound {u v : Nat} (ha : v * (period w + 1) ≤ u * a)
    (s : Nat) (hs : 2^a ≤ s) :
    v * capacity w a ≤ (v + u) * Nat.log2 s := by
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hs
  have log := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr hs
  apply Nat.le_trans _ (Nat.mul_le_mul_left (v+u) log)
  have eq : v * capacity w a = v * a + v * (period w + 1) := by
    unfold capacity
    grind
  rw [eq, Nat.add_mul]
  exact Nat.add_le_add_left ha _

end Excess.Pad
