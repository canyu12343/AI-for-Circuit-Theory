import ExInteger

/-!
The dyadic relation used in the proofs is exactly the ordinary
two-input shift/add/subtract relation at an odd positive output.
No rounding is permitted.
-/

namespace Excess

def Shift (z a b : Nat) : Prop :=
  ∃ p r : Nat, z * 2^r = 2^p * a + b ∨ z * 2^r + b = 2^p * a ∨
    z * 2^r + 2^p * a = b

def Hardware (z a b : Nat) : Prop := Shift z a b ∨ Shift z b a

private theorem cancel_offsets {z d p q : Nat} (hz : z % 2 = 1) (a b : Int)
    (eq : (z : Int) * 2^d = a * 2^p + b * 2^q) :
    (∃ i r : Nat, (z : Int)*2^r = a*2^i + b) ∨
    (∃ j r : Nat, (z : Int)*2^r = b*2^j + a) := by
  induction p generalizing d q with
  | zero =>
    right
    exact ⟨q, d, by rw [eq, Int.pow_zero, Int.mul_one, Int.add_comm]⟩
  | succ p ih =>
    cases q with
    | zero =>
      left
      exact ⟨p+1, d, by rw [eq, Int.pow_zero, Int.mul_one]⟩
    | succ q =>
      rw [Int.pow_succ 2 p, Int.pow_succ 2 q, ← Int.mul_assoc, ← Int.mul_assoc b] at eq
      cases d with
      | zero => rw [Int.pow_zero, Int.mul_one] at eq; omega
      | succ d =>
        rw [Int.pow_succ, ← Int.mul_assoc] at eq
        exact ih (d := d) (q := q) (by omega)

private theorem orient {z a b p r : Nat} {u v : Int} (hz : z % 2 = 1)
    (hu : Pad.Sign u) (hv : Pad.Sign v)
    (eq : (z : Int) * 2^r = u * a * 2^p + v * b) : Shift z a b := by
  refine ⟨p, r, ?_⟩
  have hp : (0 : Int) < (z : Int)*2^r := by
    exact_mod_cast Nat.mul_pos (show 0 < z by omega)
      (Nat.pow_pos (n := r) (by decide : 0 < 2))
  have ha : (0 : Int) ≤ (a : Int)*2^p :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (Int.pow_pos (by decide)))
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · left
    have h : (z : Int)*2^r = 2^p*a+b := by grind
    exact_mod_cast h
  · right; left
    have h : (z : Int)*2^r + b = 2^p*a := by grind
    exact_mod_cast h
  · right; right
    have h : (z : Int)*2^r + 2^p*a = b := by grind
    exact_mod_cast h
  · have h : (z : Int)*2^r = -((a : Int)*2^p)-(b : Int) := by grind
    omega

theorem hardware_iff {z a b : Nat} (hz : z % 2 = 1) :
    Mix z a b ↔ Hardware z a b := by
  constructor
  · rintro ⟨p, q, hp, hq, eq⟩
    have h : Four z a b 0 := ⟨p, q, 1, hp, hq, dyadic_one,
      by simpa [Rat.add_zero] using eq⟩
    obtain ⟨r, s, t, u, e⟩ := Short.four_list h
    have f := (Short.four_eq ..).mp e
    have e' : (z : Int) * 2^r = s.sign * a * 2^s.exp + t.sign * b * 2^t.exp := by
      unfold Short.Pulse.value at f
      grind
    rcases cancel_offsets hz _ _ e' with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact Or.inl (orient hz s.ok t.ok h)
    · exact Or.inr (orient hz t.ok s.ok h)
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact normalized_mix h
    · exact (normalized_mix h).flip

inductive NativeLegal : Program → Prop
  | nil : NativeLegal []
  | step {g : Gate} {l : Program} (old : NativeLegal l)
      (left : g.a ∈ 1 :: labels l) (right : g.b ∈ 1 :: labels l)
      (odd : g.z % 2 = 1) (eq : Hardware g.z g.a g.b) : NativeLegal (g :: l)

theorem native_iff (l : Program) : NativeLegal l ↔ Legal l := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | step _ a f odd eq ih => exact .step ih a f odd ((hardware_iff odd).mpr eq)
  · intro h
    induction h with
    | nil => exact .nil
    | step _ a f odd eq ih => exact .step ih a f odd ((hardware_iff odd).mp eq)

/-- A change of signed representative, useful for checking construction
    steps on the unnormalized integer words. -/
def Represents (x : Nat) (A : Int) : Prop :=
  ∃ p : Rat, Dyadic p ∧ (A : Rat) = p * x

theorem from_words {z a b : Nat} {Z A B : Int}
    (rz : Represents z Z) (ra : Represents a A) (rb : Represents b B)
    (sum : Z = A+B) : Mix z a b := by
  obtain ⟨r, hr, ez⟩ := rz
  obtain ⟨p, hp, ea⟩ := ra
  obtain ⟨q, hq, eb⟩ := rb
  have inv := Rat.inv_mul_cancel r hr.ne_zero
  refine ⟨r⁻¹*p, r⁻¹*q, hr.inv.mul hp, hr.inv.mul hq, ?_⟩
  calc
    (z : Rat) = r⁻¹*(r*z) := by grind
    _ = _ := by rw [← ez, sum, Rat.intCast_add, ea, eb]; grind

end Excess
