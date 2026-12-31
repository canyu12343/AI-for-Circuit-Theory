import ExShort

/-!
Only integer relations with shifts below 6(w+3) need be tested on the
original board. The corresponding rational span obligations depend on
the label tuple, not on gate shifts or a candidate implementation.
-/

namespace Excess.Short

variable {n w : Nat} {b : Board n} {E : Table n}

theorem Pulse.abs (p : Pulse) : p.value.natAbs = 2^p.exp := by
  rw [Pulse.value, Int.natAbs_mul, Int.natAbs_pow]
  have h := p.ok
  rcases h with h | h <;> simp [h]

theorem Pulse.unique {p q : Pulse} (e : p.value = q.value) : p = q := by
  have h := congrArg Int.natAbs e
  rw [Pulse.abs, Pulse.abs] at h
  have ex := (Nat.pow_right_inj (by decide : 1 < 2)).mp h
  unfold value at e
  rw [ex] at e
  have sign := Int.eq_of_mul_eq_mul_right
    (Int.ne_of_gt (Int.pow_pos (m := q.exp) (by decide : (0 : Int) < 2))) e
  cases p
  cases q
  simp only [Pulse.mk.injEq]
  exact ⟨sign, ex⟩

structure Tests (b : Board n) (E : Table n) (w : Nat) : Prop where
  small : Pad.Small b w
  three : ∀ {c z a f}, b.copy z = some c → Ordinary b a → Ordinary b f →
    z ≠ a → z ≠ f → Test4 w z a f 0 → Span2 E z a f
  four : ∀ {c d z t a f}, b.copy z = some c → b.copy t = some d →
    d ≠ c → Ordinary b a → b.touch a ≠ some c → Ordinary b f →
    z ≠ f → Test4 w z t a f → Span3 E z t a f
  six : ∀ {x y z c d e}, b.copy x = some c → b.copy y = some d →
    b.copy z = some e → c ≠ d → c ≠ e → d ≠ e → ¬ Test6 w x y z

theorem Tests.separation (tests : Tests b E w) (lay : Layout b) : Separation b E := by
  have signal : ∀ {z c}, b.copy z = some c → z < 2^w :=
    fun h => tests.small _ (List.mem_cons_of_mem 1 (lay.requested h))
  constructor
  · intro c z a f hz oa of' neq ne h
    exact tests.three hz oa of' neq ne
      (short_three (signal hz) (tests.small _ oa) (tests.small _ of') h)
  · intro c d z t a f hz ht dc oa far of' ne h
    exact tests.four hz ht dc oa far of' ne
      (short_four (signal hz) (signal ht) (tests.small _ oa) (tests.small _ of') h)
  · intro x y z c d e hx hy hz cd ce de h
    exact tests.six hx hy hz cd ce de (short_six (signal hx) (signal hy) (signal hz) h)

theorem Tests.certify (tests : Tests b E w) (lay : Layout b) (pos : Positions b E)
    (tri : Triangles b E) : Certified b E :=
  ⟨lay, pos, tri, tests.separation lay⟩

end Excess.Short
