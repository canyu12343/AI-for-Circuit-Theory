import RootCycle

/-!
Four terms suffice for the arithmetic support argument: three units at 3 and
one term of valuation one. This part never enumerates possible slopes.
-/

namespace RootThree

def disc (h k : Mon) (v : Seq) : Seq := fun n =>
  v n + h.act (h.act v) n + k.act (k.act v) n
  - h.act v n - k.act v n - h.act (k.act v) n

theorem Shift.discShift {a : Int} {y : Rat} {v : Seq} (p : Shift a y v)
    (h k : Mon) : Shift a y (disc h k v) := by
  intro n
  have p₀ := p n
  have p₁ := p.mono h n
  have p₂ := p.mono k n
  have p₃ := (p.mono h).mono h n
  have p₄ := (p.mono k).mono k n
  have p₅ := (p.mono k).mono h n
  unfold disc
  grind only

theorem Vanishes.residue {f g h k : Mon} {v : Seq} (P : Vanishes f g h k)
    (s : Shift f.s (-f.r) v)
    (n : Int) :
    disc h k v n + (-g.r) * disc h k v (n+g.s) +
      (-g.r)*(-g.r) * disc h k v (n+g.s+g.s) = 0 := by
  have q := P.sample v (fun _ => 1) n
  have fs : f.act v = Mon.scale (-1) v := Shift.negAct s
  simp only [expanded, Rat.one_mul, Mon.act_mul, fs, Mon.act_scale] at q
  simp only [disc, Mon.act, Mon.scale] at q ⊢
  grind only

theorem Vanishes.disc_zero {f g h k : Mon} {v : Seq} (P : Vanishes f g h k)
    (hf : UnitThree f.r) (hg : UnitThree g.r) (ha : f.s % 3 ≠ 0)
    (s : Shift f.s (-f.r) v) (n : Int) :
    disc h k v n = 0 :=
  cancel_cycl ha hf.neg.ne hg.neg.ne (s.discShift h k) (P.residue s) n

theorem cubic {h k : Mon} {v : Seq}
    (z : ∀ n, disc h k v n = 0) (n : Int) :
    v n + h.r*h.r*h.r * v (n+h.s+h.s+h.s) +
      k.r*k.r*k.r * v (n+k.s+k.s+k.s) = 3*(h.r*k.r*v (n+h.s+k.s)) := by
  have p : disc h k v n + h.r * disc h k v (n+h.s) + k.r * disc h k v (n+k.s) = 0 := by
    rw [z, z, z]
    grind only
  simp only [disc, Mon.act, Int.add_left_comm, Int.add_comm] at p ⊢
  grind only

theorem no_single {z t : Rat} (u : z ≠ 0 → UnitThree z) (h : UnitThree t) :
    z ≠ 3*t := by
  intro e
  have hn : z ≠ 0 := by rw [e]; exact prod_ne (by grind only) h.ne
  exact (u hn).notTriple h e

theorem two_of_three {x y z t : Rat} (hx : x ≠ 0 → UnitThree x)
    (hy : y ≠ 0 → UnitThree y) (hz : z ≠ 0 → UnitThree z)
    (ht : UnitThree t) (e : x+y+z=3*t) :
    (x ≠ 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ z ≠ 0) ∨ (y ≠ 0 ∧ z ≠ 0) := by
  have nx := no_single hx ht
  have ny := no_single hy ht
  have nz := no_single hz ht
  grind only

theorem divisibility_pair {a c d n : Int} (ha : a % 3 ≠ 0)
    (hn : n+c+d=0)
    (h : (a ∣ n ∧ a ∣ n+c+c+c) ∨ (a ∣ n ∧ a ∣ n+d+d+d) ∨
        (a ∣ n+c+c+c ∧ a ∣ n+d+d+d)) :
    a ∣ c ∧ a ∣ d := by
  rcases h with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · have s : a ∣ c := strip_three ha (by
      rw [show 3*c = (n+c+c+c)-n by omega]
      exact Int.dvd_sub q p)
    have e : a ∣ d := by
      rw [show d = 0-(n+c) by omega]
      exact Int.dvd_sub (Int.dvd_zero _) (Int.dvd_add p s)
    exact ⟨s,e⟩
  · have s : a ∣ d := strip_three ha (by
      rw [show 3*d = (n+d+d+d)-n by omega]
      exact Int.dvd_sub q p)
    have e : a ∣ c := by
      rw [show c = 0-(n+d) by omega]
      exact Int.dvd_sub (Int.dvd_zero _) (Int.dvd_add p s)
    exact ⟨e,s⟩
  · constructor
    · apply strip_three ha
      rw [show 3*c=(n+c+c+c)+(n+c+c+c)+(n+d+d+d) by omega]
      exact Int.dvd_add (Int.dvd_add p p) q
    · apply strip_three ha
      rw [show 3*d=(n+d+d+d)+(n+d+d+d)+(n+c+c+c) by omega]
      exact Int.dvd_add (Int.dvd_add q q) p

theorem supported {u : Rat} {f : Mon} {n : Int}
    (h : u * base f n ≠ 0) : f.s ∣ n := by
  by_cases t : f.s ∣ n
  · exact t
  · exact False.elim (h (by rw [base_off t, Rat.mul_zero]))

theorem sampled_unit {u : Rat} {f : Mon} {n : Int}
    (hf : UnitThree f.r) (hu : UnitThree u) (h : u * base f n ≠ 0) :
    UnitThree (u * base f n) :=
  hu.mul (base_unit hf (supported h))

theorem four_terms {f h k : Mon} (hf : UnitThree f.r) (hh : UnitThree h.r)
    (hk : UnitThree k.r) (ha : f.s % 3 ≠ 0)
    (z : ∀ n, disc h k (base f) n = 0) : f.s ∣ h.s ∧ f.s ∣ k.s := by
  let n := -(h.s+k.s)
  have hn : n+h.s+k.s=0 := by unfold n; omega
  have eq := cubic z n
  rw [hn, base_zero, Rat.mul_one] at eq
  have p₀ : base f n ≠ 0 → f.s ∣ n := by
    intro hn
    exact supported (u := 1) (by rw [Rat.one_mul]; exact hn)
  have e := two_of_three (fun w => base_unit hf (p₀ w))
    (sampled_unit hf ((hh.mul hh).mul hh))
    (sampled_unit hf ((hk.mul hk).mul hk)) (hh.mul hk) eq
  apply divisibility_pair ha hn
  rcases e with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact .inl ⟨p₀ p, supported q⟩
  · exact .inr (.inl ⟨p₀ p, supported q⟩)
  · exact .inr (.inr ⟨supported p, supported q⟩)

end RootThree
