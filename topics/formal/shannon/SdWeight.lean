import SdCount

/-! Recode any signed list into a nonadjacent list for counting.
No minimality theorem about signed digits is needed. -/

namespace Shift.Depth

/-- Signed representations with a budget. They may have repeated powers,
opposite signs, or exponents beyond the window being counted. -/
inductive Weight : Nat → Int → Prop
  | zero (n : Nat) : Weight n 0
  | add {n : Nat} {x : Int} (s : Bool) (p : Nat) (prev : Weight n x) :
      Weight (n+1) (x + signed s (2^p))

variable {n k h j S d H : Nat} {x : Int}

theorem Weight.weaken (p : Weight n x) (b : n ≤ k) : Weight k x := by
  induction p generalizing k with
  | zero => exact .zero _
  | add s i _ ih =>
    cases k with
    | zero => omega
    | succ k => exact .add s i (ih (by omega))

theorem Weight.unit (p : Weight n x) (s : Bool) : Weight (n+1) (x + signed s 1) := by
  simpa only [Int.pow_zero] using Weight.add s 0 p

theorem digit_as_power (i : Nat) :
    ∃ (s : Bool) (p : Nat), digit i = signed s (2^p) := by
  unfold digit
  exact ⟨_,_,rfl⟩

theorem Weight.of_val (l : List Nat) : Weight l.length (val l) := by
  induction l with
  | nil => exact .zero _
  | cons i l ih =>
    obtain ⟨s,p,e⟩ := digit_as_power i
    have h : val (i::l) = val l + signed s (2^p) := by
      simp [val,e,Int.add_comm]
    rw [h]
    exact .add s p ih

theorem merge_signs (s t : Bool) (p : Weight n x) :
    ∃ y, Weight (n+1) y ∧
      2*x + signed s 1 + signed t 1 = 2*y := by
  by_cases e : s = t
  · subst t
    refine ⟨_,p.unit s,?_⟩
    cases s <;> simp [signed] <;> omega
  refine ⟨x,p.weaken (by omega),?_⟩
  cases s <;> cases t <;> simp [signed] at * <;> omega

theorem Weight.parity (p : Weight n x) :
    (∃ y, Weight n y ∧ x = 2*y) ∨
    (∃ s y, 0 < n ∧ Weight (n-1) y ∧ x = 2*y + signed s 1) := by
  induction p with
  | zero => exact .inl ⟨0,.zero _,by omega⟩
  | @add n x s p _ ih =>
    cases p with
    | zero =>
      rw [Int.pow_zero]
      rcases ih with ⟨y,py,eq⟩|⟨t,y,hn,py,eq⟩
      · exact .inr ⟨s,y,by omega,py,by omega⟩
      obtain ⟨z,pz,ez⟩ := merge_signs t s py
      exact .inl ⟨z,pz.weaken (by omega),by omega⟩
    | succ p =>
      have e : signed s (2^(p+1)) = 2 * signed s (2^p) := by
        rw [signed_pow,Int.pow_one,Int.mul_comm]
      rcases ih with ⟨y,py,eq⟩|⟨t,y,hn,py,eq⟩
      · exact .inl ⟨_,.add s p py,by omega⟩
      have hz := Weight.add s p py
      exact .inr ⟨t,_,by omega,hz.weaken (by omega),by omega⟩

theorem Weight.shift_odd (p : Weight n x) (s : Bool) :
    ∃ (t : Bool) (y : Int), Weight n y ∧
      2*x + signed s 1 = 4*y + signed t 1 := by
  rcases p.parity with ⟨y,hy,e⟩|⟨t,y,hn,hy,e⟩
  · exact ⟨s,y,hy,by omega⟩
  by_cases eq : s = t
  · subst t
    refine ⟨!s,_,(hy.unit s).weaken (by omega),?_⟩
    cases s <;> simp [signed] at * <;> omega
  refine ⟨t,y,hy.weaken (by omega),?_⟩
  cases s <;> cases t <;> simp [signed] at * <;> omega

/-- One nonadjacent step: consume no digit and one bit, or a single
signed digit and two bits. -/
theorem Weight.step (p : Weight n x) :
    (∃ y, Weight n y ∧ x = 2*y) ∨
    (∃ s y, 0 < n ∧ Weight (n-1) y ∧ x = 4*y + signed s 1) := by
  rcases p.parity with h|⟨s,y,hn,py,eq⟩
  · exact .inl h
  obtain ⟨t,z,pz,e⟩ := py.shift_odd s
  exact .inr ⟨t,z,hn,pz,eq.trans e⟩

/-- The high word differs from a signed representation of weight at
most n+1 by an integral multiple of its own modulus. -/
theorem Circuit.weight (c : Circuit S d x) (cut : Cut S d j H) (hp : 0 < h)
    (allowed : tail d j ≤ n) : ∃ y, Weight (n+1) y ∧ (x/2^H)%2^h = y%2^h := by
  obtain ⟨l,m,err,_,_,bound,e⟩ := c.high cut h
  obtain ⟨k,_,ks,ke⟩ := signed_units h hp err
  have len : (l++k).length ≤ n+1 := by rw [List.length_append,ks];omega
  refine ⟨_,(Weight.of_val (l++k)).weaken len,?_⟩
  rw [val_append,ke,e,Int.add_mul_emod_self_right]

end Shift.Depth
