import SlAll

namespace Shift.Count

/-- The shift is relative to the unshifted parent. The first port can
    be chosen freely, and p = 0 is allowed. -/
def raw (s : Bool) (p x y : Nat) : Nat :=
  ((2:Int)^p * (x:Int) + sign s * (y:Int)).natAbs

def Reduced (a z : Nat) : Prop :=
  (z = 0 ∨ z % 2 = 1) ∧ ∃ r, a = 2^r * z

theorem reduced_le {x y p q : Nat} (hx : x = 0 ∨ x%2 = 1) (h : p ≤ q)
    (eq : 2^p*x = 2^q*y) : x = y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add,Nat.mul_assoc] at eq
  have e := Nat.eq_of_mul_eq_mul_left (by exact Nat.pow_pos (by omega)) eq
  cases k with
  | zero => simpa using e
  | succ k =>
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at e
    rcases hx with h0|ho
    · have hz : 2^k * y = 0 := by omega
      have hy := (Nat.mul_eq_zero.mp hz).resolve_left (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      omega
    · omega

theorem reduced_unique {a x y : Nat} (hx : Reduced a x)
    (hy : Reduced a y) : x = y := by
  obtain ⟨h1,p,ep⟩ := hx
  obtain ⟨h2,q,eq⟩ := hy
  rcases Nat.le_total p q with h|h
  · exact reduced_le h1 h (ep.symm.trans eq)
  · exact (reduced_le h2 h (eq.symm.trans ep)).symm

noncomputable def reduced (a : Nat) : Nat := by
  classical
  exact if h : ∃ z, Reduced a z then Classical.choose h else 0

theorem reduced_eq {a x : Nat} (hx : Reduced a x) : reduced a = x := by
  have h : ∃ z, Reduced a z := ⟨x,hx⟩
  unfold reduced
  rw [dite_eq_left h]
  exact reduced_unique (Classical.choose_spec h) hx

noncomputable def capOp (S i x y : Nat) : Nat :=
  if i < S+1 then reduced (raw false i x y) else reduced (raw true (i-(S+1)) x y)

theorem capOp_slot {p S : Nat} (hp : p ≤ S) (s : Bool) (x y : Nat) :
    capOp S (slot (S+1) s p) x y = reduced (raw s p x y) := by
  cases s
  · simp [capOp,slot,show p < S+1 by omega]
  · simp [capOp,slot,Nat.not_lt.mpr (Nat.le_add_right (S+1) p)]

inductive Capped (S : Nat) : List Nat → Prop where
  | base : Capped S []
  | step {xs : List Nat} {x y z p : Nat} {s : Bool} (prev : Capped S xs)
      (hx : x ∈ 1 :: xs) (hy : y ∈ 1 :: xs) (hp : p ≤ S)
      (out : Reduced (raw s p x y) z) : Capped S (z :: xs)

def Under (S g z : Nat) : Prop :=
  ∃ xs, Capped S xs ∧ xs.length ≤ g ∧ z ∈ 1 :: xs

theorem cap_reach {S : Nat} {xs : List Nat} (h : Capped S xs) :
    Reach 1 (capOp S) (2*(S+1)) xs := by
  induction h with
  | base => exact .empty
  | @step xs x y z p s _ hx hy hp out ih =>
    have d := Reach.step ih hx hy (slot_range (n := S+1) s (p := p) (by omega))
    rw [capOp_slot hp, reduced_eq out] at d
    exact d

theorem cap_info {S g : Nat} {l : List Nat} (hl : l.Nodup)
    (h : ∀ x ∈ l, Under S g x) :
    l.length ≤ (g+1) * ((2*(2*(S+1)))^g * (2*(g+1))^(g+1)) := by
  refine all_distinct_bound 1 (capOp S) (2*(S+1)) g hl (by omega) ?_
  intro x hx
  obtain ⟨xs,hs,hg,ho⟩ := h x hx
  exact ⟨xs, cap_reach hs, ho, hg⟩

end Shift.Count
