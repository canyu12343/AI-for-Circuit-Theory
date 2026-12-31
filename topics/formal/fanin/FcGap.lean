import FcStrict

namespace FanIn

theorem sharp_ratio {g : Nat} (hg : 3 ≤ g) : Slope g 4 (5*(g-1)) := by
  by_cases he : g ≤ 5
  · have : g = 3 ∨ g = 4 ∨ g = 5 := by omega
    rcases this with rfl|rfl|rfl <;> unfold Slope <;> decide
  refine ⟨by omega,by omega,?_⟩
  have high : 4^5 ≤ g^4 := Nat.le_trans (by decide : 4^5 ≤ 6^4)
    (Nat.pow_le_pow_left (by omega) _)
  have le := Nat.pow_le_pow_left (four (g-1)) 5
  rw [Nat.sub_add_cancel (by omega : 1 ≤ g), ← Nat.pow_mul,Nat.mul_pow,
      ← Nat.pow_mul,Nat.mul_comm (g-1) 5] at le
  exact Nat.le_trans le (Nat.mul_le_mul_right _ high)

theorem some_power {g n : Nat} (hg : 2 ≤ g) (pos : 0<n) :
    ∃ m, g^m ≤ n ∧ n < g^(m+1) := by
  have h : n < g^n := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hg _)
  suffices ∀ k, n < g^k → ∃ m, g^m ≤ n ∧ n < g^(m+1) from this n h
  intro k
  induction k with
  | zero => simp; omega
  | succ k ih =>
    intro upper
    rcases Nat.lt_or_ge n (g^k) with l|l
    · exact ih l
    · exact ⟨k,l,upper⟩

def start (g : Nat) := cutoff (reserve 4 (5*(g-1)) 9 (10*(g-1)))

theorem strict_improvement {g w n m : Nat} (hg : 3 ≤ g) (big : start g ≤ w)
    (mw : g^w ≤ m) (pos : 0 < n) (hn : n < g^(m+1)) :
    ∃ c, Builds g n c ∧ 10*(g-1)*w*(c-m) ≤ 9*m :=
  rate (a:=4) (b:=5*(g-1)) hg (sharp_ratio hg) (by omega) big mw pos hn

end FanIn
