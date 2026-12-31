import SlPowers

namespace Shift.Count

/-- All positive odd targets having exactly t+2 bits. -/
def oddWords (t : Nat) : List Nat :=
  (List.range (2^t)).map fun i => 2^(t+1)+2*i+1

theorem word_mass (t : Nat) : (oddWords t).length = 2^t := by simp [oddWords]

theorem odd_clean (t : Nat) : (oddWords t).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (by intro a b hab; simp only [Ne] at *; omega) List.nodup_range

theorem odd_word {t x : Nat} :
    x ∈ oddWords t ↔ 2^(t+1) ≤ x ∧ x < 2^(t+2) ∧ x%2 = 1 := by
  simp only [oddWords,List.mem_map,List.mem_range]
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨(x-2^t*2)/2, by omega, by omega⟩

open Classical in
noncomputable def cheap (t g : Nat) :=
  (oddWords t).filter fun (x : Nat) => decide (Makes g x)

theorem cheap_spec {x t g : Nat} : x ∈ cheap t g ↔ x ∈ oddWords t ∧ Makes g x := by
  simp [cheap]

/-- A tail statement with no real analysis. At most a 2^(-s)
    fraction of t+2 bit odd inputs have programs of length at most g. -/
theorem lower_tail {t g k j s : Nat} (hw : t+2+1 ≤ 2^k) (hg : g+1 ≤ 2^j)
    (cut : (k+j+3)*g+k+2*j+2+s ≤ t) :
    (cheap t g).length * 2^s ≤ (oddWords t).length := by
  have h : (cheap t g).length ≤ 2^((k+j+3)*g+k+2*j+2) := by
    refine tally hw hg (Nat.le_refl _) ?_ ?_
    · unfold cheap; exact (odd_clean t).sublist List.filter_sublist
    intro x hx
    have hv := cheap_spec.mp hx
    exact ⟨(odd_word.mp hv.1).2.1,hv.2⟩
  refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
  rw [word_mass,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) cut

theorem some_hard {t g k j : Nat} (hw : t+2+1 ≤ 2^k) (hg : g+1 ≤ 2^j)
    (cut : (k+j+3)*g+k+2*j+2 < t) :
    ∃ x : Nat, 2^(t+1) ≤ x ∧ x < 2^(t+2) ∧ x%2 = 1 ∧ ¬Makes g x := by
  classical
  apply Classical.byContradiction
  intro no
  have le := tally hw hg (Nat.le_refl _) (odd_clean t) (by
    intro x hx
    have h := odd_word.mp hx
    exact ⟨h.2.1,Classical.byContradiction fun bad => no ⟨x,h.1,h.2.1,h.2.2,bad⟩⟩)
  rw [word_mass] at le
  exact Nat.not_lt_of_ge le (Nat.pow_lt_pow_right (by decide) cut)

end Shift.Count
