import GtBlend
import GtSaturated

namespace Fixed.Tri.Sweep
open Provide Tight
variable {m w l r : Nat}

theorem crossover (hm : 10≤m) : peak m<optimal m m := by
  have f := floor m m
  have q := Nat.mul_le_mul_left (start m-B m)
    (Nat.pow_le_pow_right (n:=2) (by decide) hm)
  have v : (start m-B m)*1024+B m ≤ optimal m m :=
    Nat.le_trans (Nat.add_le_add_right q _) f
  have hi := (sizes m).2.2.2.2.2
  have p := B_pos m
  unfold start at v hi
  omega

theorem static (hm : m≤9) :
    optimal m m<span m ∧ 2*optimal m (m-1)<peak m := by
  have u : optimal m m≤start m*512 := Nat.le_trans (top _ _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n:=2) (by decide) hm))
  have v : optimal m (m-1)≤start m*256 := Nat.le_trans (top _ _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n:=2) (by decide) (show m-1≤8 by omega)))
  have g := (sizes m).2.2.2.2.1
  have q := narrow m
  omega

/-- Simultaneous limits in the signed integer syntax, including small instances. -/
def Budget (m w l r : Nat) :=
  peak m<w ∧ span m≤l ∧ optimal m m≤l ∧ Frontier m w r

theorem static_budget (hm : m≤9) (a : peak m<w) (b : span m≤l) : Budget m w l r := by
  have u := static hm
  have q := narrow m
  unfold Budget Frontier
  omega

theorem insist (h : Feasible m w l r) : Budget m w l r := by
  have q := calibrated h
  by_cases e : 0<m
  · exact ⟨q.1,q.2,lower e h⟩
  exact static_budget (by omega) q.1 q.2

theorem realize (b : Budget m w l r) :
    ∃ s : Nat → Bool, Witness m w l r (network s m) := by
  obtain ⟨a,b,q,p,u,v⟩ := b
  by_cases hm : 0<m
  · by_cases sw : w<2*optimal m (m-1)
    · by_cases tw : w<2*(optimal m (m-1)-c)
      · refine ⟨onlyLast m,blend a b p q ?_ ?_⟩
        · exact fun j hj h => Nat.le_trans (room2 m j hj h) p
        exact fun j hj h => Nat.le_trans (right2 hm j hj h) (v tw)
      refine ⟨onlyFirst m,blend a b p q ?_ ?_⟩
      · exact fun j hj h => Nat.le_trans (room1 hm j hj h) (Nat.le_of_not_lt tw)
      exact fun j hj h => Nat.le_trans (right1 m j hj h) (u sw)
    refine ⟨fun _ => false,blend a b p q ?_ ?_⟩
    · exact fun j hj h => Nat.le_trans (room0 hm j hj h) (Nat.le_of_not_lt sw)
    exact fun j hj h => Nat.le_trans (right0 m j hj h) (Nat.zero_le _)
  refine ⟨fun _ => false,blend a b p q ?_ ?_⟩ <;> intro j hj _ <;> omega

/-- The entire menu is unchanged when requiring positive odd physical
    words or imposing a stronger explicit realization of every gate. -/
theorem exact_all : Feasible m w l r ↔ Budget m w l r := by
  refine ⟨insist,fun h => ?_⟩
  obtain ⟨_,g⟩ := realize h
  exact from_witness g (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem exact_positive :
    Feasible m w l r ↔ ∃ N, Witness m w l r N := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨_,g⟩ := realize (insist h)
    exact ⟨_,g⟩
  rintro ⟨_,e⟩
  exact from_witness e (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-- All three thresholds remain necessary and sufficient already at index ten. -/
theorem exact_large (hm : 10≤m) :
    Feasible m w l r ↔ optimal m m≤l ∧ Frontier m w r := by
  have := crossover hm
  have := narrow m
  rw [exact_all]
  unfold Budget Frontier
  omega

/-- The smaller instances are fully governed by the largest calibration. -/
theorem exact_small (hm : m≤9) : Feasible m w l r ↔ peak m<w ∧ span m≤l :=
  ⟨calibrated,fun h => exact_all.mpr (static_budget hm h.1 h.2)⟩

#print axioms exact_all
#print axioms exact_positive
#print axioms exact_large
#print axioms exact_small
end Fixed.Tri.Sweep
