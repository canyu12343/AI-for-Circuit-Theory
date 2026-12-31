import FpNet

set_option exponentiation.threshold 65536
namespace Fixed.Low.Emit
open Ratios Probes Build

def span (m : Nat) := 40000*2^m

variable {i m : Nat}

theorem span_base (m : Nat) : 40000≤span m :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem span_step (h : i≤m) : 32768*2^i≤span m := by
  have q : 2^i ≤ 2^m := Nat.pow_le_pow_right (by decide) h
  unfold span
  omega

theorem amp_le (h : i≤m) : amp i ≤ span m := by
  have l := level_lt i
  have q := span_step h
  unfold amp K
  omega

theorem inc_le (h : i≤m) : inc i ≤ span m := by
  have l := next_le i
  have q := span_step h
  unfold inc K
  omega

theorem tag_le {j : Nat} (h : j<3*m) : 40000+j ≤ 2*span m := by
  have aux (n : Nat) : n<2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have := aux m
  unfold span
  omega

theorem unit_fit : ∀ j, Fits 40000 (unit j) := by
  unfold Fits
  exact all3 (by decide) (by decide) (by decide)

theorem pair_fit : ∀ j, Fits 40000 (pair j) := by
  unfold Fits
  exact all3 (by decide) (by decide) (by decide)

theorem mark_fit : Fits 40000 mark := by unfold Fits; decide
theorem A_fit : Fits 40000 A := unit_fit 0
theorem B_fit : Fits 40000 B := by unfold Fits; decide
theorem C_fit : Fits 40000 C := by unfold Fits; decide
theorem W_fit : Fits 40000 W := by unfold Fits; decide
theorem b_fit (i : Nat) : Fits 40000 (b i) := by unfold b; split <;> first | exact B_fit | exact C_fit
theorem c_fit (i : Nat) : Fits 40000 (c i) := by unfold c; split <;> first | exact B_fit | exact C_fit

theorem x_fit (h : i≤m) : Fits (3*span m) (x i) := by
  have p := span_base m
  exact ((A_fit.raised (amp_le h)).add
    ((b_fit i).widen (Nat.le_add_right _ _))).widen (by omega)

theorem y_fit (h : i≤m) : Fits (3*span m) (y i) := by
  have p := span_base m
  exact ((A_fit.raised (inc_le h)).add
    ((c_fit i).widen (Nat.le_add_right _ _))).widen (by omega)

theorem z_fit (h : i≤m) : Fits (3*span m) (z i) := by
  have p := span_base m
  exact (((b_fit i).raised (inc_le h)).add
    ((c_fit i).widen (Nat.le_add_right _ _))).widen (by omega)

theorem ask_fit {j : Nat} (h : j<3*m) : Fits (7*span m) (ask j) := by
  have p := span_base m
  exact ((mark_fit.widen (Nat.le_add_right _ _)).add
    (A_fit.raised (tag_le h))).widen (by omega)

theorem sub_fit {r : Nat} {x y : Int} (a : Fits r x) (b : Fits r y) : Fits (r+1) (x-y) := by
  rw [Int.sub_eq_add_neg]
  exact a.add (by unfold Fits; rw [Int.natAbs_neg]; exact b)

theorem first_fit (h : i<m) : Fits (7*span m) (first i).l := by
  have a := x_fit (Nat.le_of_lt h)
  have b := y_fit (Nat.le_of_lt h)
  have p := span_base m
  have ht : K≤span m := by unfold K; omega
  change Fits _ (l1 i)
  unfold l1
  split
  · exact ((a.raised ht).add (b.widen (Nat.le_add_right _ _))).widen (by omega)
  exact ((a.widen (Nat.le_add_right _ _)).add (b.raised ht)).widen (by omega)

theorem second_fit (h : i<m) : Fits (7*span m) (second i).l := by
  have p := span_base m
  exact (sub_fit (y_fit (Nat.le_of_lt h)) (z_fit (Nat.le_of_lt h))).widen (by omega)

theorem third_fit (h : i<m) : Fits (7*span m) (third i).l := by
  have p := span_base m
  have f := Nat.le_of_lt h
  exact (sub_fit ((x_fit f).raised (inc_le f))
    ((z_fit f).widen (Nat.le_add_right _ _))).widen (by omega)

#print axioms x_fit
#print axioms first_fit
#print axioms third_fit
end Fixed.Low.Emit
