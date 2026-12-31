import FuSize
import FzLevel

namespace Fixed.Build
open Ratios Probes Four.Power

/-- An absolute constant. Both the address lists and the starting
    displacement of the probes are independent of m. -/
def reserve : Nat :=
  gap 0+room P+room Label.a.exps+room Label.b.exps+room Label.c.exps+
  room Label.ab.exps+room Label.ac.exps+room Label.bc.exps+room Label.d.exps

theorem reserve_total (s : Label) : Fits reserve s.total := by
  rw [←s.exps_weight]
  apply (room_ok s.exps).widen
  cases s <;> unfold reserve <;> omega

theorem reserve_value (s : Label) : Fits reserve s.value :=
  (reserve_total s).of_rep (repLabel s)

theorem shrink_odd {w d : Nat} {a b : Int}
    (h : Fits w a) (p : Odd b) (eq : a=2^d*b) : Fits w b :=
  h.of_rep ⟨b,p,⟨true,d⟩,eq⟩

theorem reserve_guard : Fits reserve guardOdd :=
  shrink_odd ((room_ok P).widen (v:=reserve) (by unfold reserve;omega))
    guard_odd_pos guard_scaled

def stack (m : Nat) := reserve+level m+2
def width (m : Nat) := 2*reserve+32+level m

variable {i m : Nat}

theorem roomy (m : Nat) : reserve ≤ stack m := by unfold stack; omega
theorem extra (m : Nat) : stack m + 1 ≤ width m := by unfold stack width; omega

theorem stack_label (m : Nat) (s : Label) : Fits (stack m) s.value :=
  (reserve_value s).widen (roomy m)

theorem X_fits (h : i ≤ m) : Fits (stack m) (X i) := by
  apply Fits.of_rep _ (repX i)
  have e : (xi i).n ≤ level m+1 :=
    Nat.le_trans (level_mono h) (Nat.le_succ _)
  exact ((reserve_total .a).shift (xi i) e).add
    ((reserve_total (leftLabel i)).widen (Nat.le_add_right _ _))

theorem Y_fits (h : i ≤ m) : Fits (stack m) (Y i) := by
  apply Fits.of_rep _ (repY i)
  have e : (eta i).neg.n ≤ level m+1 := for_eta h
  exact ((reserve_total .a).shift (eta i).neg e).add
    ((reserve_total (rightLabel i)).widen (Nat.le_add_right _ _))

theorem Z_fits (h : i ≤ m) : Fits (stack m) (Z i) := by
  apply Fits.of_rep _ (repZ i)
  have e : (eta i).n ≤ level m+1 := for_eta h
  exact ((reserve_total (leftLabel i)).shift (eta i) e).add
    ((reserve_total (rightLabel i)).widen (Nat.le_add_right _ _))

theorem request_fits (s : Assignment.Slot m) : Fits (width m) (request s.val) := by
  have x := (reserve_value (name s.val)).raised (Nat.le_refl (gap s.val))
  have y := reserve_guard.widen (Nat.le_add_right reserve (gap s.val))
  apply (y.add x).widen
  have q : gap s.val = gap 0+s.val := by simp [gap]
  have j : gap 0≤reserve := by unfold reserve; omega
  have t := linear m
  unfold width
  omega

#print axioms X_fits
#print axioms Y_fits
#print axioms Z_fits
#print axioms request_fits
end Fixed.Build
