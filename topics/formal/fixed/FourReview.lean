import FgLevels

namespace Fixed.Low
open Ratios Build
open Probes (AtDepth)
variable {m w k : Nat} {N : Net}

theorem freeTwo (j : Nat) : AtDepth 2 (ask j) ∧ ∀ d, AtDepth d (ask j) → 2≤d := by
  constructor
  · have x : AtDepth 1 (unit 0) := .node .root .root (Emit.units _).gate
    have y : AtDepth 1 mark := .node .root .root Emit.make_mark.gate
    refine .node x y ?_
    exact ⟨⟨true,40000+j⟩,Shift.one,Shift.one,
      by simp only [ask,Shift.value_one,Int.one_mul,Int.add_comm];rfl⟩
  intro d h
  obtain ⟨n,u,v⟩ := leafCap h
  by_cases e : 2≤d
  · exact e
  have p := Nat.pow_le_pow_right (n:=2) (by decide) (show d≤1 by omega)
  exact (noFew v (by omega)).elim

def ShiftBound (N : Net) (m w : Nat) :=
    ∀ x y z, N.Hits m x → N.Hits m y → N.Hits m z →
      ∀ a b, EqAt a b x y z → a≤w ∧ b≤w

theorem allShifts (b : N.Bound m w) : ShiftBound N m w := by
  intro x y z u v s a c h
  exact shift_bound (b _ u).1 (b _ v).1 (b _ s).1 (b _ u).2 (b _ v).2 (b _ s).2 h

theorem counts (m : Nat) :
    4+3+3*(1+7+3)+(3+3*3)*m=12*m+40 ∧ 3+3*m=3*m+3 := by omega

/-- Explicit constants at m=64. No earlier slot assignments or
    target locations are prescribed. -/
theorem number64 {N : Net} (h : N.Run Gate 64) (ok : N.Has 64) :
    (∀ w, (N.X 64).natAbs < 2^w → 36893488147419103196928 ≤ w) ∧
    (∀ k, N.Last 64 k → 36893488147419103196891 ≤ k) := by
  constructor
  · intro w e
    have t := forced h ok e
    exact (show ∀ u : Nat, 36893488147419103232000 ≤ u+35072 → 36893488147419103196928 ≤ u by intro u;omega) _ t
  · intro k e
    have t := finalShift h ok e
    exact (show ∀ u : Nat, 36893488147419103232000 ≤ u+35109 → 36893488147419103196891 ≤ u by intro u;omega) _ t

/-- Depth four is necessary for a calibration target and attained
    by a single ordinary, positive, exact assignment. The exponential
    lower bound allows two incoming shifts per gate and arbitrary
    integer values and placements. At the two initial gates feeding
    the final variable, the shift-distance bound uses ordinary syntax. -/
theorem four (m : Nat) :
    (∀ j, Odd (calTarget j) ∧ Fits 40000 (calTarget j) ∧ AtDepth 4 (calTarget j) ∧
      ∀ d, AtDepth d (calTarget j) → 4≤d) ∧
    (∀ j<3*m, Odd (ask j) ∧ Fits (40016+3*m) (ask j) ∧ AtDepth 2 (ask j)) ∧
    (∃ N : Net, N.Run RealGate m ∧ N.Has m ∧ N.Bound m (280000*2^m) ∧
      ShiftBound N m (280000*2^m)) ∧
    (∀ N : Net, N.Run Gate m → N.Has m →
      (∀ w, (N.X m).natAbs < 2^w → 2000*2^m ≤ w+35072) ∧
      (∀ k, N.Last m k → 2000*2^m ≤ k+35109)) := by
  exact ⟨fun i => ⟨Emit.target_odd _,Emit.target_fit _,calFour _,fun _ => floor _⟩,
    fun j h => ⟨Emit.ask_odd _,lin h,(freeTwo _).1⟩,
    ⟨Emit.system,Emit.sys_run _,Emit.sys_has _,Emit.sys_bound _,allShifts (Emit.sys_bound _)⟩,
    fun _ run ok => ⟨fun _ => forced run ok, fun _ => finalShift run ok⟩⟩

#print axioms four
#print axioms cal_inj
#print axioms ask_inj
#print axioms separate
#print axioms number64
#print axioms counts
end Fixed.Low
