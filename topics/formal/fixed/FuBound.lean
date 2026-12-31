import FuCapacity

namespace Fixed.Build
open Ratios Four.Power Probes

def InRange (m : Nat) (x : Int) : Prop := Odd x ∧ Fits (width m) x

theorem stack_le (m : Nat) : stack m ≤ width m := Nat.le_trans (Nat.le_succ _) (extra m)

theorem reserve_le (m : Nat) : reserve ≤ width m :=
  Nat.le_trans (roomy m) (stack_le m)

variable {m i : Nat} {x : Int} {N : Net m}

theorem made_range {d : Nat} {cap : Int} {t : Probes.Tree}
    (h : Made cap d t) (size : Fits reserve cap) (u : t.uses x) :
    InRange m x := by
  obtain ⟨ox,le⟩ := h.bounded u
  exact ⟨ox,(size.shrink (Int.le_of_lt ox.pos) le).widen (reserve_le m)⟩

theorem inside_range {z : Int} (hz : Odd z) (fit : Fits (stack m) z)
    (u : (check z hz).uses x) : InRange m x := by
  obtain ⟨ox,le⟩ := check_bound z hz x u
  have bound := (fit.add (stack_label m .d)).widen (extra m)
  exact ⟨ox,bound.shrink (Int.le_of_lt ox.pos) le⟩

theorem test_range (hi : i<m) (j : Axis) (u : (tests i j).uses x) :
    InRange m x := by
  unfold tests at u
  split at u
  · exact inside_range _ (stack_label _ _) u
  split at u
  · exact inside_range _ (stack_label _ _) u
  exact inside_range _ (X_fits (i:=i+1) hi) u

/-- Every physical value in the program, including both inner nodes of
    every test and all internal nodes of all trees. -/
theorem Canonical.range (h : Canonical N) (u : N.Hits x) : InRange m x := by
  rcases u with rfl|⟨j,rfl⟩|u|u|⟨j,u⟩|⟨i,hi,u⟩
  · rw [h.guardEq]
    exact ⟨guard_odd_pos,reserve_guard.widen (reserve_le m)⟩
  · rw [h.probes]
    exact ⟨(request_gate j.val).out,request_fits j⟩
  · exact made_range h.g1 reserve_guard u
  · exact made_range h.g2 reserve_guard u
  · exact made_range (h.roots j).1 (reserve_value _) u
  rcases u with rfl|rfl|rfl|⟨j,u⟩
  · rw [h.x]
    exact ⟨(repX _).odd,(X_fits (i:=i+1) hi).widen (stack_le m)⟩
  · rw [h.y]
    exact ⟨(repY _).odd,(Y_fits (Nat.le_of_lt hi)).widen (stack_le m)⟩
  · rw [h.z]
    exact ⟨(repZ _).odd,(Z_fits (Nat.le_of_lt hi)).widen (stack_le m)⟩
  rw [h.checks] at u
  exact test_range hi j u

#print axioms Canonical.range
end Fixed.Build
