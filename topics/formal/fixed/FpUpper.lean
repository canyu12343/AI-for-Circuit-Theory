import FpRange

set_option exponentiation.threshold 65536
namespace Fixed.Low.Emit
open Ratios Probes Build

variable {m i j : Nat} {a b c v : Int}

def Good (m : Nat) (v : Int) := Odd v ∧ Fits (7*span m) v

theorem safe_good (s : Safe v) : Good m v :=
  ⟨s.1,s.2.widen (by have := span_base m; omega)⟩

theorem rep_good {n : Int} (u : Rep n) (fit : Fits (7*span m) n) : Good m u.value :=
  ⟨u.odd,fit.of_rep u⟩

theorem cell_good (P : Plan a b c) (h : j<3*m) (l : Fits (7*span m) P.l)
    (w : Fits (3*span m) c) (q : P.q.n≤span m) (f : P.f≤2*span m)
    (u : (P.cell j).uses v) : Good m v := by
  have p := span_base m
  rcases u with rfl|rfl|rfl
  · exact rep_good P.left l
  · have t := (w.shift P.q q).raised (tag_le h)
    have d := (mark_fit.raised f).widen (v:=3*span m+span m+2*span m) (by omega)
    exact rep_good (P.right j) ((t.add d).widen (by omega))
  exact ⟨ask_odd j,ask_fit h⟩

theorem test_good (h : i<m) (k : Axis) (u : (test i k).uses v) : Good m v := by
  have p := span_base m
  have x := amp_le (Nat.le_of_lt h)
  have y := inc_le (Nat.le_of_lt h)
  unfold test at u
  split at u
  · refine cell_good (first i) (j:=3*i) (by omega) (first_fit h)
      (W_fit.widen (by omega)) (Nat.zero_le _) ?_ u
    change f1 i ≤ _
    unfold f1
    split <;> omega
  split at u
  · refine cell_good (second i) (j:=3*i+1) (by omega) (second_fit h)
      ((pair_fit _).widen (by omega)) y ?_ u
    change inc i+1≤_
    omega
  refine cell_good (third i) (j:=3*i+2) (by omega) (third_fit h)
    (x_fit (i:=i+1) h) (Nat.zero_le _) ?_ u
  change amp (i+1)+1≤_
  have := amp_le (m:=m) (i:=i+1) h
  omega

theorem sys_good (u : system.Hits m v) : Good m v := by
  rcases u with rfl|rfl|⟨k,u⟩|⟨i,hi,u⟩
  · exact safe_good ⟨Odd.one,by unfold Fits; rw [Int.natAbs_one]; exact Nat.one_lt_two_pow (by decide)⟩
  · exact safe_good ⟨mark_odd,mark_fit⟩
  · rcases u with rfl|rfl|u
    · exact safe_good ⟨unit_odd k,unit_fit k⟩
    · exact safe_good ⟨pair_odd k,pair_fit k⟩
    exact safe_good ((Classical.choose_spec (pad k)).2.2 _ u)
  rcases u with rfl|rfl|rfl|⟨k,u⟩
  · exact rep_good (xr _) ((x_fit (i:=i+1) hi).widen (by omega))
  · exact rep_good (yr _) ((y_fit (Nat.le_of_lt hi)).widen (by omega))
  · exact rep_good (zr _) ((z_fit (Nat.le_of_lt hi)).widen (by omega))
  exact test_good hi k u

theorem sys_bound (m : Nat) : system.Bound m (280000*2^m) := by
  intro v h
  have g : 7*span m=280000*2^m := by unfold span; omega
  rw [←g]
  exact sys_good h

end Fixed.Low.Emit

namespace Fixed.Low

/-- One topology and one infinite family of gate values suffice for
    every finite row count. All stored coefficients are positive odd
    integers, including private subtrees and both branches of each test. -/
theorem physical_upper : ∃ C : Nat, ∀ m : Nat, ∃ N : Net,
    N.Run Build.RealGate m ∧ N.Has m ∧ N.Bound m (C*2^m) :=
  ⟨280000,fun m => ⟨Emit.system,Emit.sys_run m,Emit.sys_has m,Emit.sys_bound m⟩⟩

#print axioms physical_upper
end Fixed.Low
