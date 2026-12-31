import FtLevel

namespace Fixed.Probes
open Four.Power

theorem positiveOdd (i : Nat) : 0 < request i ∧ ¬(2:Int) ∣ request i := by
  have q := Int.mul_pos (Int.pow_pos (m:=gap i) (by decide : (0:Int)<2)) (name i).pos
  unfold request
  refine ⟨Int.add_pos guard_pos q,?_⟩
  have g : 0 < gap i := by unfold gap;omega
  have mul : (2:Int) ∣ 2^(gap i) * (name i).value := by
    refine ⟨2^(gap i-1)*(name i).value,?_⟩
    rw [←Int.mul_assoc,Int.mul_comm 2 (2^(gap i-1)),←Int.pow_succ,show (gap i-1).succ=gap i by omega]
  intro h
  have bad := Int.dvd_sub h mul
  rw [Int.add_sub_cancel] at bad
  exact guard_odd bad

theorem size {m : Nat} (s : Assignment.Slot m) :
    (supp s.val).length ≤ 40 ∧
    (supp s.val).Pairwise (fun i j => i+2048 ≤ j) := by
  refine ⟨?_,gap_rule _⟩
  rw [supp,List.length_append,guard_length,List.length_map,Label.length,sizes]
  unfold Assignment.need
  grind

/-- The gate count of the floor/ceiling construction is
    (7 trees, total 35 leaves, with 28 gates) + 31 guard gates +
    three variables and three three-gate tests per step + one probe per slot.
    The instance has one guard target and one target per slot. -/
theorem counts (m : Nat) :
    28 + 31 + (3+3*3)*m + (3*m+7) = 15*m+66 ∧ 1+(3*m+7)=3*m+8 := by omega

/-- A family of satisfiable six-level instances. The two magnitude
    assertions quantify over the larger signed-integer semantics with
    arbitrary placement of the outputs. -/
theorem main :
    ∃ C : Nat, ∀ m, 2 ≤ m →
      guardOdd.natAbs < 2^(C+3*m) ∧
      (∀ i : Assignment.Slot m, (request i.val).natAbs < 2^(C+3*m)) ∧
      (∃ N : Net m, Build.Physical N ∧ N.Realizes) ∧
      (∀ i : Assignment.Slot m, AtDepth 6 (request i.val) ∧
        ∀ d, AtDepth d (request i.val) → 6 ≤ d) ∧
      (∀ N : Net m, N.Realizes →
        (∀ w, (N.X m).natAbs < 2^w → 2^m ≤ 3*(max w 12800000002+12800000002)+4) ∧
        (∀ k, N.LocalLimit k → 2^m ≤ 3*(max (3*(k+1)+1) 12800000002+12800000002)+4)) := by
  obtain ⟨C,hC⟩ := width
  refine ⟨C,fun m hm => ⟨(hC m).1,(hC m).2,Build.feasible m,?_,?_⟩⟩
  · obtain ⟨N,physical,_⟩ := Build.feasible m
    exact fun i => ⟨Net.six physical i,fun _ => minimumDepth i⟩
  exact fun N ok => ⟨fun _ => Net.forced ok hm,fun _ => Net.largeShift ok hm⟩

#print axioms main
#print axioms Net.forced64
#print axioms positiveOdd
#print axioms unique
#print axioms size
#print axioms separate
#print axioms counts
end Fixed.Probes
