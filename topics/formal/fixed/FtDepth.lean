import FtDistance
import FuProgram

namespace Fixed.Probes
open Four.Power Ratios

/-- Unrestricted fan-out is immaterial to this upper bound on the
    number of occurrences at depth d. -/
inductive AtDepth : Nat → Int → Prop
  | root {d} : AtDepth d 1
  | node {d x y z} : AtDepth d x → AtDepth d y → Gate x y z → AtDepth (d+1) z

theorem AtDepth.terms {d : Nat} {z : Int} (h : AtDepth d z) : Budget z (2^d) := by
  induction h with
  | root => exact Budget.one.weaken (Nat.pow_pos (by decide))
  | node _ _ g a b =>
    rw [Nat.pow_succ,Nat.mul_two]
    exact Budget.gate g a b

theorem minimumDepth {m d : Nat} (i : Assignment.Slot m)
    (h : AtDepth d (request i.val)) : 6 ≤ d := by
  have a := requested_weight i h.terms
  apply Classical.byContradiction
  intro lt
  have e := Nat.pow_le_pow_right (n:=2) (by decide) (show d ≤ 5 by omega)
  have : 3 ≤ Assignment.need i := by unfold Assignment.need;grind
  omega

private theorem auxAllowance (g : Label → Nat) :
    ∃ c, ∀ s, g s ≤ c := by
  exact ⟨g .a+g .b+g .c+g .ab+g .ac+g .bc+g .d,fun s => by cases s <;> omega⟩

private theorem pad {p c : Int} {s C : Nat} (h : c.natAbs ≤ C) :
    (p+2^s*c).natAbs < 2^(p.natAbs+C+s+1) := by
  have hp := Int.natAbs_add_le p (2^s*c)
  rw [Int.natAbs_mul,Int.natAbs_pow] at hp
  have hq := Nat.lt_two_pow_self (n:=p.natAbs+C)
  have h1 := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt
    (Nat.le_trans h (Nat.le_add_left _ p.natAbs)) hq) (Nat.pow_pos (by decide : (0:Nat)<2) (n:=s))
  have h2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ C) hq
  have h3 := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_add_right (p.natAbs+C) s)
  rw [←Nat.pow_add,Nat.add_comm s] at h1
  rw [Nat.pow_succ]
  change (p+2^s*c).natAbs ≤ p.natAbs + 2^s*c.natAbs at hp
  omega

theorem width :
    ∃ C : Nat, ∀ m, guardOdd.natAbs < 2^(C+3*m) ∧
      ∀ i : Assignment.Slot m, (request i.val).natAbs < 2^(C+3*m) := by
  obtain ⟨allowance,bound_allow⟩ := auxAllowance (fun v => v.value.natAbs)
  refine ⟨guardOdd.natAbs+allowance+guardBits.sum+2060,fun m => ⟨?_,?_⟩⟩
  · exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  · intro i
    apply Nat.lt_of_lt_of_le (pad (s:=gap i.val) (p:=guardOdd) (bound_allow (name i.val)))
    apply Nat.pow_le_pow_right (by decide)
    unfold gap
    omega

end Fixed.Probes
