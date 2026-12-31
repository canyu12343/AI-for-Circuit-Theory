import FtLeaf
import FrAssign
import FaLabels

namespace Fixed.Probes
open Four.Power Assignment Ratios

def name (j : Nat) : Label :=
  if j = 0 then .a else if j = 1 then .b else if j = 2 then .c else
  if j = 3 then .ab else if j = 4 then .ac else if j = 5 then .bc else .d

def gap (i : Nat) := guardBits.sum + 2048 + i
def request (i : Nat) : Int := guardOdd + 2^(gap i) * (name i).value

variable {m : Nat}

theorem sizes (i : Assignment.Slot m) : (name i.val).need = need i := by
  unfold name need
  grind [Label.need]

theorem largeShift {x y : Int} {s t : Nat} (odd : ¬(2:Int) ∣ x)
    (h : (2:Int)^s*x = 2^t*y) : t ≤ s := by
  by_cases e : t ≤ s
  · exact e
  apply False.elim
  apply odd
  refine ⟨2^(t-s-1)*y,?_⟩
  apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (2:Int)≠0) (m:=s))
  rw [← Int.mul_assoc,← Int.mul_assoc,← Int.pow_succ,← Int.pow_add,
    show s.succ+(t-s-1)=t by omega]
  exact h

theorem unique : Function.Injective request := by
  intro i j h
  unfold request at h
  have g := Int.add_left_cancel h
  have one := largeShift (name i).odd g
  have two := largeShift (name j).odd g.symm
  unfold gap at one two
  omega

theorem separate (i : Nat) : guardOdd ≠ request i := by
  have hv := Int.mul_pos (Int.pow_pos (m:=gap i) (by decide : (0:Int)<2)) (name i).pos
  unfold request
  exact Int.ne_of_lt (by omega)

private theorem enough (x : Nat) (l : List Nat) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h;omega

def supp (i : Nat) := guardBits ++ (name i).bits.map (fun x => x+gap i)

theorem digit_eq (i : Nat) : binary (supp i) = request i := by
  unfold supp request
  rw [binary_append,binary_shift]
  rfl

theorem gap_rule (i : Nat) : (supp i).Pairwise (fun a b => a+2048 ≤ b) := by
  refine List.pairwise_append.mpr ⟨guard_ordered,?_,?_⟩
  · rw [List.pairwise_map]
    exact (name i).ordered.imp (by intro a b h;omega)
  · intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    have h := enough a guardBits ha
    unfold gap
    omega

theorem requested_weight (i : Assignment.Slot m) {n : Nat}
    (h : Budget (request i.val) n) : 32+need i ≤ n := by
  rw [←digit_eq] at h
  have l : (supp i.val).length = 32+need i := by
    rw [supp,List.length_append,guard_length,List.length_map,Label.length,sizes]
  rw [←l]
  exact h.weight (gap_rule i.val) (by rw [l];unfold need;split <;> grind)

end Fixed.Probes
