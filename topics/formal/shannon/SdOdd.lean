import SdBenchmark

/-! Distinct positive odd w-bit inputs and quantitative counting.
All the population statements concern w ≥ 2. -/

namespace Shift.Depth

def OddWord (w : Nat) (x : Int) : Prop :=
  2^(w-1) ≤ x ∧ x < 2^w ∧ x%2 = 1

def words (w : Nat) : List Int :=
  (List.range (2^(w-2))).map (fun (i : Nat) => (2:Int)^(w-2)*2 + 1 + 2*i)

theorem words_length (w : Nat) : (words w).length = 2^(w-2) := by
  simp [words]

theorem words_nodup (w : Nat) : (words w).Nodup := by
  unfold words List.Nodup
  rw [List.pairwise_map]
  apply List.nodup_range.imp
  intro a b ne
  omega

theorem words_mem {w : Nat} {x : Int} (hw : 2 ≤ w) :
    x ∈ words w ↔ OddWord w x := by
  have low : (2:Int)^(w-1) = 2^(w-2)*2 := by
    rw [show w-1=(w-2)+1 by omega,Int.pow_succ]
  have up : (2:Int)^w = 2^(w-2)*4 := by
    have g := Int.pow_add 2 (w-2) 2
    rw [show w-2+2 = w by omega] at g
    exact g
  unfold words OddWord
  rw [low,up,List.mem_map]
  have cast : ((2^(w-2) : Nat):Int) = 2^(w-2) := Int.natCast_pow _ _
  constructor
  · rintro ⟨i,mem,e⟩
    rw [List.mem_range] at mem
    omega
  rintro ⟨l,r,o⟩
  exact ⟨(x/2-(2:Int)^(w-2)).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem mark_bound (ys xs : List Int) (distinct : ys.Nodup) :
    (ys.filter (fun x => decide (x ∈ xs))).length ≤ xs.length := by
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist distinct)
  intro y hy
  exact of_decide_eq_true (List.mem_filter.mp hy).2

variable {D w S : Nat}

theorem Benchmark.linear (p : Benchmark w S D) (hs : 1 ≤ S) : D ≤ w := by
  apply Nat.le_of_not_gt
  intro lt
  apply p.2 w lt
  intro j
  have jj : j ≤ j*S := by simpa using Nat.mul_le_mul_left j hs
  by_cases le : j ≤ w
  · have h := tail_forced (w-j) j
    rw [Nat.sub_add_cancel le] at h
    have u : w-j < 2^(w-j) := Nat.lt_two_pow_self
    omega
  omega

private theorem exp_growth {f : Nat} (big : 16 ≤ f) : 256*(f+1) ≤ 2^f := by
  induction big with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ];omega

theorem rare_limit {m : Nat} (big : 1024 ≤ m) : 4*m < 2^(m/64) := by
  have g := exp_growth (f:=m/64) (by omega)
  omega

theorem Benchmark.small_cost (p : Benchmark w S D)
    (big : 1024 ≤ min w S) (hd : 2*D ≤ S) :
    D * 2^(w-min w S/64) < 2^(w-2) := by
  let m := min w S
  have dl := p.linear (by omega)
  have g : 4*D < 2^(m/64) := by
    have h := rare_limit (m:=m) big
    unfold m at *
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=4)
  rw [← Nat.mul_assoc]
  have eq : 4*2^(w-2) = 2^(m/64)*2^(w-min w S/64) := by
    have a := Nat.pow_add 2 2 (w-2)
    rw [show 2+(w-2)=w by omega] at a
    rw [← Nat.pow_add,show m/64+(w-min w S/64)=w by unfold m;omega]
    exact a.symm
  rw [eq]
  exact Nat.mul_lt_mul_of_pos_right g (Nat.pow_pos (by decide))

end Shift.Depth
