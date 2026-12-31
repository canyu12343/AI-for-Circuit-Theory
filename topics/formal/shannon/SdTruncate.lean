import SdDigits

/-! A path below the selected turn threshold contributes at most
one 2^(-d) unit of the normalized high word. Everything is proved
by clearing denominators at an arbitrary sufficiently large scale. -/

namespace Shift.Depth

variable {S d j H h a : Nat}

/-- Every path with fewer than j marked turns lies at or below H-d.
The no-cut case j=0 imposes no relation between H and d. -/
def Cut (S d j H : Nat) : Prop := j = 0 ∨ S*(j-1) + d ≤ H

theorem signed_bound (s : Bool) {b c : Nat} (h : b ≤ c) :
    -signed s (2^b) ≤ 2^c ∧ signed s (2^b) ≤ 2^c := by
  have lo := p2pos b
  have hi := p2mono h
  cases s <;> simp only [signed,Bool.false_eq_true,↓reduceIte] <;> omega

theorem signed_pow (s : Bool) (b c : Nat) :
    signed s (2^(b+c)) = signed s (2^b) * 2^c := by
  cases s <;> simp [signed,Int.pow_add,Int.neg_mul]

theorem Path.approx (t : Path) (h : Nat) (cut : Cut S d j H)
    (bu : t.up ≤ S*t.marks) (ba : t.down ≤ a) :
    ∃ l m, Approx h (t.flag j) (2^(a+H)) (2^(a+H-d)) (t.mass a) l m := by
  by_cases hit : j ≤ t.marks
  · have hf : t.flag j = 1 := ite_eq_left hit
    rw [hf]
    by_cases big : t.down + H ≤ t.up
    · let p := t.up - (t.down + H)
      have eq : t.mass a = signed t.neg (2^p) * 2^(a+H) := by
        unfold Path.mass
        rw [show a-t.down+t.up = p+(a+H) by unfold p;omega,signed_pow]
      by_cases lt : p < h
      · refine ⟨[code t.neg p],0,Approx.exact (Int.le_of_lt (p2pos _))
          (Int.le_of_lt (p2pos _)) (by simp) (valid_code t.neg lt) ?_⟩
        simpa only [val_code,Int.zero_mul,Int.add_zero] using eq
      refine ⟨[],signed t.neg (2^(p-h)),Approx.exact (Int.le_of_lt (p2pos _))
        (Int.le_of_lt (p2pos _)) (by simp) (by simp [valid]) ?_⟩
      rw [val_nil,Int.zero_add,← signed_pow,show p-h+h=p by omega]
      exact eq
    have near := signed_bound t.neg (show a-t.down+t.up ≤ a+H by omega)
    change -t.mass a ≤ _ ∧ t.mass a ≤ _ at near
    have e := p2pos (a+H-d)
    refine ⟨[],0,Approx.small _ _ ?_ ?_⟩ <;> simp only [Int.natCast_one,Int.one_mul] <;> omega
  have hf : t.flag j = 0 := ite_eq_right hit
  have drop : t.up + d ≤ H := by
    obtain hz|le := cut
    · omega
    have := Nat.mul_le_mul_left S (show t.marks ≤ j-1 by omega)
    omega
  have near := signed_bound t.neg (show a-t.down+t.up ≤ a+H-d by omega)
  change -t.mass a ≤ _ ∧ t.mass a ≤ _ at near
  rw [hf]
  refine ⟨[],0,Approx.small _ _ ?_ ?_⟩ <;> simp only [Int.natCast_zero,Int.zero_mul,Int.zero_add] <;> omega

theorem approximate_list (k : List Path) (h : Nat) (cut : Cut S d j H)
    (bu : ∀ t ∈ k, t.up ≤ S*t.marks) (ba : ∀ t ∈ k, t.down ≤ a) :
    ∃ l m, Approx h (count j k) (2^(a+H)) (k.length*2^(a+H-d)) (total a k) l m := by
  induction k with
  | nil =>
    refine ⟨[],0,Approx.small _ _ ?_ ?_⟩ <;> simp [total,count]
  | cons t k ih =>
    obtain ⟨l,m,lc⟩ := t.approx h cut (bu t (by simp)) (ba t (by simp))
    obtain ⟨r,b,rc⟩ := ih (fun q hq => bu q (by simp [hq])) (fun q hq => ba q (by simp [hq]))
    refine ⟨l++r,m+b,?_⟩
    have g := lc.join rc
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,
      Int.add_comm ((k.length:Int)*2^(a+H-d))]
    exact g

theorem clear_down (k : List Path) (d : Nat) :
    ∃ a, d ≤ a ∧ ∀ t ∈ k, t.down ≤ a := by
  induction k with
  | nil => exact ⟨d,Nat.le_refl _,by simp⟩
  | cons t k ih =>
    obtain ⟨a,le,all⟩ := ih
    refine ⟨a+t.down,by omega,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|mem
    · omega
    have := all q mem
    omega

theorem aggregate_loss {n : Nat} (da : d ≤ a) (len : n ≤ 2^d) (H : Nat) :
    (n:Int)*2^(a+H-d) ≤ 2^(a+H) := by
  have up : (n:Int) ≤ 2^d := by
    have g := Int.ofNat_le.mpr len
    rw [Int.natCast_pow] at g
    exact g
  have e := Int.mul_le_mul_of_nonneg_right up (Int.le_of_lt (p2pos (a+H-d)))
  rw [← Int.pow_add,show d+(a+H-d)=a+H by omega] at e
  exact e

end Shift.Depth
