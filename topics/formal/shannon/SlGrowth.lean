import SlCap
namespace Shift.Count

theorem raw_le (s : Bool) (p x y : Nat) :
    raw s p x y ≤ 2^p * x + y := by
  refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
  cases s <;> simp [sign,Int.natAbs_mul,Int.natAbs_pow]

theorem red_le {x z : Nat} (h : Reduced x z) : z ≤ x := by
  obtain ⟨_,r,eq⟩ := h
  rw [eq]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

theorem growth_one {s : Bool} {p S x y z M : Nat}
    (h : Reduced (raw s p x y) z) (hs : p ≤ S) (hx : x ≤ M) (hy : y ≤ M) :
    z ≤ (2^S+1)*M := by
  refine Nat.le_trans (red_le h) (Nat.le_trans (raw_le _ _ _ _) ?_)
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hs) hx) hy

theorem growth_list {S : Nat} {xs : List Nat} (h : Capped S xs) :
    ∀ a ∈ 1 :: xs, a ≤ (2^S+1)^xs.length := by
  induction h with
  | base => simp
  | @step xs x y z p s _ hx hy hs out ih =>
    intro a ha
    by_cases he : a = z
    · subst a
      rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
      exact growth_one out hs (ih x hx) (ih y hy)
    · have hh : a ∈ 1 :: xs := by
        simp only [List.mem_cons] at ha ⊢
        grind
      refine Nat.le_trans (ih a hh) (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)
      simp

theorem growth {S g x : Nat} (h : Under S g x) : x ≤ (2^S+1)^g := by
  obtain ⟨xs,hx,hg,ho⟩ := h
  exact Nat.le_trans (growth_list hx x ho) (Nat.pow_le_pow_right (Nat.succ_pos _) hg)

end Shift.Count
