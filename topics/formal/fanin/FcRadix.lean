import FcDigit

namespace FanIn
variable {g n : Nat}

theorem compile (hg : 3 ≤ g) (k : Nat) (hn : 0 < n) :
    ∃ xs s, At g (radix g k - 1) n xs ∧ (radix g k)^s ≤ n ∧
      xs.length ≤ radix g k + (k+1)*s := by
  have hq := radix_lower hg k
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n < radix g k
    · obtain ⟨l,hl,le,all⟩ := table (by omega : 2 ≤ g) (radix g k - 1) (by omega)
      refine ⟨l,0,⟨hl,fun u hu hU => (all _).mpr ⟨hu,hU⟩,
        (all _).mpr ⟨hn,by omega⟩,hn,fun u hu => Or.inl ((all u).mp hu).2⟩,
        by simp; omega,by rw [Nat.mul_zero]; omega⟩
    have pos := Nat.div_pos (Nat.le_of_not_lt e) (by omega)
    obtain ⟨l,t,hl,power,len⟩ := ih (n / radix g k)
      (Nat.div_lt_self hn hq) pos
    have less := Nat.mod_lt n (show 0 < radix g k by omega)
    obtain ⟨ys,h',len'⟩ := hl.block hg k (show n % radix g k ≤ radix g k - 1 by omega)
    rw [Nat.div_add_mod] at h'
    refine ⟨ys,t+1,h',?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left _ power) (Nat.mul_div_le _ _)
    · rw [Nat.mul_succ (k+1)]
      omega

/-- The shifted-radix construction, in the strict chain definition. -/
theorem radix_bound (hg : 3 ≤ g) (k : Nat) (hn : 0 < n) :
    ∃ s, (radix g k)^s ≤ n ∧ Builds g n (radix g k + (k+1)*s) := by
  obtain ⟨xs,s,h,lo,hi⟩ := compile hg k hn
  exact ⟨s,lo,more (cut h.chain h.val) hi⟩

end FanIn
