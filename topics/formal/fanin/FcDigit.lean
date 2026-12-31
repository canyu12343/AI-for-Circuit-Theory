import FcTable

namespace FanIn
variable {g k x B a : Nat} {xs : List Nat}

theorem At.fused (h : At g B x xs) (hg : 3 ≤ g) (ha : a ≤ B) :
    ∃ ys, At g B ((g-1)*x+a) ys ∧ ys.length ≤ xs.length+1 := by
  have grow : x < (g-1)*x+a := Nat.lt_of_lt_of_le
    (times_strict (by omega : 2 ≤ g-1) h.pos) (Nat.le_add_right _ _)
  by_cases e : a = 0
  · subst a
    refine h.put grow (List.replicate (g-1) x)
      (by simp;omega) (by simp) ?_ (by simp)
    intro u hu
    rw [(List.mem_replicate.mp hu).2]
    exact h.val
  refine h.put grow (a :: List.replicate (g-1) x) (by simp;omega)
    (by simp;omega) ?_ (by simp [Nat.add_comm])
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hh
  · exact h.full _ (by omega) ha
  · rw [(List.mem_replicate.mp hh).2]
    exact h.val

def radix (g k : Nat) := (g-1)*g^k

theorem radix_lower (hg : 3 ≤ g) (k : Nat) : 2 ≤ radix g k := by
  have h := Nat.mul_le_mul (by omega : 2 ≤ g-1)
    (Nat.pow_pos (n:=k) (by omega : 0 < g))
  simpa [radix] using h

theorem At.block (h : At g B x xs) (hg : 3 ≤ g) (k : Nat) (ha : a ≤ B) :
    ∃ ys, At g B (radix g k*x+a) ys ∧ ys.length ≤ xs.length+(k+1) := by
  obtain ⟨l,hl,len⟩ := h.times (by omega) k
  obtain ⟨m,hm,le⟩ := hl.fused hg ha
  rw [radix,Nat.mul_assoc]
  exact ⟨m,hm,by omega⟩

end FanIn
