import SlPhysical

namespace Shift.Count

def lifts (n : Nat) (a : Int) : List Nat :=
  (List.range (2*n)).map fun i => (wire n i a % modulus n).toNat

def wordSet (w g : Nat) :=
  (catalog 1 (opR (w+1)) (2*(w+1)) g).flatMap (lifts (w+1))

def wordBound (w g : Nat) := budget (2*(w+1)) g * (2*(w+1))

theorem inside_period {w x : Nat} (hx : x < 2^w) :
    (x:Int) < modulus (w+1) := by
  have h : ((x:Nat):Int) < (2:Int)^w := by
    have e : (((2:Nat)^w:Nat):Int) = (2:Int)^w := by simp
    omega
  unfold modulus
  rw [Int.pow_succ]
  omega

theorem wordSet_bound (w g : Nat) : (wordSet w g).length ≤ wordBound w g := by
  unfold wordSet wordBound
  refine Nat.le_trans (flat_bound (B := 2*(w+1)) ?_)
    (Nat.mul_le_mul_right _ (catalog_bound 1 (opR (w+1)) (2*(w+1)) g (by omega)))
  intro y _
  simp [lifts]

theorem wordSet_complete {w g x : Nat} (hw : x < 2^w) (h : Makes g x) :
    x ∈ wordSet w g := by
  obtain ⟨a,ha,hs⟩ := simulate (n := w+1) (by omega) h
  obtain ⟨i,hi,e⟩ := hs.bound (by omega)
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,?_⟩⟩
  unfold EqR at e
  rw [← e, Int.emod_eq_of_lt (by omega) (inside_period hw)]
  simp

/-- This finite bound is independent of all intermediate widths, all
    shifts and the number of repeated labels or paths in a program. -/
theorem unrestricted {w g : Nat} {l : List Nat} (hl : l.Nodup)
    (h : ∀ x ∈ l, x < 2^w ∧ Makes g x) :
    l.length ≤ (g+1) * ((2*(2*(w+1)))^g * (2*(g+1))^(g+1)) * (2*(w+1)) := by
  apply Nat.le_trans _ (wordSet_bound w g)
  apply hl.length_le_of_subset
  intro x hx
  exact wordSet_complete (h x hx).1 (h x hx).2

end Shift.Count
