import FcChain

namespace FanIn

/-- Contains the table and the current value. No every-target
    extrapolation from a finite table is needed. -/
structure At (g B v : Nat) (xs : List Nat) : Prop where
  chain : Chain g xs
  full : ∀ u, 0 < u → u ≤ B → u ∈ 1 :: xs
  val : v ∈ 1 :: xs
  pos : 0 < v
  guard : ∀ u ∈ 1 :: xs, u ≤ B ∨ u ≤ v

variable {g B x y d : Nat} {xs : List Nat}

theorem At.put (h : At g B x xs) (grow : x < y)
    (args : List Nat) (lo : 2 ≤ args.length) (hi : args.length ≤ g)
    (old : ∀ u ∈ args, u ∈ 1 :: xs) (val : args.sum = y) :
    ∃ ys, At g B y ys ∧ ys.length ≤ xs.length+1 := by
  have pos := h.pos
  by_cases e : y ≤ B
  · refine ⟨xs,⟨h.chain,h.full,h.full _ (by omega) e,by omega,?_⟩,by omega⟩
    intro u hu
    have := h.guard u hu
    omega
  have big : ∀ u ∈ 1::xs, u < y := by
    intro u hu
    have := h.guard u hu
    omega
  refine ⟨y::xs,⟨Chain.step h.chain big args lo hi old val,?_,by simp,by omega,?_⟩,
    Nat.le_refl _⟩
  · intro u hu hB
    have := h.full u hu hB
    simp only [List.mem_cons] at this ⊢
    grind
  · intro u hu
    by_cases e : u = y
    · exact Or.inr (Nat.le_of_eq e)
    have : u ∈ 1::xs := by simp only [List.mem_cons] at hu ⊢; grind
    exact Or.inr (Nat.le_of_lt (big u this))

theorem times_strict {a x : Nat} (ha : 2 ≤ a) (hx : 0 < x) : x < a*x := by
  have := Nat.mul_le_mul_right x ha
  omega

theorem At.full_step (h : At g B x xs) (hg : 2 ≤ g) :
    ∃ ys, At g B (g*x) ys ∧ ys.length ≤ xs.length+1 := by
  refine h.put (times_strict hg h.pos) (List.replicate g x)
    (by simpa using hg) (by simp) ?_ List.sum_replicate_nat
  intro u hu
  rw [(List.mem_replicate.mp hu).2]
  exact h.val

theorem At.times (h : At g B x xs) (hg : 2 ≤ g) (k : Nat) :
    ∃ ys, At g B (g^k*x) ys ∧ ys.length ≤ xs.length+k := by
  induction k with
  | zero => simpa using (show ∃ ys, At g B x ys ∧ ys.length ≤ xs.length from
      ⟨xs,h,Nat.le_refl _⟩)
  | succ k ih =>
    obtain ⟨l,hr,le⟩ := ih
    obtain ⟨m,hs,lm⟩ := hr.full_step hg
    rw [Nat.pow_succ, Nat.mul_comm _ g, Nat.mul_assoc]
    exact ⟨m,hs,by omega⟩

end FanIn
