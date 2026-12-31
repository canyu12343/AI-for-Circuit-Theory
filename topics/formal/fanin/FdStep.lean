import FdWindow

/-! Append a genuine sum to the chain, optionally separating the
multiplication and the nonzero increment into two paid steps. -/

namespace FanIn.Count
variable {g n s x k j : Nat}

theorem unit (g n : Nat) : Builds g 1 n := ⟨[],.base,rfl,Nat.zero_le _⟩

private theorem last_large {xs : List Nat} (h : Chain g xs) :
    ∀ u ∈ 1::xs, u ≤ xs.headD 1 := by
  cases h with
  | base => simp
  | @step l v _ larger args _ _ _ _ =>
    intro u hu
    change u ≤ v
    by_cases e : u=v
    · exact Nat.le_of_eq e
    · exact Nat.le_of_lt (larger _ (by simp only [List.mem_cons] at hu ⊢; grind))

theorem append_sum (h : Builds g x n) (args : List Nat)
    (lo : 2 ≤ args.length) (hi : args.length ≤ g)
    (old : ∀ u ∈ args, u=1 ∨ u=x) (inc : x < args.sum) :
    Builds g args.sum (n+1) := by
  obtain ⟨xs,run,rfl,size⟩ := h
  have last : xs.headD 1 ∈ 1::xs := by cases xs <;> simp
  refine ⟨args.sum::xs, Chain.step run
    (fun u hu => Nat.lt_of_le_of_lt (last_large run u hu) inc)
    args lo hi ?_ rfl, rfl, by simp [size]⟩
  intro u hu
  rcases old u hu with e|e
  · simp [e]
  · exact e.symm ▸ last

theorem single_step (h : Builds g x n) (hk : 1 ≤ k)
    (lo : 2 ≤ k+j) (hi : k+j ≤ g) : Builds g (x*k+j) (n+1) := by
  have pos := (endpoint_bounds (by omega : 2≤g) h).1
  let args := List.replicate k x ++ List.replicate j 1
  have length : args.length=k+j := by simp [args]
  have val : args.sum=x*k+j := by
    simp [args,List.sum_replicate_nat,Nat.mul_comm k]
  rw [← val]
  apply append_sum h args (by omega) (by omega)
  · intro u hu
    rcases List.mem_append.mp hu with a|a
    · exact Or.inr (List.mem_replicate.mp a).2
    · exact Or.inl (List.mem_replicate.mp a).2
  · rw [val]
    by_cases small : k=1
    · subst k
      rw [Nat.mul_one]
      omega
    · have := Nat.mul_le_mul_left x (show 2≤k by omega)
      omega

theorem multiple (h : Builds g x n) (hk : 2 ≤ k) (kg : k ≤ g) :
    Builds g (x*k) (n+1) :=
  single_step (j:=0) h (by omega) hk kg

theorem positive_digit (hk : 2 ≤ k) (kg : k ≤ g) (hj : 1 ≤ j) (jk : j < k)
    (hs : n ≤ s) (extra : k+(k-1) ≤ g ∨ n < s)
    (h : x=0 ∨ Builds g x n) : Builds g (x*k+j) (s+1) := by
  rcases h with h|h
  · rw [h,Nat.zero_mul,Nat.zero_add]
    by_cases e : j=1
    · rw [e]; exact unit _ _
    · have a := multiple (unit g s) (show 2 ≤ j by omega) (by omega)
      rwa [Nat.one_mul] at a
  rcases extra with room|later
  · exact single_step (more h hs) (by omega) (by omega) (by omega)
  · have a := single_step (more (multiple h hk kg) later)
      (k:=1) (j:=j) (by omega) (by omega) (by omega)
    rwa [Nat.mul_one] at a

end FanIn.Count
