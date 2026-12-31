import FgSum

namespace FanIn.Sample

variable {α : Type}

/-- All ordered lists of length n, sampling from xs with replacement. -/
def samples (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => (samples xs n).flatMap (fun ys => xs.map (fun x => x::ys))

theorem tot_samples (xs : List α) (n : Nat) (f : List α → Int) :
    tot (samples xs (n+1)) f =
      tot (samples xs n) (fun ys => tot xs (fun x => f (x::ys))) := by
  simp only [samples, tot_flat, tot_map]

@[simp] theorem samples_length (xs : List α) (n : Nat) :
    (samples xs n).length = xs.length^n := by
  have aux : ((samples xs n).length : Int) = (xs.length : Int)^n := by
    induction n with
    | zero => simp [samples]
    | succ n ih =>
      have a := tot_samples xs n (fun _ => 1)
      simpa only [tot_const, Int.mul_one, ih, Int.pow_succ] using a
  exact_mod_cast aux

theorem samples_mem {xs : List α} {n : Nat} {ys : List α} (hy : ys ∈ samples xs n) :
    ys.length = n ∧ ∀ y ∈ ys, y ∈ xs := by
  induction n generalizing ys with
  | zero => simp [samples] at hy; simp [hy]
  | succ n ih =>
    obtain ⟨zs,hz,hh⟩ := List.mem_flatMap.mp hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    obtain ⟨hl,hz'⟩ := ih hz
    constructor
    · simp [hl]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hw
      · exact hx
      · exact hz' a hw

theorem cyclic_head (q : Nat) (f : Nat → Int) (h : f q = f 0) :
    tot (List.range q) (fun a => f (a+1)) = tot (List.range q) f := by
  have a := congrArg (fun xs => tot xs f) ((List.range_succ_eq_map (n := q)).symm.trans
    (List.range_succ (n := q)))
  simp only [tot_cons, tot_map, tot_append, tot_nil, h] at a
  change f 0 + tot (List.range q) (fun a => f (a+1)) =
    tot (List.range q) f + (f 0 + 0) at a
  omega

theorem cyclic (q y : Nat) (f : Nat → Int) :
    tot (List.range q) (fun a => f ((a+y)%q)) = tot (List.range q) f := by
  induction y with
  | zero =>
    apply tot_congr
    intro x hx
    rw [Nat.add_zero, Nat.mod_eq_of_lt (List.mem_range.mp hx)]
  | succ y ih =>
    have h := cyclic_head q (fun x => f ((x+y)%q)) (by
      simp only [Nat.zero_add, Nat.add_comm q y, Nat.add_mod_right])
    simp only [Nat.add_right_comm _ 1 y, Nat.add_assoc] at h
    exact h.trans ih

theorem cyclic' (q y : Nat) (f : Nat → Int) :
    tot (List.range q) (fun a => f ((y+a)%q)) = tot (List.range q) f := by
  simp only [Nat.add_comm y, cyclic]

end FanIn.Sample
