import FsBlocks

/-! Cross-layer reuse in a single star chain. In an all-short schedule
the first slot and translations need only the unshifted earlier values. -/
namespace FanIn.Star
open FanIn.Mixed

def Plain (ls : List Layer) : Prop :=
  ∀ l∈ls, ∀ b∈l.blocks, Short b.gs

def Displayed (g : Nat) (xs : List Nat) (ls : List Layer) : Prop :=
  ∀ l∈ls, Display g (l.initial g) xs l.blocks

def Contains (book : List Entry) (xs : List Nat) : Prop :=
  ∀ x, Stock book 0 x → x∈1::xs

variable {g initial x V : Nat} {xs ys : List Nat} {l : Layer}
  {ls : List Layer} {book : List Entry}

theorem Contains.keep (h : Contains book xs) (e : List.IsSuffix xs ys) :
    Contains book ys := fun _ m => retained e (h _ m)

theorem Displayed.keep (h : Displayed g xs ls) (e : List.IsSuffix xs ys) :
    Displayed g ys ls := fun _ m => (h _ m).keep e

theorem use_label (h : Display g (l.initial g) xs l.blocks)
    (claim : Label g l V x) : x∈1::xs := by
  cases claim with
  | @long before b after d W V pre lower c cs s ts part _ _ group _ _ =>
    rw [part] at h
    have z := h.block
    rw [group] at z
    apply Seen.label (pre:=pre++[lower])
    simpa using z
  | short part _ _ group _ _ =>
    rw [part] at h
    have z := h.block
    rw [group] at z
    exact Seen.label z

theorem use_source (h : Contains book xs) (seen : Displayed g xs ls)
    (claim : Source g book ls 0 x) : x∈1::xs := by
  rcases claim with stock|⟨l,m,_,_,label⟩
  · exact h _ stock
  · exact use_label (seen _ m) label

theorem supply (h : Contains book xs) (seen : Displayed g xs ls)
    (task : Next g book initial ls l) (short : ∀ b∈l.blocks, Short b.gs) :
    Data g xs l.blocks := by
  intro b hb
  obtain ⟨_,_,_,lay⟩ := task.place b hb
  exact ⟨⟨lay.grid.order lay.dw (Nat.zero_le _),short _ hb,
      fun _ m => use_source h seen (lay.first _ m),
      fun _ m => use_source h seen (lay.shifts _ m)⟩,
    lay.grid.valid lay.dw lay.arity⟩

/-- Execute any prescribed all-short hierarchy, assuming just the
prefix and actual old entries. Earlier choices remain unchanged. -/
theorem stack (hg : 2≤g) (p : Path g xs) (start : xs.headD 1=initial)
    (old : Contains book xs) (plan : Scheduled g book initial ls) (plain : Plain ls) :
    ∃ out, Made g xs out (finish initial ls) (credits ls) ∧ Displayed g out ls := by
  induction ls with
  | nil => exact ⟨_,.same p start _,by simp [Displayed]⟩
  | cons l ls ih =>
    obtain ⟨mid,h,seen⟩ := ih plan.1 (fun _ m => plain _ (List.mem_cons_of_mem _ m))
    have task : Next g book initial ls l := plan.2
    have data := supply (old.keep h.keep) seen task (plain _ (List.mem_cons_self ..))
    obtain ⟨out,f,now⟩ := layer hg h.path (h.endpt.trans task.feed) task data
    refine ⟨out,(h.thenDo f).budget ?_,?_⟩
    · simp [credits,Nat.add_comm]
    intro a ha
    rcases List.mem_cons.mp ha with eq|oldLayer
    · subst a
      exact now
    · exact (seen _ oldLayer).keep f.keep

end FanIn.Star
