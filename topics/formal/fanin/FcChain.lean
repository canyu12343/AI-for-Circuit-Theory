import Std

namespace FanIn

/-- Strict positive integer addition chains, read latest element first.
    The initial unit is implicit. Operand lists permit repetitions.
    No precomputation or doubling is free. -/
inductive Chain (g : Nat) : List Nat → Prop where
 | base : Chain g []
 | step {xs : List Nat} {v : Nat} (h : Chain g xs)
     (larger : ∀ u ∈ 1 :: xs, u < v)
     (args : List Nat) (lo : 2 ≤ args.length) (hi : args.length ≤ g)
     (old : ∀ u ∈ args, u ∈ 1 :: xs) (value : args.sum = v) :
     Chain g (v :: xs)

/-- Exact endpoint, length at most the stated budget. -/
def Builds (g n budget : Nat) :=
  ∃ xs, Chain g xs ∧ xs.headD 1 = n ∧ xs.length ≤ budget

variable {g n k : Nat}

theorem cut {xs : List Nat} (h : Chain g xs) (v : n ∈ 1::xs) :
    Builds g n xs.length := by
  induction h with
  | base =>
    have e : n = 1 := by simpa using v
    exact ⟨[],.base,e.symm,Nat.le_refl _⟩
  | @step xs y prev h a lo hi old eq ih =>
    by_cases e : y = n
    · exact ⟨_,.step prev h a lo hi old eq,e,Nat.le_refl _⟩
    obtain ⟨l,hl,endpt,c⟩ := ih (by simp only [List.mem_cons] at v ⊢; grind)
    exact ⟨l,hl,endpt,Nat.le.step c⟩

theorem more (h : Builds g n k) {k' : Nat} (ge : k ≤ k') : Builds g n k' := by
  obtain ⟨l,hl,endpt,c⟩ := h
  exact ⟨l,hl,endpt,Nat.le_trans c ge⟩

theorem table (hg : 2 ≤ g) (b : Nat) (hb : 1 ≤ b) :
    ∃ xs, Chain g xs ∧ xs.length < b ∧
       ∀ x, x ∈ 1 :: xs ↔ 1 ≤ x ∧ x ≤ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : b = 0
    · subst b
      refine ⟨[],.base,by simp,fun _ => ?_⟩
      simp; omega
    obtain ⟨xs,chain,len,all⟩ := ih (by omega)
    refine ⟨(b+1)::xs,Chain.step chain ?_ [1,b] (by simp) hg ?_ (by simp; omega),
       Nat.succ_lt_succ len, fun x => ?_⟩
    · intro x hx
      exact Nat.lt_succ_of_le ((all _).mp hx).2
    · intro x hx
      apply (all _).mpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · have h := all x
      simp only [List.mem_cons] at h ⊢
      grind

end FanIn
