import FcChain
import FtGraph

/-! Positive g-star chains, latest value first as in FcChain. At each
step the preceding endpoint is a mandatory summand. The remaining
arguments may repeat and must be available older values or 1. -/
namespace FanIn.Star
open FanIn.Tail

inductive Path (g : Nat) : List Nat → Prop where
  | unit : Path g []
  | step {xs : List Nat} (prev : Path g xs) (rest : List Nat)
      (lo : 1≤rest.length) (hi : rest.length<g)
      (old : ∀ u∈rest, u∈1::xs) :
      Path g ((xs.headD 1+rest.sum)::xs)

variable {g x y n k : Nat} {xs ys zs : List Nat}

theorem current (xs : List Nat) : xs.headD 1∈1::xs := by
  cases xs <;> simp

theorem retained (s : List.IsSuffix xs ys) (h : x∈1::xs) : x∈1::ys := by
  rcases List.mem_cons.mp h with eq|old
  · exact List.mem_cons.mpr (Or.inl eq)
  · exact List.mem_cons_of_mem _ (s.subset old)

private theorem add_room (rest : List Nat) (hi : rest.length<g)
    (bound : ∀ y∈rest, y≤x) : x+rest.sum≤g*x := by
  have le := sum_cap rest bound
  have room := Nat.mul_le_mul_right x (show rest.length+1≤g from hi)
  rw [Nat.succ_mul] at room
  omega

theorem Path.info (p : Path g xs) :
    (∀ y∈1::xs, 0<y ∧ y≤xs.headD 1) ∧
    xs.headD 1≤g^xs.length ∧ Chain g xs := by
  induction p with
  | unit => exact ⟨by simp,by simp,.base⟩
  | @step xs prev rest lo hi old ih =>
    obtain ⟨base,cap,chain⟩ := ih
    have pos : 0<rest.sum := by
      cases rest with
      | nil => simp at lo
      | cons y ys =>
        have := (base _ (old y (List.mem_cons_self ..))).1
        rw [List.sum_cons]
        omega
    have step := add_room rest hi (fun _ h => (base _ (old _ h)).2)
    have greater : ∀ y∈1::xs, y<xs.headD 1+rest.sum := by
      intro y h
      have := (base _ h).2
      omega
    refine ⟨?_,?_,.step chain greater (xs.headD 1::rest) ?_ ?_ ?_ rfl⟩
    · intro y h
      rw [List.headD_cons]
      rcases List.mem_cons.mp h with rfl|h
      · have := greater 1 (List.mem_cons_self ..)
        omega
      rcases List.mem_cons.mp h with rfl|h
      · omega
      exact ⟨(base y (List.mem_cons_of_mem _ h)).1,
        Nat.le_of_lt (greater y (List.mem_cons_of_mem _ h))⟩
    · rw [List.headD_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm (g^xs.length)]
      exact Nat.le_trans step (Nat.mul_le_mul_left g cap)
    · rw [List.length_cons]; omega
    · rw [List.length_cons]; omega
    · intro y h
      rcases List.mem_cons.mp h with e|mem
      · exact e.symm ▸ current xs
      · exact old y mem

theorem Path.pos (p : Path g xs) : 0<xs.headD 1 := (p.info.1 _ (current _)).1
theorem Path.chain (p : Path g xs) : Chain g xs := p.info.2.2
theorem Path.max (p : Path g xs) : xs.headD 1≤g^xs.length := p.info.2.1

theorem Path.last (p : Path g (x::xs)) : Path g xs ∧ x≤g*xs.headD 1 := by
  cases p with
  | step prev rest _ hi old =>
    exact ⟨prev,add_room rest hi (fun _ h => (prev.info.1 _ (old _ h)).2)⟩

/-- A continuation preserves the entire old list as a suffix. -/
structure Made (g : Nat) (xs ys : List Nat) (x n : Nat) : Prop where
  path : Path g ys
  keep : List.IsSuffix xs ys
  endpt : ys.headD 1=x
  cost : ys.length≤xs.length+n

theorem Made.same (p : Path g xs) (atX : xs.headD 1=x) (n : Nat) : Made g xs xs x n :=
  ⟨p,⟨[],rfl⟩,atX,by omega⟩

theorem Made.saved (h : Made g xs ys x n) (u : y∈1::xs) : y∈1::ys :=
  retained h.keep u

theorem Made.current (h : Made g xs ys x n) : x∈1::ys :=
  h.endpt ▸ FanIn.Star.current ys

theorem Made.budget (h : Made g xs ys x n) (cost : n≤k) : Made g xs ys x k :=
  ⟨h.path,h.keep,h.endpt,Nat.le_trans h.cost (Nat.add_le_add_left cost _)⟩

theorem Made.thenDo (a : Made g xs ys x n) (b : Made g ys zs y k) :
    Made g xs zs y (n+k) :=
  ⟨b.path,a.keep.trans b.keep,b.endpt,by have := a.cost; have := b.cost; omega⟩

end FanIn.Star
