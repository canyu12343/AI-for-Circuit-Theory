import SkBoard
namespace Single
variable {q : Tree} {i : Nat} {xs ys : List Nat}

theorem Related.len (h : Related xs ys) : xs.length = ys.length := by
  obtain ⟨_,_,h⟩ := h
  simpa using congrArg List.length h

theorem Tree.pos (q : Tree) : 0 < q.leaves.length := by
  induction q with
  | leaf => simp [leaves]
  | join _ _ _ h k =>
    simp only [leaves,List.length_append]
    omega

theorem Tree.cut (m : (i,xs) ∈ q.trace) :
    xs ⊆ q.leaves ∧ 2 ≤ xs.length ∧ xs.length ≤ q.leaves.length := by
  induction q with
  | leaf => simp [trace] at m
  | join j l r hl hr =>
    simp only [trace,List.mem_cons,Prod.mk.injEq,List.mem_append] at m
    simp only [leaves,List.length_append]
    have lp := l.pos
    have rp := r.pos
    rcases m with ⟨_,rfl⟩|h|h
    · exact ⟨List.Subset.refl _,by simp; omega, by simp⟩
    · obtain ⟨s,b,c⟩ := hl h
      exact ⟨fun _ hx => List.mem_append_left _ (s hx),b,by omega⟩
    · obtain ⟨s,b,c⟩ := hr h
      exact ⟨fun _ hx => List.mem_append_right _ (s hx),b,by omega⟩

namespace Board
variable {B : Board}

theorem Good.cut (g : B.Good q.leaves) (m : (i,xs) ∈ q.trace) :
    B.Good xs := by
  induction q with
  | leaf => simp [Tree.trace] at m
  | join j l r hl hr =>
    simp only [Tree.trace,List.mem_cons,Prod.mk.injEq,List.mem_append] at m
    have gl : B.Good l.leaves :=
      ⟨(List.nodup_append.mp g.1).1, fun x hx => g.2 x (List.mem_append_left _ hx)⟩
    have gr : B.Good r.leaves :=
      ⟨(List.nodup_append.mp g.1).2.1, fun x hx => g.2 x (List.mem_append_right _ hx)⟩
    rcases m with ⟨_,rfl⟩|h|h
    · exact g
    · exact hl gl h
    · exact hr gr h

def count (B : Board) (s : List Nat) := (s.filter B.anchor).length

theorem count_add (B : Board) (s t : List Nat) :
    B.count (s++t) = B.count s + B.count t := by
  simp [count]

theorem Star.high (h : B.Star xs) : B.count xs = xs.length := by
  obtain ⟨_,h⟩ := h
  rw [count,List.filter_eq_self.mpr (fun x hx => (h x hx).1)]

theorem Duo.low {v : Nat} (h : B.Duo xs v) :
    1 ≤ B.count xs := by
  obtain ⟨x,m,a⟩ := h.2.1
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨m,a⟩)

def Covers (B : Board) (xs vs : List Nat) : Prop :=
  ∀ x ∈ xs, B.anchor x = true → ∃ v ∈ vs, B.hit x v

def Registered (B : Board) (q : Tree) (i v : Nat) :=
  ∀ xs, (i,xs) ∈ q.trace → B.Duo xs v

noncomputable def registry (B : Board) (q : Tree) (i : Nat) : Option Nat :=
  open Classical in
  if h : ∃ v, B.Registered q i v then some h.choose else none

theorem reg_some {v : Nat} (h : B.registry q i = some v) : B.Registered q i v := by
  unfold registry at h
  split at h
  · next e =>
    cases h
    exact e.choose_spec
  · contradiction

theorem reg_none (h : B.registry q i = none) (v : Nat) :
    ¬ B.Registered q i v := by
  intro a
  rw [registry,dite_eq_left ⟨v,a⟩] at h
  contradiction

end Board
end Single
