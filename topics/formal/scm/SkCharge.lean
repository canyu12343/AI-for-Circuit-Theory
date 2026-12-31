import SkBill

namespace Single.Board
variable {B : Board} {n i : Nat} {q l r : Tree} {vl vr il ir : List Nat}

theorem join_bill (sep : B.Separates) (g : B.Good q.leaves)
    (co : Coherent n q) (sub : Inside (.join i l r) q)
    (gd : B.Good (Tree.join i l r).leaves)
    (ns : ¬ B.Star (Tree.join i l r).leaves) (un : B.registry q i = none)
    (bl : B.Bill n q l vl il) (br : B.Bill n q r vr ir) :
    B.Bill n q (.join i l r) (vl++vr) (i::(il++ir)) := by
  have a : Apart l.leaves r.leaves := by
    intro x h y
    exact (List.nodup_append.mp gd.1).2.2 x h x y rfl
  obtain ⟨s,t⟩ := children l r i
  have sl : Inside l q := fun _ m => sub (s m)
  have sr : Inside r q := fun _ m => sub (t m)
  obtain ⟨hl,hr⟩ := top_absent co sub
  constructor
  · intro x h e
    rcases List.mem_append.mp h with h | h
    · obtain ⟨v,m,b⟩ := bl.valid _ h e
      exact ⟨v,by simp only [List.mem_append] at m ⊢; grind,b⟩
    · obtain ⟨v,m,b⟩ := br.valid _ h e
      exact ⟨v,by simp only [List.mem_append] at m ⊢; grind,b⟩
  · apply List.nodup_cons.mpr
    constructor
    · intro m
      rcases List.mem_append.mp m with m | m
      · obtain ⟨_,xs,h,_⟩ := bl.actual _ m
        exact hl xs h
      · obtain ⟨_,xs,h,_⟩ := br.actual _ m
        exact hr xs h
    · apply List.nodup_append.mpr
      refine ⟨bl.unique,br.unique,?_⟩
      intro j h k e eq
      subst k
      exact clash sep g co sl sr a (bl.actual j h) (br.actual j e)
  · intro j h
    rcases List.mem_cons.mp h with eq | h
    · subst j
      exact ⟨un,_,List.mem_cons_self,ns⟩
    · rcases List.mem_append.mp h with m | m
      · exact (bl.actual j m).up s
      · exact (br.actual j m).up t
  · have c := bl.balance
    have d := br.balance
    simp only [Tree.leaves,List.length_append,List.length_cons,count_add]
    omega

theorem bill (sep : B.Separates) (g : B.Good q.leaves) (co : Coherent n q)
    (t : Tree) (sub : Inside t q) (gd : B.Good t.leaves) :
    ∃ vs ids, B.Bill n q t vs ids := by
  induction t with
  | leaf x => exact leaf_bill (gd.2 x List.mem_cons_self) q n
  | join i l r hl hr =>
    by_cases st : B.Star (Tree.join i l r).leaves
    · exact star_bill st _ _
    cases s : B.registry q i with
    | some v => exact pair_bill co sub s
    | none =>
      obtain ⟨a,b⟩ := children l r i
      obtain ⟨vl,il,bl⟩ := hl (fun _ m => sub (a m))
        ⟨(List.nodup_append.mp gd.1).1,fun _ h => gd.2 _ (List.mem_append_left _ h)⟩
      obtain ⟨vr,ir,br⟩ := hr (fun _ m => sub (b m))
        ⟨(List.nodup_append.mp gd.1).2.1,fun _ h => gd.2 _ (List.mem_append_right _ h)⟩
      exact ⟨_,_,join_bill sep g co sub gd st s bl br⟩

theorem split_length (f : Nat → Option Nat) (l : List Nat) :
    (l.filterMap f).length + (l.filter (fun i => (f i).isNone)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a r h => cases e : f a <;> simp [e] <;> omega

/-- A cover with additive error no greater than the circuit's excess cost. -/
theorem extract (sep : B.Separates) (g : B.Good q.leaves) (co : Coherent n q) :
    ∃ vs, B.Covers q.leaves vs ∧ q.leaves.length + vs.length ≤ 1 + B.count q.leaves + n := by
  obtain ⟨vs,ids,b⟩ := bill sep g co q (List.Subset.refl _) g
  have sub : ids ⊆ (List.range n).filter (fun i => (B.registry q i).isNone) := by
    intro i h
    obtain ⟨un,xs,m,_⟩ := b.actual i h
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (co.index _ _ m),by simp [un]⟩
  have pay := b.unique.length_le_of_subset sub
  have eq := split_length (B.registry q) (List.range n)
  rw [List.length_range] at eq
  refine ⟨_,b.valid,?_⟩
  rw [List.length_append,chosen]
  have d := b.balance
  omega

#print axioms extract
end Single.Board
