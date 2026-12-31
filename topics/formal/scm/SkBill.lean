import SkTrace

namespace Single.Board
variable {B : Board} {n : Nat} {q t l r : Tree} {i : Nat} {vs ids : List Nat}

/-- The vertices selected once per eligible physical two-leaf gate. -/
noncomputable def chosen (B : Board) (q : Tree) (n : Nat) :=
  (List.range n).filterMap (B.registry q)

def Pay (B : Board) (q t : Tree) (i : Nat) :=
  B.registry q i = none ∧ ∃ xs, (i,xs) ∈ t.trace ∧ ¬ B.Star xs

def Inside (t q : Tree) := t.trace ⊆ q.trace

structure Bill (B : Board) (n : Nat) (q t : Tree) (vs ids : List Nat) : Prop where
  valid : B.Covers t.leaves (vs ++ B.chosen q n)
  unique : ids.Nodup
  actual : ∀ i ∈ ids, B.Pay q t i
  balance : t.leaves.length + vs.length ≤ 1 + B.count t.leaves + ids.length

theorem children (l r : Tree) (i : Nat) :
    Inside l (.join i l r) ∧ Inside r (.join i l r) := by
  exact ⟨fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h),
    fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)⟩

theorem Pay.up (sub : Inside t l) (p : B.Pay q t i) : B.Pay q l i := by
  rcases p with ⟨h,x,m,o⟩
  exact ⟨h,x,sub m,o⟩

theorem top_absent (co : Coherent n q) (sub : Inside (.join i l r) q) :
    (∀ xs, (i,xs) ∈ l.trace → False) ∧ (∀ xs, (i,xs) ∈ r.trace → False) := by
  have mem : (i,l.leaves++r.leaves) ∈ q.trace := sub List.mem_cons_self
  obtain ⟨hl,hr⟩ := children l r i
  have lp := l.pos
  have rp := r.pos
  constructor
  · intro xs h
    have a := (co.same _ _ _ mem (sub (hl h))).len
    have b := (Tree.cut h).2.2
    rw [List.length_append] at a
    omega
  · intro xs h
    have a := (co.same _ _ _ mem (sub (hr h))).len
    have b := (Tree.cut h).2.2
    rw [List.length_append] at a
    omega

theorem clash (sep : B.Separates) (g : B.Good q.leaves)
    (co : Coherent n q) (sl : Inside l q) (sr : Inside r q)
    (a : Apart l.leaves r.leaves) (pl : B.Pay q l i) (pr : B.Pay q r i) : False := by
  rcases pl with ⟨none, xs, x, ns⟩
  rcases pr with ⟨_, ys, y, nt⟩
  obtain ⟨hx,lx,_⟩ := Tree.cut x
  obtain ⟨hy,ly,_⟩ := Tree.cut y
  have apart : Apart xs ys := fun z hz h => a z (hx hz) (hy h)
  have rg := co.same _ _ _ (sl x) (sr y)
  obtain ⟨v,hv⟩ := (sep xs ys (g.cut (sl x)) (g.cut (sr y)) lx ly apart rg).resolve_left ns |>.resolve_left nt
  exact reg_none none v fun zs h => hv zs (g.cut h) (co.same _ _ _ (sl x) h)

theorem empty_bill (h : B.Covers t.leaves (vs ++ B.chosen q n))
    (b : t.leaves.length + vs.length ≤ 1 + B.count t.leaves) :
    B.Bill n q t vs [] :=
  ⟨h, List.nodup_nil, by simp, b⟩

theorem leaf_bill {x : Nat} (ok : B.valid x) (q : Tree) (n : Nat) :
    ∃ vs ids, B.Bill n q (.leaf x) vs ids := by
  by_cases h : B.anchor x = true
  · obtain ⟨v,hv⟩ := B.choose x ok h
    refine ⟨[v],[],empty_bill ?_ ?_⟩
    · intro y hy _
      have e : y = x := List.mem_singleton.mp hy
      exact ⟨v,List.mem_cons_self, e.symm ▸ hv⟩
    · simp [Tree.leaves,count,h]
  · refine ⟨[],[],empty_bill ?_ ?_⟩
    · intro y hy a
      exact (h ((List.mem_singleton.mp hy : y = x) ▸ a)).elim
    · simp [Tree.leaves]

theorem star_bill (st : B.Star t.leaves) (q : Tree) (n : Nat) :
    ∃ vs ids, B.Bill n q t vs ids := by
  have h := st.high
  obtain ⟨v,hv⟩ := st
  refine ⟨[v],[],empty_bill ?_ (by simp [h,Nat.add_comm])⟩
  intro y hy _
  exact ⟨v,List.mem_cons_self,(hv y hy).2⟩

theorem pair_bill {v : Nat} (co : Coherent n q)
    (sub : Inside (.join i l r) q) (sel : B.registry q i = some v) :
    ∃ vs ids, B.Bill n q (.join i l r) vs ids := by
  have m : (i,(Tree.join i l r).leaves) ∈ q.trace := sub List.mem_cons_self
  have h := reg_some sel _ m
  refine ⟨[],[],empty_bill ?_ ?_⟩
  · intro y hy a
    have mem : v ∈ B.chosen q n :=
      List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (co.index _ _ m),sel⟩
    exact ⟨v,mem,h.2.2 y hy a⟩
  · have low := h.low
    simp only [List.length_nil,h.1]
    omega

end Single.Board
