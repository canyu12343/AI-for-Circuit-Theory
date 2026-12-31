import FzTrack

namespace Fixed.Ratios.Budget

private theorem saturated {α : Type} {a b : List α} (h : a.Nodup) (s : a ⊆ b)
    (size : b.length ≤ a.length) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    rw [List.length_nil] at size
    have z := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    rw [z]
  | cons x xs ih =>
    obtain ⟨no,h⟩ := List.nodup_cons.mp h
    obtain ⟨u,sub⟩ := List.cons_subset.mp s
    obtain ⟨l,r,rfl⟩ := List.append_of_mem u
    apply List.perm_cons_append_cons
    refine ih h ?_ ?_
    · intro y m
      have w := sub m
      simp only [List.mem_append,List.mem_cons] at w ⊢
      rcases w with t|rfl|t
      · exact .inl t
      · exact (no m).elim
      · exact .inr t
    · simp only [List.length_append,List.length_cons] at size ⊢;omega

private theorem paired {l : List Nat} (order : l.Pairwise (fun i j => i+2048 ≤ j))
    {r : List Term} {p : Nat} (pr : Proper 0 r)
    (eq : score 0 r = -(2^p * binary l)) (short : l.length + r.length ≤ 128) :
    r.length ≤ l.length → ∃ f : Nat → Term, (l.map f).Perm r ∧ ∀ i ∈ l, near (bit p i) (f i) := by
  let u := l.map (bit p)
  have pos : Proper 0 u := by simp [u,Proper,bit]; intro;omega
  have full := proper_append.mpr ⟨pos,pr⟩
  have num : (u++r).length ≤ 128 := by simpa [u] using short
  have val : score 0 (u++r) = 0 := by rw [score_append,eq,bitvalue];omega
  classical
  have aux : ∀ i : Nat, ∃ z : Term, i ∈ l → z ∈ r ∧ near (bit p i) z := by
    intro i
    by_cases m : i ∈ l
    · obtain ⟨z,h,e,a⟩ := opposite full num val
        (List.mem_append.mpr (.inl (List.mem_map_of_mem m : bit p i ∈ u)))
      refine ⟨z,fun _ => ⟨?_,e⟩⟩
      rcases List.mem_append.mp h with h|h
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        exact (a rfl).elim
      · exact h
    · exact ⟨bit p i,fun h => (m h).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice aux
  have nd : (l.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply order.imp_of_mem
    intro i j mi mj gap same
    have a := (hf i mi).2
    have b := (hf j mj).2
    rw [same] at a
    simp only [near,bit] at a b
    omega
  have sub : l.map f ⊆ r := by
    intro t m
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
    exact (hf i h).1
  intro h
  exact ⟨f,saturated nd sub (by simpa using h),fun i m => (hf i m).2⟩

theorem low_exact {r : List Term} {p : Nat} {l : List Nat}
    (pr : Proper 0 r) (eq : score 0 r = -(2^p * binary (0::l)))
    (o : (0::l).Pairwise (fun i j => i+2048 ≤ j))
    (sl : (0::l).length ≤ 64) (rl : r.length ≤ (0::l).length) :
    ∀ x ∈ r, (p:Int) ≤ x.exp := by
  obtain ⟨f,perm,n⟩ := paired o pr eq (by omega) rl
  let a := l.map (bit p)
  let b := l.map f
  have h : (bit p 0::f 0::(b++a)).Perm (r++(0::l).map (bit p)) := by
    have t : (f 0::b).Perm r := perm
    exact ((t.append_right a).cons _).trans
      (List.perm_cons_append_cons _ (List.Perm.refl _))
  have s : (bit p 0::f 0::(b++a)).length ≤ 128 := by
    rw [h.length_eq,List.length_append,List.length_map]
    omega
  have full : Proper 0 (bit p 0::f 0::(b++a)) :=
    (proper_perm h).mpr (proper_append.mpr ⟨pr,by simp [Proper,bit];intro;omega⟩)
  have zero : score 0 (bit p 0::f 0::(b++a))=0 := by
    rw [score_perm h,score_append,eq,bitvalue];omega
  have high (x : Term) (m : x ∈ b++a) : (p:Int)+896 < x.exp := by
    rcases List.mem_append.mp m with u|u
    · obtain ⟨j,mj,rfl⟩ := List.mem_map.mp u
      have g := (List.pairwise_cons.mp o).1 j mj
      have w := n j (List.mem_cons_of_mem _ mj)
      simp only [near,bit] at w;omega
    · obtain ⟨j,mj,rfl⟩ := List.mem_map.mp u
      have g := (List.pairwise_cons.mp o).1 j mj
      simp only [bit];omega
  have e := (pair_anchor full s zero (by
    intro z m
    have u := high z m
    simp only [near,bit];omega)).1
  intro x m
  have q : x ∈ f 0 :: b := perm.mem_iff.mpr m
  rcases List.mem_cons.mp q with rfl|u
  · simp only [bit] at e;omega
  · have v := high x (List.mem_append.mpr (.inl u))
    omega

end Fixed.Ratios.Budget
