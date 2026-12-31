import FgWall
namespace Fixed.Low.Chunk
open Ratios
variable {l : List Chunk} {a b : Chunk} {i : Axis}

theorem vacant (short : l.length ≤ 9) (ha : a ∈ l) :
    ∃ d : Nat, a.height ≤ d ∧ d+110 ≤ a.height+990 ∧
      ∀ c ∈ l, c.height ≤ d ∨ d+110 ≤ c.height := by
  by_cases allBlocked : ∀ k : Fin 9, ∃ c ∈ l,
      a.height+110*k.val < c.height ∧ c.height < a.height+110*(k.val+1)
  · obtain ⟨f,hf⟩ := Classical.axiomOfChoice allBlocked
    have inj : Function.Injective f := by
      intro u v e
      have p := (hf u).2
      have q := (hf v).2
      rw [e] at p
      exact Fin.ext (by omega)
    have nd : ((List.finRange 9).map f).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun h g => h (inj g)) (List.nodup_finRange 9))
    have na : a ∉ (List.finRange 9).map f := by
      intro t
      obtain ⟨j,_,h⟩ := List.mem_map.mp t
      have p := (hf j).2
      rw [h] at p;omega
    have sub : a::(List.finRange 9).map f ⊆ l := by
      refine List.cons_subset.mpr ⟨ha,?_⟩
      intro x m
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
      exact (hf j).1
    have bad := (List.nodup_cons.mpr ⟨na,nd⟩).length_le_of_subset sub
    simp only [List.length_cons,List.length_map,List.length_finRange] at bad
    omega
  obtain ⟨k,hk⟩ := Classical.not_forall.mp allBlocked
  refine ⟨a.height+110*k.val,by omega,by omega,?_⟩
  intro c u
  have q : ¬(a.height+110*k.val<c.height ∧ c.height<a.height+110*(k.val+1)) :=
    fun t => hk ⟨c,u,t⟩
  omega

theorem close (short : l.length ≤ 9) (zero : total l=0)
    (cnt : count i l ≤ 3) (ha : a∈l) (hb : b∈l) (ca : a.letter=some i) (cb : b.letter=some i) :
    b.height ≤ a.height+990 := by
  by_cases h : b.height ≤ a.height+990
  · exact h
  obtain ⟨d,start,finish,out⟩ := vacant short ha
  let p : Chunk → Bool := fun x => decide (x.height≤d)
  let low := l.filter p
  let high := l.filter (fun x => !p x)
  have middle : (low++high).Perm l := List.filter_append_perm _ _
  obtain ⟨t,n⟩ := group middle i
  have h1 : ∀ x∈low,x.height≤d := by
    intro x m
    exact of_decide_eq_true (List.mem_filter.mp m).2
  have h2 : ∀ x∈high,d+110≤x.height := by
    intro x m
    obtain ⟨u,e⟩ := List.mem_filter.mp m
    exact (out x u).resolve_left (by simpa [p] using e)
  have ma : a∈low := List.mem_filter.mpr ⟨ha,decide_eq_true start⟩
  have mb : b∈high := List.mem_filter.mpr ⟨hb,by simp [p];omega⟩
  obtain ⟨fl,fr⟩ := wall (Nat.le_trans (List.length_filter_le p l) short) h1 h2 (t.trans zero)
  have d1 : 2 ≤ count i low := Nat.lt_of_le_of_ne (show 1≤count i low from present ma ca) (no_single fl i).symm
  have d2 : 2 ≤ count i high := Nat.lt_of_le_of_ne (show 1≤count i high from present mb cb) (no_single fr i).symm
  have bad : 2+2≤3 := Nat.le_trans (Nat.add_le_add d1 d2) (Nat.le_trans (Nat.le_of_eq n) cnt)
  exact ((by decide : ¬2+2≤3) bad).elim

theorem gap {s t : Shift} (short : l.length ≤ 9) (zero : total l=0)
    (cnt : count i l ≤ 3) (ha : ⟨some i,s⟩ ∈ l) (hb : ⟨some i,t⟩ ∈ l) :
    (t.n:Int) ≤ s.n+990 ∧ (s.n:Int) ≤ t.n+990 := by
  have u : t.n ≤ s.n+990 := close short zero cnt ha hb rfl rfl
  have v : s.n ≤ t.n+990 := close short zero cnt hb ha rfl rfl
  omega

#print axioms gap
end Fixed.Low.Chunk
