import FtBudget
namespace Fixed.Ratios.Budget

def bit (p : Nat) (j : Nat) : Term := ⟨true,(p:Int)+j⟩

theorem bitvalue (l : List Nat) (p : Nat) :
    score 0 (l.map (bit p)) = 2^p * binary l := by
  induction l with
  | nil => simp [binary]
  | cons i l ih =>
    rw [List.map_cons,score_cons,ih,binary_cons,Int.mul_add]
    simp [Term.eval,bit]
    rw [show ((p:Int)+i).toNat = p+i by omega, Int.pow_add]

theorem separated {l : List Nat} (order : l.Pairwise (fun i j => i+2048 ≤ j))
    {r : List Term} {p : Nat} (pr : Proper 0 r)
    (eq : score 0 r = -(2^p * binary l)) (short : l.length + r.length ≤ 128) :
    l.length ≤ r.length := by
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
  simpa using nd.length_le_of_subset sub

theorem negativeWeight {l : List Nat} {n t : Nat}
    (h : Budget (-(2^t * binary l)) n)
    (order : l.Pairwise (fun i j => i+2048 ≤ j)) (small : l.length ≤ 64) : l.length ≤ n := by
  obtain ⟨r,f,p,v,k⟩ := h
  rw [Int.mul_neg,←Int.mul_assoc,←Int.pow_add] at v
  by_cases short : l.length + r.length ≤ 128
  · exact Nat.le_trans (separated order p v short) k
  · omega

theorem scaledWeight {l : List Nat} {n t : Nat} {s : Bool}
    (h : Budget (times s t (binary l)) n)
    (order : l.Pairwise (fun i j => i+2048 ≤ j)) (small : l.length ≤ 64) : l.length ≤ n := by
  cases s
  · exact negativeWeight (t:=t) h order small
  · exact negativeWeight (t:=t) h.negative order small

theorem weight {l : List Nat} {n : Nat}
    (h : Budget (binary l) n)
    (order : l.Pairwise (fun i j => i+2048 ≤ j)) (small : l.length ≤ 64) : l.length ≤ n := by
  apply scaledWeight (t:=0) (s:=true) _ order small
  simpa [times] using h

end Fixed.Ratios.Budget
