import DtShift

namespace Fixed.Two

/-- A finite multiset of unit intervals, represented by their left endpoints. -/
def span (e : Nat × Nat) : List Nat :=
  (List.range (delta e.1 e.2)).map (· + min e.1 e.2)

def base (b : Nat) (es : List (Nat × Nat)) := List.range b ++ es.flatMap span

/-- Collapse every unused unit interval. Multiplicity does not matter here. -/
def sq (s : List Nat) (n : Nat) := ((List.range n).filter (fun z => z∈s)).length

namespace sq
variable {i j b : Nat} {s : List Nat} {es : List (Nat × Nat)}

theorem short (s : List Nat) (i : Nat) : sq s i ≤ i := by
  unfold sq
  exact Nat.le_trans (List.filter_sublist.length_le) (Nat.le_of_eq List.length_range)

theorem bounded (s : List Nat) (i : Nat) : sq s i ≤ s.length := by
  unfold sq
  apply (List.nodup_range.sublist List.filter_sublist).length_le_of_subset
  intro z hz
  have a := (List.mem_filter.mp hz).2
  exact of_decide_eq_true a

theorem step (h : i∈s) : sq s (i+1)=sq s i+1 := by
  simp [sq,List.range_succ,h]

theorem small (h : i≤b) : sq (base b es) i=i := by
  induction i with
  | zero => simp [sq]
  | succ i ih =>
    have m : i∈base b es := List.mem_append.mpr (.inl (List.mem_range.mpr h))
    rw [step m,ih (by omega)]

theorem positive (b0 : 0<b) (es : List (Nat × Nat)) : Positive (sq (base b es)) := by
  intro n hn
  have m : 0∈base b es := List.mem_append.mpr (.inl (List.mem_range.mpr b0))
  have ha : 0∈((List.range n).filter (fun z => z∈base b es)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hn,decide_eq_true m⟩
  exact List.length_pos_of_mem ha

private theorem walk (h : i≤j) (u : ∀ k, i≤k → k<j → k∈s) :
    sq s i+j=sq s j+i := by
  induction j with
  | zero => have e : i=0 := by omega
            rw [e]
  | succ j ih =>
    by_cases z : j<i
    · rw [show i=j+1 by omega]
    have a := ih (by omega) (fun k l r => u k l (by omega))
    have e := step (u j (by omega) (by omega))
    omega

theorem covered (m : (i,j)∈es) (b : Nat) (k : Nat)
    (l : min i j≤k) (r : k<max i j) : k∈base b es := by
  refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨(i,j),m,?_⟩))
  simp only [span,List.mem_map,List.mem_range,delta]
  exact ⟨k-min i j,by omega,by omega⟩

theorem on_span (h : ∀ k, min i j≤k → k<max i j → k∈s) : Keep (sq s) i j := by
  have k := walk (i:=min i j) (j:=max i j) (by omega) h
  have v := short s i
  refine ⟨i-sq s i,by omega,?_⟩
  rcases Nat.le_total i j with u|u
  · rw [Nat.min_eq_left u,Nat.max_eq_right u] at k
    omega
  rw [Nat.min_eq_right u,Nat.max_eq_left u] at k
  omega

theorem preserve (m : (i,j)∈es) (b : Nat) : Keep (sq (base b es)) i j :=
  on_span (covered m b)

theorem cost (b : Nat) (l : List Int) (e : Int → Nat × Nat) :
    (base b (l.map e)).length=b+(l.map fun t => delta (e t).1 (e t).2).sum := by
  unfold base
  rw [List.length_append,List.length_range]
  congr 1
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
    simp [span]

#print axioms preserve
#print axioms cost
end sq
end Fixed.Two
