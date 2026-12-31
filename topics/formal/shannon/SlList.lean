import SlTrace

namespace Shift.Count

variable {V : Type} (u : V) (op : Nat → V → V → V) (b g : Nat)

def decode (p : List Token) : V := (run u op p ([],[])).2.headD u

def catalog : List V :=
  (List.range (g+1)).flatMap fun j =>
    (words b (g+1) j (j+1)).map (decode u op)

def budget : Nat := (g+1) * ((2*b)^g * (2*(g+1))^(g+1))

theorem catalog_bound (hb : 0 < b) : (catalog u op b g).length ≤ budget b g := by
  unfold catalog budget
  conv => rhs; lhs; rw [← List.length_range (n := g+1)]
  apply flat_bound
  intro j hj
  rw [List.length_map]
  refine Nat.le_trans (words_bound ..) ?_
  unfold lim
  have h := List.mem_range.mp hj
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem in_catalog {xs : List V} {z : V} (h : Reach u op b xs)
    (hx : z ∈ u :: xs) (hg : xs.length ≤ g) :
    z ∈ catalog u op b g := by
  obtain ⟨d,n,p,v⟩ := visit_any h hx (c := []) (by simp)
  have sub : d ⊆ xs := by
    intro a ha
    exact (v.whereFrom _ ha).resolve_left (by simp)
  have le := Nat.le_trans (v.clean.length_le_of_subset sub) hg
  have eq : d.length = n := by simpa using v.cost
  have mem := v.tag (g+1) (by omega) 0 0 [] (by simp [words])
  simp only [List.append_nil, Nat.add_zero] at mem
  refine List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨p,mem,?_⟩
  simp [decode, v.result]

theorem all_distinct_bound {xs : List V} (clean : xs.Nodup)
    (hb : 0 < b) (h : ∀ z ∈ xs, ∃ ys, Reach u op b ys ∧ z ∈ u :: ys ∧ ys.length ≤ g) :
    xs.length ≤ budget b g := by
  refine Nat.le_trans (clean.length_le_of_subset ?_) (catalog_bound u op b g hb)
  intro z hz
  obtain ⟨ys,hy,hz',hl⟩ := h z hz
  exact in_catalog u op b g hy hz' hl

end Shift.Count
