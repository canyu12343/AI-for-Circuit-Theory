import GaPlan
import FgSlice
import GpSpan

namespace Fixed.Tri
open Low
variable {m i j k : Nat}

def Spaced (L : List Nat) := L.Pairwise (fun i j => i+Q≤j)
def Inc (L : List Nat) (q n : Nat) := q ∈ L ∧ q+n∈L ∧ 0<n
def Unique (L : List Nat) := ∀ {q r n}, Inc L q n → Inc L r n → q=r

theorem Spaced.far {L} (h : Spaced L) : Far L :=
  h.imp (fun q => .inl (Nat.le_trans (Nat.add_le_add_left (by decide : 2≤Q) _) q))

theorem Spaced.gap {L} (h : Spaced L) {x y : Nat} (a : x∈L) (b : y∈L) (l : x<y) :
    x+Q≤y := by
  induction L with
  | nil => contradiction
  | cons i L ih =>
    obtain ⟨f,g⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp a with rfl|u
    · rcases List.mem_cons.mp b with e|v
      · omega
      exact f _ v
    rcases List.mem_cons.mp b with rfl|v
    · have := f _ u;omega
    exact ih g u v

theorem ask_sp (hi : i<2*m) : Spaced (ask m i) := by
  simp [Spaced,ask,s,h,d,Q]
  omega

theorem tag_order (hi : i<2*m) (hj : j<2*m) :
    d m i < h m j ∧ d m i+h m j<s m i ∧ h m j<B m ∧ 4*B₀ m<h m j := by
  unfold d h s B B₀ Q;omega

theorem d_distinct (m : Nat) (ne : i≠j) :
    d m i + 2*c ≤ d m j ∨ d m j + 2*c ≤ d m i := by
  unfold d c Q
  rcases Nat.mod_two_eq_zero_or_one i with f|f <;>
    rcases Nat.mod_two_eq_zero_or_one j with g|g <;> omega

theorem d_base (m i : Nat) : 2*c<d m i := by unfold d c Q;omega

theorem ask_unique (hi : i<2*m) : Unique (ask m i) := by
  have a := tag_order hi hi
  have b := d_pos m i
  intro q r n h1 h2
  simp only [Inc,ask,List.mem_cons,List.not_mem_nil,or_false] at h1 h2
  omega

theorem h_only (hi : i<2*m) (hj : j<2*m) {q : Nat}
    (e : Inc (ask m i) q (h m j)) : q=s m i ∧ h m j=h m i := by
  have a := tag_order hi hj
  have b := d_pos m i
  simp only [Inc,ask,List.mem_cons,List.not_mem_nil,or_false] at e
  omega
end Fixed.Tri
