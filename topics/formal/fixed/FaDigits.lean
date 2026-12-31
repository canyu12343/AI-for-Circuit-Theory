import FaExpand

namespace Fixed

/-- Ordinary unsigned binary support, in increasing order. -/
def binary (t : List Nat) : Int := (t.map (fun i => (2:Int)^i)).sum

theorem binary_nil : binary [] = 0 := rfl

theorem binary_cons (i : Nat) (t : List Nat) :
    binary (i::t) = 2^i + binary t := by simp [binary]

theorem binary_append (t u : List Nat) :
    binary (t++u) = binary t + binary u := by simp [binary]

theorem binary_nonneg (t : List Nat) : 0 ≤ binary t := by
  induction t with
  | nil => exact Int.le_refl _
  | cons i t ih =>
    rw [binary_cons]
    have p : (0:Int)<2^i := Int.pow_pos (by decide)
    omega

theorem binary_shift (t : List Nat) (d : Nat) :
    binary (t.map (fun i => i+d)) = 2^d * binary t := by
  induction t with
  | nil => simp [binary]
  | cons i t ih =>
    rw [List.map_cons,binary_cons,ih,binary_cons,Int.mul_add,
      Nat.add_comm i d,Int.pow_add]

theorem binary_even {t : List Nat} (high : ∀ i ∈ t, 0 < i) : (2:Int) ∣ binary t := by
  induction t with
  | nil => simp [binary]
  | cons i t ih =>
    rw [binary_cons]
    refine Int.dvd_add ?_ (ih (fun j m => high j (by simp [m])))
    have h := high i (by simp)
    refine ⟨2^(i-1),?_⟩
    simpa only [Int.pow_one,show 1+(i-1)=i by omega] using
      (Int.pow_add 2 1 (i-1))

/-- A pre-normalization list. The numerical margin is stronger than a
    no-adjacency condition and permits matching by isolated terms. -/
structure Spaced (l : List Int) : Prop where
  nonempty : l ≠ []
  positive : ∀ i ∈ l, 0 ≤ i
  gap : l.Pairwise (fun i j => i+2048 ≤ j)

def low (l : List Int) : Nat := (l.headD 0).toNat

def lower (l : List Int) : List Nat := l.map (fun i : Int => (i-(low l:Int)).toNat)

theorem lower_length (l : List Int) : (lower l).length = l.length := List.length_map _

namespace Spaced
variable {l r : List Int}

theorem append (h : Spaced l) (g : Spaced r)
    (across : ∀ x ∈ l, ∀ y ∈ r, x+2048 ≤ y) : Spaced (l++r) where
  nonempty := fun e => h.nonempty (List.append_eq_nil_iff.mp e).1
  positive := by
    intro i m
    rcases List.mem_append.mp m with a|b
    · exact h.positive i a
    exact g.positive i b
  gap := List.pairwise_append.mpr ⟨h.gap,g.gap,across⟩

theorem offset (h : Spaced l) (d : Nat) : Spaced (l.map (fun i => i+d)) where
  nonempty := fun e => h.nonempty (List.map_eq_nil_iff.mp e)
  positive := by
    intro i m
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
    have := h.positive j mj
    omega
  gap := by
    rw [List.pairwise_map]
    exact h.gap.imp (by intros; omega)

theorem minimum (h : Spaced l) : ∀ i ∈ l, (low l:Int) ≤ i := by
  cases l with
  | nil => simp
  | cons a l =>
    have nonneg := h.positive a (by simp)
    have b := (List.pairwise_cons.mp h.gap).1
    intro i m
    simp only [low,List.headD_cons]
    rcases List.mem_cons.mp m with rfl|m
    · omega
    have := b i m
    omega

theorem first (h : Spaced l) : ∃ tail, lower l = 0::tail := by
  cases l with
  | nil => exact (h.nonempty rfl).elim
  | cons a l =>
    have nonneg := h.positive a (by simp)
    simp only [lower,List.map_cons,low,List.headD_cons]
    rw [show (a-(a.toNat:Int)).toNat=0 by omega]
    exact ⟨_,rfl⟩

theorem ordered (h : Spaced l) : (lower l).Pairwise (fun i j => i+2048 ≤ j) := by
  have all := h.minimum
  unfold lower
  rw [List.pairwise_map]
  generalize low l = m at all ⊢
  have g := h.gap
  clear h
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨a1,g⟩ := List.pairwise_cons.mp g
    have a0 := all a (by simp)
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (fun i mi => all i (by simp [mi])) g⟩
    intro b mb
    have := a1 b mb
    omega

theorem odd (h : Spaced l) : ¬(2:Int) ∣ binary (lower l) := by
  obtain ⟨tail,e⟩ := h.first
  have gap := h.ordered
  rw [e] at gap ⊢
  have dv := binary_even (t:=tail) (by
    intro i m
    have := (List.pairwise_cons.mp gap).1 i m
    omega)
  rw [binary_cons,Int.pow_zero]
  omega

theorem pos (h : Spaced l) : 0 < binary (lower l) := by
  obtain ⟨tail,e⟩ := h.first
  rw [e,binary_cons,Int.pow_zero]
  have := binary_nonneg tail
  omega

theorem scaled (h : Spaced l) : weight l = 2^(low l)*binary (lower l) := by
  rw [←binary_shift]
  have all := h.minimum
  unfold weight binary lower
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i m
  have h0 := all i m
  simp only [Function.comp_apply]
  rw [show (i-(low l:Int)).toNat+low l=i.toNat by omega]

end Spaced

theorem weight_append (l r : List Int) : weight (l++r) = weight l + weight r := by
  simp [weight]

theorem weight_bump {l : List Int} (h : ∀ x ∈ l, 0 ≤ x) :
    weight (l.map (fun i => i+1)) = 2 * weight l := by
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    have p := h i (by simp)
    have e := ih (fun j m => h j (by simp [m]))
    simp only [weight,List.map_cons,List.sum_cons,Int.mul_add] at e ⊢
    rw [e,show (i+1).toNat=1+i.toNat by omega,Int.pow_add,Int.pow_one]

#print axioms Spaced.scaled
#print axioms Spaced.odd
end Fixed
