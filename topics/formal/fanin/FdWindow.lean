import FcChain

/-!
Cardinalities of sets of distinct endpoints of ordinary addition chains.
The only input is the implicit unit. An entry is an actual sum of two
through g earlier entries with repetition. Its value must strictly
exceed every earlier value. A list contains paid entries in reverse order.
-/

namespace FanIn.Count
variable {g n x : Nat} {xs : List Nat}

private theorem sum_le (args : List Nat) {z : Nat} (cap : ∀ a ∈ args, a ≤ z) :
    args.sum ≤ args.length * z := by
  induction args with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun u hu => cap _ (by simp [hu])) (cap _ (by simp))

theorem chain_window (hg : 2 ≤ g) (h : Chain g xs) :
    ∀ u ∈ 1 :: xs, 1 ≤ u ∧ u ≤ g^xs.length := by
  induction h with
  | base => simp
  | @step l v h larger args lo hi old value ih =>
    have prev := Nat.pow_le_pow_right (n:=g) (by omega)
      (show l.length ≤ (v::l).length by simp)
    intro u hu
    by_cases eu : u=v
    · subst u
      have pos := larger 1 (by simp)
      refine ⟨Nat.le_of_lt pos,?_⟩
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, ← value]
      exact Nat.le_trans (sum_le args (fun a ha => (ih _ (old a ha)).2))
        (Nat.mul_le_mul_right _ hi)
    · have hm : u ∈ 1::l := by simp only [List.mem_cons] at hu ⊢; grind
      exact ⟨(ih u hm).1, Nat.le_trans (ih u hm).2 prev⟩

theorem endpoint_bounds (hg : 2 ≤ g) (h : Builds g x n) : 1 ≤ x ∧ x ≤ g^n := by
  obtain ⟨l,run,rfl,size⟩ := h
  have hm : l.headD 1 ∈ 1::l := by cases l <;> simp
  obtain ⟨a,b⟩ := chain_window hg run _ hm
  exact ⟨a,Nat.le_trans b (Nat.pow_le_pow_right (by omega) size)⟩

/-- The least length is exactly n. The second conjunct quantifies over
all shorter budgets in the same strictly increasing model. -/
def Exact (g x n : Nat) : Prop :=
  Builds g x n ∧ ∀ j, j<n → ¬ Builds g x j

open Classical in
noncomputable def B (g n : Nat) : List Nat :=
  (List.range (g^n+1)).filter fun x => decide (Builds g x n)

open Classical in
noncomputable def D (g n : Nat) : List Nat :=
  (List.range (g^n+1)).filter fun x => decide (Exact g x n)

/-- Number of distinct integers of least length at most n. -/
noncomputable def b (g n : Nat) : Nat := (B g n).length

/-- Number of distinct integers of least length exactly n. -/
noncomputable def d (g n : Nat) : Nat := (D g n).length

theorem B_nodup (g n : Nat) : (B g n).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem D_nodup (g n : Nat) : (D g n).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem mem_B (hg : 2 ≤ g) : x ∈ B g n ↔ Builds g x n := by
  simp only [B,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (endpoint_bounds hg h).2,h⟩⟩

theorem mem_D (hg : 2 ≤ g) : x ∈ D g n ↔ Exact g x n := by
  simp only [D,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (endpoint_bounds hg h.1).2,h⟩⟩

theorem exact_succ : Exact g x (n+1) ↔ Builds g x (n+1) ∧ ¬ Builds g x n :=
  ⟨fun h => ⟨h.1,h.2 n (Nat.lt_succ_self _)⟩,
   fun h => ⟨h.1,fun _ hlt h' => h.2 (more h' (Nat.le_of_lt_succ hlt))⟩⟩

theorem d_le_b (hg : 2 ≤ g) (n : Nat) : d g n ≤ b g n := by
  apply (D_nodup g n).length_le_of_subset
  intro x hx
  exact (mem_B hg).mpr ((mem_D hg).mp hx).1

theorem growth (hg : 2 ≤ g) (n : Nat) : b g n + d g (n+1) = b g (n+1) := by
  have nd : (B g n ++ D g (n+1)).Nodup := by
    refine List.nodup_append.mpr ⟨B_nodup _ _,D_nodup _ _,?_⟩
    intro x hx y hy eq
    subst y
    exact (exact_succ.mp ((mem_D hg).mp hy)).2 ((mem_B hg).mp hx)
  have cover (x : Nat) : x ∈ B g n ++ D g (n+1) ↔ x ∈ B g (n+1) := by
    rw [List.mem_append,mem_B hg,mem_D hg,exact_succ,mem_B hg]
    constructor
    · rintro (h|h)
      · exact more h (by omega)
      · exact h.1
    · intro h
      by_cases old : Builds g x n
      · exact .inl old
      · exact .inr ⟨h,old⟩
  rw [b,d,b,← List.length_append]
  exact Nat.le_antisymm (nd.length_le_of_subset fun {_} => (cover _).mp)
    ((B_nodup _ _).length_le_of_subset fun {_} => (cover _).mpr)

theorem starts (g : Nat) : b g 0 = 1 ∧ d g 0 = 1 := by
  have one : Builds g 1 0 := ⟨[],.base,rfl,Nat.le_refl _⟩
  have zero : ¬ Builds g 0 0 := by
    rintro ⟨l,_,eq,size⟩
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    simp [e] at eq
  have ex : Exact g 1 0 := ⟨one,by intro j hj; omega⟩
  have no : ¬ Exact g 0 0 := fun h => zero h.1
  simp [b,d,B,D,show List.range 2 = [0,1] from rfl,one,zero,ex,no]

end FanIn.Count
