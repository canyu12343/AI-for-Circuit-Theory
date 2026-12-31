import Std

/- Lists of words with exactly j binary-operation labels and k references. -/
namespace Shift.Count

variable {α β : Type}

theorem flat_bound {l : List α} {f : α → List β} {B : Nat}
    (h : ∀ a ∈ l, (f a).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (by intro b hb; exact h b (by simp [hb]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,Nat.one_mul]
    omega

abbrev Token := Bool × Nat

def push (isGate : Bool) (arity : Nat) (rest : List (List Token)) :=
  (List.range arity).flatMap fun i => rest.map fun r => (isGate,i) :: r

theorem push_bound (t : Bool) (n : Nat) (l : List (List Token)) :
    (push t n l).length ≤ n * l.length := by
  unfold push
  have h := flat_bound (l := List.range n)
    (f := fun i => l.map fun r => (t,i) :: r) (B := l.length) (by simp)
  simpa using h

theorem push_mem {t : Bool} {n : Nat} {l : List (List Token)} {i : Nat}
    {r : List Token} (hi : i < n) (hr : r ∈ l) :
    (t,i) :: r ∈ push t n l := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

def words (b a : Nat) : Nat → Nat → List (List Token)
  | 0, 0 => [[]]
  | 0, k+1 => push false a (words b a 0 k)
  | j+1, 0 => push true b (words b a j 0)
  | j+1, k+1 => push true b (words b a j (k+1)) ++
                push false a (words b a (j+1) k)
termination_by j k => j+k

theorem pref_g {b a j k i : Nat} {r : List Token}
    (hi : i < b) (hr : r ∈ words b a j k) :
    (true,i) :: r ∈ words b a (j+1) k := by
  cases k with
  | zero => rw [words]; exact push_mem hi hr
  | succ k => rw [words]; exact List.mem_append_left _ (push_mem hi hr)

theorem pref_r {b a j k i : Nat} {r : List Token}
    (hi : i < a) (hr : r ∈ words b a j k) :
    (false,i) :: r ∈ words b a j (k+1) := by
  cases j with
  | zero => rw [words]; exact push_mem hi hr
  | succ j => rw [words]; exact List.mem_append_right _ (push_mem hi hr)

def lim (b a j k : Nat) := (2*b)^j * (2*a)^k

theorem lim_g (b a j k : Nat) : 2*(b*lim b a j k) = lim b a (j+1) k := by
  simp only [lim,Nat.pow_succ]
  ac_rfl

theorem lim_r (b a j k : Nat) : 2*(a*lim b a j k) = lim b a j (k+1) := by
  simp only [lim,Nat.pow_succ]
  ac_rfl

theorem words_bound (b a j k : Nat) : (words b a j k).length ≤ lim b a j k := by
  cases j with
  | zero =>
    cases k with
    | zero => simp [words,lim]
    | succ k =>
      rw [words]
      refine Nat.le_trans (push_bound ..) ?_
      refine Nat.le_trans (Nat.mul_le_mul_left a (words_bound b a 0 k)) ?_
      have h := lim_r b a 0 k
      omega
  | succ j =>
    cases k with
    | zero =>
      rw [words]
      refine Nat.le_trans (push_bound ..) ?_
      refine Nat.le_trans (Nat.mul_le_mul_left b (words_bound b a j 0)) ?_
      have h := lim_g b a j 0
      omega
    | succ k =>
      rw [words, List.length_append]
      have h := lim_g b a j (k+1)
      have h' := lim_r b a (j+1) k
      refine Nat.le_trans (Nat.add_le_add
        (Nat.le_trans (push_bound ..) (Nat.mul_le_mul_left b (words_bound b a j (k+1))))
        (Nat.le_trans (push_bound ..) (Nat.mul_le_mul_left a (words_bound b a (j+1) k)))) ?_
      omega
termination_by j+k

end Shift.Count
