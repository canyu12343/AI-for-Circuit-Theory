import Std

/-! Finite sums with integer values, with all multiplicities retained. -/
namespace FanIn.Sample
variable {α β : Type}

def tot (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

@[simp] theorem tot_nil (f : α → Int) : tot [] f = 0 := rfl

@[simp] theorem tot_cons (x : α) (xs : List α) (f : α → Int) :
    tot (x::xs) f = f x + tot xs f := by simp [tot]

theorem tot_congr {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : tot xs f = tot xs g := by
  unfold tot
  rw [List.map_congr_left h]

theorem tot_mono {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x ≤ g x) : tot xs f ≤ tot xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [tot_cons]
    exact Int.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

@[simp] theorem tot_const (xs : List α) (a : Int) :
    tot xs (fun _ => a) = (xs.length : Int) * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_mul, Int.add_comm]

@[simp] theorem tot_zero (xs : List α) : tot xs (fun _ => 0) = 0 := by simp

theorem tot_nonneg {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ tot xs f := by
  rw [← tot_zero xs]
  exact tot_mono h

theorem tot_bound {xs : List α} {f : α → Int} {c : Int}
    (h : ∀ x ∈ xs, f x ≤ c) : tot xs f ≤ (xs.length : Int) * c := by
  rw [← tot_const]
  exact tot_mono h

theorem one_le_tot {xs : List α} {f : α → Int} {x : α} (hx : x ∈ xs)
    (h : ∀ y ∈ xs, 0 ≤ f y) : f x ≤ tot xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have ht : ∀ z ∈ ys, 0 ≤ f z := fun z hz => h z (by simp [hz])
    rw [tot_cons]
    rcases List.mem_cons.mp hx with rfl|hm
    · have := tot_nonneg ht
      omega
    · have := ih hm ht
      have := h y (by simp)
      omega

theorem tot_append (xs ys : List α) (f : α → Int) :
    tot (xs ++ ys) f = tot xs f + tot ys f := by simp [tot]

theorem tot_map (xs : List α) (f : α → β) (g : β → Int) :
    tot (xs.map f) g = tot xs (fun x => g (f x)) := by simp [tot, Function.comp_def]

theorem tot_flat (xs : List α) (f : α → List β) (g : β → Int) :
    tot (xs.flatMap f) g = tot xs (fun x => tot (f x) g) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [tot_append, ih]

theorem tot_add (xs : List α) (f g : α → Int) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [tot_cons, ih]; omega

theorem tot_sub (xs : List α) (f g : α → Int) :
    tot xs (fun x => f x - g x) = tot xs f - tot xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [tot_cons, ih]; omega

theorem tot_lmul (xs : List α) (c : Int) (f : α → Int) :
    tot xs (fun x => c * f x) = c * tot xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [tot_cons, ih, Int.mul_add]

theorem tot_rmul (xs : List α) (c : Int) (f : α → Int) :
    tot xs (fun x => f x * c) = tot xs f * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [tot_cons, ih, Int.add_mul]

theorem swap (xs : List α) (ys : List β) (f : α → β → Int) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [tot_cons, ih, tot_add]

theorem sq_nonneg (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn

end FanIn.Sample
