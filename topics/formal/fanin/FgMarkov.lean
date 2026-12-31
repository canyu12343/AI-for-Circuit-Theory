import FgSmooth

namespace FanIn.Sample
noncomputable section

open Classical
variable {α β : Type}

def flag (p : Prop) : Int := if p then 1 else 0

@[simp] theorem flag_true {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]
@[simp] theorem flag_false {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]

theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> omega

theorem flag_joint (p s : Prop) : flag (p ∧ s) = flag p * flag s := by
  by_cases h : p <;> simp [h]

def number (xs : List α) (p : α → Prop) : Int := tot xs (fun x => flag (p x))

theorem number_nonneg (xs : List α) (p : α → Prop) : 0 ≤ number xs p :=
  tot_nonneg fun _ _ => flag_nonneg _

theorem number_max (xs : List α) (p : α → Prop) : number xs p ≤ xs.length := by
  have h := tot_bound (xs := xs) (f := fun x => flag (p x)) (c := 1) (by
    intro x _
    unfold flag
    split <;> omega)
  simpa [number] using h

theorem number_congr {xs : List α} {p s : α → Prop}
    (h : ∀ x ∈ xs, p x ↔ s x) : number xs p = number xs s := by
  apply tot_congr
  intro x hx
  rw [h x hx]

theorem number_add (xs : List α) (p s : α → Prop) :
    number xs (fun x => p x ∨ s x) ≤ number xs p + number xs s := by
  unfold number
  rw [← tot_add]
  apply tot_mono
  intro x _
  by_cases hp : p x <;> by_cases hs : s x <;> simp [hp, hs]

theorem number_union (xs : List α) (ys : List β) (p : α → β → Prop) :
    number xs (fun x => ∃ y ∈ ys, p x y) ≤
      tot ys (fun y => number xs (fun x => p x y)) := by
  unfold number
  rw [swap ys]
  apply tot_mono
  intro x _
  by_cases h : ∃ y ∈ ys, p x y
  · rw [flag_true h]
    obtain ⟨y,hy,hp⟩ := h
    have he := one_le_tot (f := fun z => flag (p x z)) hy (fun _ _ => flag_nonneg _)
    rwa [flag_true hp] at he
  · rw [flag_false h]
    exact tot_nonneg fun _ _ => flag_nonneg _

theorem markov {xs : List α} {p : α → Prop} {f : α → Int} {t : Int}
    (hn : ∀ x ∈ xs, 0 ≤ f x)
    (hp : ∀ x ∈ xs, p x → t ≤ f x) :
    t * number xs p ≤ tot xs f := by
  unfold number
  rw [← tot_lmul]
  apply tot_mono
  intro x hx
  by_cases h : p x
  · simpa [h] using hp x hx h
  · simpa [h] using hn x hx

theorem exists_outside {xs : List α} {p : α → Prop} (h : number xs p < xs.length) :
    ∃ x ∈ xs, ¬p x := by
  apply Classical.byContradiction
  intro hd
  have ht : ∀ x ∈ xs, flag (p x) = (1:Int) := by
    intro x hx
    apply flag_true
    exact Classical.byContradiction (fun hp => hd ⟨x,hx,hp⟩)
  unfold number at h
  rw [tot_congr (g:=fun _ => 1) ht, tot_const, Int.mul_one] at h
  omega

theorem smooth_markov {q : Nat} {es : List α} {f : α → Nat → Int}
    (h : centered q es f) (n c : Nat) (t : Int) :
    t * number (draws q n c) (fun zs => t < energy q es (smooth q f zs)) ≤
     ((q : Int)^n)^c * (n : Int)^c * energy q es f := by
  rw [← smooth_energy h n c]
  exact markov (fun _ _ => energy_pos _ _ _) (fun _ _ ht => Int.le_of_lt ht)

end
end FanIn.Sample
