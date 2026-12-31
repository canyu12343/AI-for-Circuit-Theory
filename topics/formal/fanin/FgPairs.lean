import FgCollision

namespace FanIn.Sample
noncomputable section
variable {α β : Type}

def pairs (xs : List α) (f : α → α → Int) : Int :=
  tot xs fun x => tot xs (f x)

theorem pairs_mono {xs : List α} {f g : α → α → Int}
    (h : ∀ x ∈ xs, ∀ y ∈ xs, f x y ≤ g x y) : pairs xs f ≤ pairs xs g :=
  tot_mono fun x hx => tot_mono fun y hy => h x hx y hy

theorem pairs_congr {xs : List α} {f g : α → α → Int}
    (h : ∀ x ∈ xs, ∀ y ∈ xs, f x y = g x y) : pairs xs f = pairs xs g :=
  tot_congr fun x hx => tot_congr fun y hy => h x hx y hy

theorem pairs_lmul (xs : List α) (c : Int) (f : α → α → Int) :
    pairs xs (fun x y => c * f x y) = c * pairs xs f := by
  simp only [pairs, tot_lmul]

theorem pairs_add (xs : List α) (f g : α → α → Int) :
    pairs xs (fun x y => f x y + g x y) = pairs xs f + pairs xs g := by
  simp only [pairs, tot_add]

theorem pairs_swap (xs : List α) (f : α → α → Int) :
    pairs xs f = pairs xs (fun x y => f y x) := swap _ _ _

theorem pairs_tot (xs : List α) (ys : List β) (f : α → α → β → Int) :
    pairs xs (fun x x' => tot ys (f x x')) =
      tot ys (fun y => pairs xs (fun x x' => f x x' y)) := by
  unfold pairs
  rw [swap ys]
  apply tot_congr
  intro x _
  rw [swap]

theorem pairs_map (xs : List α) (u : α → β) (f : β → β → Int) :
    pairs (xs.map u) f = pairs xs (fun x y => f (u x) (u y)) := by
  simp only [pairs, tot_map]

theorem pairs_flat (xs : List α) (g : α → List β) (f : β → β → Int) :
    pairs (xs.flatMap g) f =
      pairs xs (fun x y => tot (g x) (fun s => tot (g y) (f s))) := by
  unfold pairs
  simp only [tot_flat]
  apply tot_congr
  intro x _
  rw [swap]

def eqmod (q x y : Nat) : Int := flag (x%q = y%q)

theorem eqmod_nonneg (q x y : Nat) : 0 ≤ eqmod q x y := flag_nonneg _

theorem eqmod_mono {m n : Nat} (h : m ∣ n) (x y : Nat) :
    eqmod n x y ≤ eqmod m x y := by
  unfold eqmod
  by_cases he : x%n = y%n
  · have hh := congrArg (fun u => u%m) he
    simp only [Nat.mod_mod_of_dvd _ h] at hh
    simp only [flag_true he, flag_true hh, Int.le_refl]
  · rw [flag_false he]
    exact flag_nonneg _

theorem eqmod_mul (q p x y : Nat) :
    eqmod (q*p) x y = eqmod q x y * eqmod p (x/q) (y/q) := by
  have h : x % (q*p) = y % (q*p) ↔ x%q = y%q ∧ x/q%p = y/q%p := by
    constructor
    · intro hx
      constructor
      · rw [← Nat.mod_mul_right_mod x q p, ← Nat.mod_mul_right_mod y q p, hx]
      · rw [← Nat.mod_mul_right_div_self x q p, ← Nat.mod_mul_right_div_self y q p, hx]
    · rintro ⟨ha,hb⟩
      have hx := Nat.mod_add_div (x%(q*p)) q
      have hy := Nat.mod_add_div (y%(q*p)) q
      simp only [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at hx hy
      rw [ha, hb] at hx
      exact hx.symm.trans hy
  unfold eqmod
  rw [h, flag_joint]

theorem eqmod_step {q : Nat} (hq : 0 < q) (p x y u v : Nat) :
    eqmod (q*p) (x+q*u) (y+q*v) =
      eqmod q x y * eqmod p (x/q+u) (y/q+v) := by
  rw [eqmod_mul, Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq]
  simp only [eqmod, Nat.add_mul_mod_self_left]

theorem freq_unit (q : Nat) (xs : List α) (code : α → Nat) (x : Nat) :
    freq q xs code (fun _ => True) x =
      tot xs (fun a => flag (code a%q = x)) := by
  simp only [freq,number,true_and]

theorem coll_eq {q : Nat} (hq : 0 < q) (xs : List α) (code : α → Nat) :
    collisions q xs code = pairs xs (fun x y => eqmod q (code x) (code y)) := by
  have pair (x : Nat) : freq q xs code (fun _ => True) x *
      freq q xs code (fun _ => True) x =
      pairs xs (fun a b => flag (code a%q = x) * flag (code b%q = x)) := by
    simp only [pairs, freq_unit, tot_lmul, tot_rmul]
  unfold collisions sq
  simp only [pair]
  rw [← pairs_tot]
  apply pairs_congr
  intro a _ b _
  have hh (x : Nat) :
      flag (code a%q = x) * flag (code b%q = x) =
        eqmod q (code a) (code b) * flag (code a%q = x) := by
    by_cases ha : code a%q = x
    · subst x
      simp [eqmod,eq_comm]
    · simp [ha]
  simp only [hh, tot_lmul, hit_sum, flag_true (Nat.mod_lt (code a) hq), Int.mul_one]

end
end FanIn.Sample
