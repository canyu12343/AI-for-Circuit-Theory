import FgTargets

namespace FanIn.Sample
noncomputable section
variable {α β : Type}

def close (a q m x : Int) : Prop := -m ≤ a * (q*x-m) ∧ a * (q*x-m) ≤ m

theorem lower_mass {q m k y : Int} (hy : close (2*k+1) q m y) :
    2*k*m ≤ (2*k+1)*q*y := by
  have h := hy.1
  rw [Int.mul_sub, Int.add_mul _ _ m, Int.one_mul, ← Int.mul_assoc] at h
  omega

theorem ratio_side {q m k x y z : Int} (hq : 0 < q) (hk : 0 < k)
    (hx : close (2*k+1) q m x) (hy : close (2*k+1) q m y)
    (hz : close (2*k+1) q m z) : k * (x-y) ≤ z := by
  have h1 := hx.2
  have h2 := hy.1
  have h3 : (2*k+1) * (q*(x-y)) ≤ 2*m := by
    rw [Int.mul_sub, Int.mul_sub]
    rw [Int.mul_sub] at h1 h2
    omega
  have hb := Int.mul_le_mul_of_nonneg_left h3 (Int.le_of_lt hk)
  have eq : k * ((2*k+1) * (q*(x-y))) = (2*k+1)*q*(k*(x-y)) := by grind
  rw [eq, show k*(2*m)=2*k*m by grind] at hb
  exact Int.le_of_mul_le_mul_left (Int.le_trans hb (lower_mass hz)) (Int.mul_pos (by omega) hq)

theorem ratio {q m k x y : Int} (hq : 0 < q) (hk : 0 < k) (hm : 0 < m)
    (hx : close (2*k+1) q m x) (hy : close (2*k+1) q m y) :
    0 < y ∧ -y ≤ k*(x-y) ∧ k*(x-y) ≤ y := by
  have hp := Int.mul_pos (show 0 < 2*k by omega) hm
  have h1 := lower_mass hy
  have hy0 : 0 < y := by
    have g := Int.lt_of_lt_of_le hp h1
    by_cases h : 0 < y
    · exact h
    · have hh := Int.mul_le_mul_of_nonneg_left (show y ≤ 0 by omega)
        (Int.mul_nonneg (show 0 ≤ 2*k+1 by omega) (Int.le_of_lt hq))
      rw [Int.mul_zero] at hh
      omega
  have lo := ratio_side hq hk hy hx hy
  have hi := ratio_side hq hk hx hy hy
  rw [Int.mul_sub] at lo hi
  rw [Int.mul_sub]
  omega

/-- The conditional law expressed exactly with integer counts.
For an event of original mass 1/w the relative error is at most 1/k. -/
def accurate (q : Nat) (xs : List α) (code : α → Nat)
    (es : List β) (test : β → α → Prop) (w : β → Int) (k : Int)
    (zs : List (List Nat)) (x : Nat) : Prop :=
  let den := hits q xs code zs x (fun _ => True)
  0 < den ∧ ∀ e ∈ es,
    let err := k * (w e * hits q xs code zs x (test e) - den)
    (-den) ≤ err ∧ err ≤ den

theorem good_law {q x : Nat} {xs : List α} {code : α → Nat}
    {es : List β} {test : β → α → Prop} {w : β → Int} {k : Int}
    {zs : List (List Nat)} {m : Int} {e₀ : β}
    (hx : x < q) (hk : 0 < k) (hm : 0 < m)
    (ht : (sums zs).length * (xs.length : Int) = m)
    (h₀ : e₀ ∈ es) (hh : w e₀ = 1) (ha : test e₀ = fun _ => True)
    (hg : ¬ excessive es (smooth q (gap q xs code test w) zs) (2*k+1) m x) :
    accurate q xs code es test w k zs x := by
  have hp : (0:Int) < q := Int.natCast_pos.mpr (Nat.zero_lt_of_lt hx)
  have hc (e : β) (he : e ∈ es) :
      close (2*k+1) (q : Int) m (w e * hits q xs code zs x (test e)) := by
    have h := at_good (Int.le_of_lt hm) hg he
    rw [gap_smooth hx, ht, Int.mul_assoc (q : Int)] at h
    exact h
  have hall := hc e₀ h₀
  rw [hh,ha,Int.one_mul] at hall
  exact ⟨(ratio hp hk hm hall hall).1, fun e he => (ratio hp hk hm (hc e he) hall).2⟩

end
end FanIn.Sample
