import FgDiagonal
namespace FanIn.Sample
noncomputable section

def offBound (g d W D : Nat) (S : Nat → Nat → Nat) (K : Int) : Prop :=
  ∀ x y t u v, t<W → u<W → v<W →
  ((g^(d+t) : Nat) : Int)*off D S (g^(d+t)) x y u v ≤
    K * (((g^min u v : Nat) : Int) * eqmod (g^min u v) x y)

theorem window_local {g d W D : Nat} {S : Nat → Nat → Nat} {K : Int}
    (hg : 0 < g) (hw : 0 < W) (hk : 0 ≤ K)
    (h : offBound g d W D S K) :
    localBound (g^d) (moduli g W) (choices W D S) K := by
  intro x y k hm
  obtain ⟨t,ht,rfl⟩ := moduli_mem hw hm
  have hu : ((g^(d+t) : Nat) : Int)*pairs (windows W) (off D S (g^(d+t)) x y)
      ≤ K * pairs (windows W) (fun u v => ((g^min u v : Nat) : Int)*eqmod (g^min u v) x y) := by
    rw [← pairs_lmul, ← pairs_lmul]
    apply pairs_mono
    intro u huu v hv
    exact h x y t u v ht (List.mem_range.mp huu) (List.mem_range.mp hv)
  have he : ((g^(d+t) : Nat) : Int)*pairs (windows W) (off D S (g^(d+t)) x y)
      ≤ K * potential (moduli g W) x y := by
    rw [pot_exact, Int.mul_add]
    have := Int.mul_nonneg hk (sq_nonneg (W:Int))
    omega
  rw [← Nat.pow_add, choices_length, split_choices (Nat.pow_pos hg), Int.mul_add]
  rw [Nat.pow_add, Int.natCast_mul] at he
  rw [Nat.pow_add]
  exact Int.add_le_add (Int.le_of_eq (by grind)) he

def windowSlot {g d W D : Nat} {S : Nat → Nat → Nat} {K : Int}
    (hg : 0 < g) (hw : 0 < W) (hk : 0 ≤ K) (h : offBound g d W D S K) :
    Slot (g^d) (moduli g W) :=
  ⟨choices W D S, K, hk, window_local hg hw hk h⟩

theorem staggered_bound {g d W q : Nat} (hg : 0 < g) (hw : 0 < W)
    (ss : List (Slot (g^d) (moduli g W))) (hq : 0 < q) (hd : (g^d)^ss.length ∣ q) :
    ((W*W : Nat) : Int) * (((g^d)^ss.length : Nat) : Int) *
      collisions q (records ss) id ≤
        factor ss * (((W*W+W*W : Nat) : Int) * (g^W : Nat)) := by
  have gl : ∀ x y, ((W*W:Nat):Int) ≤ potential (moduli g W) x y := by
    intro x y
    rw [Int.natCast_mul]
    exact pot_lower _ _ _ _
  exact Int.le_trans (collision_of_mod hq ss (Nat.pow_pos hg) hd (Int.natCast_nonneg _) gl)
    (Int.mul_le_mul_of_nonneg_left (pot_upper hg hw) (factor_nonneg ss))

end
end FanIn.Sample
