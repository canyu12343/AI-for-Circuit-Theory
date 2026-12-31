import FgList

namespace FanIn.Sample
noncomputable section

def shifted (g c : Nat) (A : Nat → Nat) (u i : Nat) := g^u * (c*A i)

variable {g d a b W D c : Nat} {A : Nat → Nat} {B : Int}

theorem off_reduce (hg : 0 < g) (c D : Nat) (A : Nat → Nat) (x y u w s : Nat) :
    off D (shifted g c A) (g^(u+s)) x y u (u+w) =
      eqmod (g^u) x y * reduced g c D A (x/g^u) (y/g^u) s w := by
  unfold off reduced
  rw [← pairs_lmul, Nat.pow_add]
  apply pairs_congr
  intro i _ j _
  have he : shifted g c A (u+w) j = g^u * (c * (g^w * A j)) := by
    unfold shifted
    rw [Nat.pow_add]
    grind
  rw [he, shifted, eqmod_step (Nat.pow_pos hg)]
  rw [show (u=u+w) = (w=0) by apply propext; omega]
  grind

theorem off_symm (D : Nat) (S : Nat → Nat → Nat) (q x y u v : Nat) :
    off D S q x y u v = off D S q y x v u := by
  unfold off
  rw [pairs_swap]
  simp only [eqmod, eq_comm]

theorem Tested.shift_step (h : Tested g a b W D A B) (hg : 0 < g) (hd : 0 < D)
    (hB : 0 ≤ B) (hc : g.Coprime c) (hw : W ≤ d)
    (ha : d+W ≤ a) (hs : g^(d+W) ≤ D*g^b)
    (x y t u v : Nat) (ht : t<W) (hv : v<W) (huv : u≤v) :
    ((g^(d+t) : Nat) : Int)*off D (shifted g c A) (g^(d+t)) x y u v ≤
      ((D:Int)*B + D*B) * (((g^u : Nat) : Int)*eqmod (g^u) x y) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le huv
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le (show u ≤ d+t by omega)
  have hh := h.reduced_bound hg hd hB hc
    (Nat.le_trans (Nat.pow_le_pow_right hg (show s ≤ d+W by omega)) hs)
    (show s ≤ a by omega) (show w<W by omega) (x/g^u) (y/g^u)
  rw [e, off_reduce hg, Nat.pow_add, Int.natCast_mul]
  have hn := Int.mul_nonneg (Int.natCast_nonneg (g^u)) (eqmod_nonneg (g^u) x y)
  apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_right hh hn)
  exact Int.le_of_eq (by grind)

theorem Tested.stagger (h : Tested g a b W D A B) (hg : 0 < g) (hd : 0 < D)
    (hB : 0 ≤ B) (hc : g.Coprime c) (hw : W ≤ d)
    (ha : d+W ≤ a) (hs : g^(d+W) ≤ D*g^b) :
    offBound g d W D (shifted g c A) ((D:Int)*B + D*B) := by
  intro x y t u v ht hu hv
  rcases Nat.le_total u v with he | he
  · rw [Nat.min_eq_left he]
    exact h.shift_step hg hd hB hc hw ha hs x y t u v ht hv he
  · rw [Nat.min_eq_right he, off_symm, show eqmod (g^v) x y = eqmod (g^v) y x by
      simp only [eqmod, eq_comm]]
    exact h.shift_step hg hd hB hc hw ha hs y x t v u ht hu he

end
end FanIn.Sample
