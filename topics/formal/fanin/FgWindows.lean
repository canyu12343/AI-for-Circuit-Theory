import FgProduct
namespace FanIn.Sample
noncomputable section

def windows (W : Nat) : List Nat := List.range W

def moduli (g W : Nat) : List Nat :=
  List.replicate (W*W) 1 ++ (windows W).flatMap
    (fun u => (windows W).map (fun v => g^min u v))

theorem moduli_length (g W : Nat) : (moduli g W).length = W*W+W*W := by
  let f := fun u => (windows W).map (fun v => g^min u v)
  have h := tot_flat (windows W) f (fun _ => 1)
  have hl : (((windows W).flatMap f).length : Int) = (W : Int)*W := by
    simpa only [f, tot_const, Int.mul_one, List.length_map, windows, List.length_range] using h
  have hw : ((windows W).flatMap f).length = W*W := by exact_mod_cast hl
  unfold moduli
  rw [List.length_append, List.length_replicate, hw]

theorem moduli_mem {g W k : Nat} (hw : 0 < W) (hk : k ∈ moduli g W) :
    ∃ t < W, k = g^t := by
  rcases List.mem_append.mp hk with ha|hb
  · obtain ⟨_,h1⟩ := List.mem_replicate.mp ha
    exact ⟨0,hw, by simp [h1]⟩
  · obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨min u v, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (List.mem_range.mp hu),rfl⟩

theorem tot_repeat {α : Type} (n : Nat) (x : α) (f : α → Int) :
    tot (List.replicate n x) f = (n : Int)*f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Int.add_mul, Int.add_comm]

theorem pot_exact (g W x y : Nat) :
    potential (moduli g W) x y =
      (W : Int)*W + pairs (windows W) (fun u v =>
        ((g^min u v : Nat) : Int)*eqmod (g^min u v) x y) := by
  unfold potential moduli
  rw [tot_append, tot_repeat, tot_flat]
  have he : eqmod 1 x y = 1 := by simp [eqmod, Nat.mod_one]
  simp only [he, Int.natCast_one, Int.natCast_mul, Int.mul_one, tot_map, pairs]

theorem pot_lower (g W x y : Nat) : (W : Int)*W ≤ potential (moduli g W) x y := by
  rw [pot_exact]
  have h : 0 ≤ pairs (windows W) (fun u v =>
      ((g^min u v : Nat) : Int)*eqmod (g^min u v) x y) :=
    tot_nonneg fun _ _ => tot_nonneg fun _ _ =>
      Int.mul_nonneg (Int.natCast_nonneg _) (eqmod_nonneg _ _ _)
  omega

theorem pot_upper {g W : Nat} (hg : 0 < g) (hw : 0 < W) :
    potential (moduli g W) 0 0 ≤
      (((W*W+W*W : Nat) : Int) * (g^W : Nat)) := by
  rw [← moduli_length g W]
  apply tot_bound
  intro k hk
  obtain ⟨t,ht,rfl⟩ := moduli_mem hw hk
  have h := Nat.pow_le_pow_right hg (Nat.le_of_lt ht)
  rw [show eqmod (g^t) 0 0 = 1 by simp [eqmod], Int.mul_one]
  exact_mod_cast h

end
end FanIn.Sample
